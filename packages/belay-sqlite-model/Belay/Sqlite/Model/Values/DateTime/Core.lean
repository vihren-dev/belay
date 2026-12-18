module

public import Belay.Sqlite.Model.Values.Core.Names
import Belay.Sqlite.Model.Values.Scalar.NumericText
import Belay.Sqlite.Model.Values.Scalar.Text

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- Whether {lit}`validJulianDay` accepts a clock: from 0 to {lit}`INT_464269060799999`
Julian-day milliseconds, that is 9999-12-31 23:59:59.999. -/
def validJulianDay (clock : Int) : Bool := 0 ≤ clock && clock ≤ 464269060799999

/-- The clock of 2000-01-01 00:00:00. {lit}`computeJD` uses this date when the
{lit}`DateTime` has no valid date, as after {lit}`datetimeError`. -/
def defaultDateClock : Int := 211813444800000

/-- A calendar date as {lit}`computeYMD` stores it in {lit}`DateTime`: year, month
and day. The year is negative before 1 BC (year 0). -/
structure CivilDate where
  /-- The year ({lit}`p->Y`); 4713 BC is -4713. -/
  year : Int
  /-- The month 1 to 12 ({lit}`p->M`). -/
  month : Int
  /-- The day of the month 1 to 31 ({lit}`p->D`). -/
  day : Int
  deriving Repr, DecidableEq

/-- The date of a clock that {name}`validJulianDay` accepts, as {lit}`computeYMD`
computes it. SQLite divides by {lit}`36524.25`, {lit}`365.25` and {lit}`30.6001` in
double arithmetic and truncates; here each step is the exact rational division, scaled
to integers. All numerators are non-negative in the valid range, so floor division
equals C truncation. The mask {lit}`C&32767` has no effect because {lit}`C` is below
15000 there. -/
def civilDateOfValidClock (clock : Int) : CivilDate :=
  let dayNumber := (clock + 43200000) / 86400000
  let alpha := (4 * dayNumber + 128179) / 146097 - 52
  let a := dayNumber + 1 + alpha - (alpha + 100) / 4 + 25
  let b := a + 1524
  let c := (20 * b - 2442) / 7305
  let d := 36525 * c / 100
  let e := 10000 * (b - d) / 306001
  let x1 := 306001 * e / 10000
  let month := if e < 14 then e - 1 else e - 13
  { year := if month > 2 then c - 4716 else c - 4715, month, day := b - d - x1 }

/-- The value of a 64-bit signed sum after two's complement wrapping, as the compiled
SQLite gives for {lit}`p->iJD + 43200000` near {lit}`2^63`. -/
def wrapInt64 (number : Int) : Int := number.bmod (2 ^ 64)

/-- The byte {lit}`'0' + (n)%10` that SQLite writes for the last digit of a number.
C's {lit}`%` truncates, so a negative number gives a byte from {lit}`'0' - 9` to
{lit}`'0'`. -/
def lastDigitByte (number : Int) : UInt8 := (48 + number.tmod 10).toNat.toUInt8

/-- Two digits {lit}`(n/10)%10` and {lit}`n%10`, as {lit}`timeFunc`,
{lit}`dateFunc` and {lit}`datetimeFunc` write months, days, hours, minutes and seconds. -/
def twoDigitBytes (number : Int) : List UInt8 :=
  [lastDigitByte (number.tdiv 10), lastDigitByte number]

/-- The text {lit}`YYYY-MM-DD` of {lit}`dateFunc`. The year is four digits of its
absolute value, with a leading {lit}`-` when it is negative (for example
{lit}`-4713-11-24`). -/
def dateText (date : CivilDate) : List UInt8 :=
  let year : Int := date.year.natAbs
  let sign : List UInt8 := if date.year < 0 then [45] else []
  sign ++ [lastDigitByte (year / 1000), lastDigitByte (year / 100),
    lastDigitByte (year / 10), lastDigitByte year] ++ [45] ++
    twoDigitBytes date.month ++ [45] ++ twoDigitBytes date.day

/-! The {lit}`DateTime` structure of the pinned SQLite 3.51.0 {lit}`date.c` and its three
conversions {lit}`computeJD`, {lit}`computeYMD` and {lit}`computeHMS` (ADR 0012,
amendment 5, slices 6f and 6g). Each function returns the new structure in place of the C
mutation. The arithmetic follows the C code step by step: 64-bit integers wrap as the
compiled x86-64 SQLite gives, and the seconds are a double. -/

/-- The fields of {lit}`DateTime`. The default value is the cleared structure of
{lit}`memset`. -/
structure DateTime where
  /-- {lit}`iJD`: the Julian day number times 86400000. -/
  julianMilliseconds : Int := 0
  /-- {lit}`Y`: the year; negative before 1 BC. -/
  year : Int := 0
  /-- {lit}`M`: the month. -/
  month : Int := 0
  /-- {lit}`D`: the day of the month. -/
  day : Int := 0
  /-- {lit}`h`: the hour. -/
  hour : Int := 0
  /-- {lit}`m`: the minute. -/
  minute : Int := 0
  /-- {lit}`tz`: the time zone offset in minutes that {lit}`computeJD` subtracts. -/
  timezoneMinutes : Int := 0
  /-- {lit}`s`: the seconds as a double, or the raw number of {lit}`setRawDateNumber`. -/
  seconds : Float := 0
  /-- {lit}`validJD`: the Julian day field is set. -/
  validJulianMilliseconds : Bool := false
  /-- {lit}`validYMD`: year, month and day are set. -/
  validDate : Bool := false
  /-- {lit}`validHMS`: hour, minute and seconds are set. -/
  validTime : Bool := false
  /-- {lit}`rawS`: the seconds field holds a raw number. -/
  rawSeconds : Bool := false
  /-- {lit}`isError`: {lit}`datetimeError` cleared the structure. -/
  isError : Bool := false
  /-- {lit}`useSubsec`: the output shows milliseconds. -/
  useSubsecond : Bool := false
  /-- {lit}`nFloor`: the days that the {lit}`floor` modifier subtracts to go back from a
  day after the end of the month to the last day of the month. -/
  dayOverflow : Int := 0
  /-- {lit}`isUtc`: the time is known to be UTC, so the {lit}`utc` modifier does
  nothing. -/
  isUtc : Bool := false
  /-- {lit}`isLocal`: the time is known to be local time, so the {lit}`localtime`
  modifier does nothing. -/
  isLocal : Bool := false

/-- The structure after {lit}`datetimeError`: all fields cleared, and the error flag set. -/
def DateTime.error : DateTime := { isError := true }

/-- The least 64-bit signed integer, which the x86-64 conversion instruction gives for
a double that is NaN or out of range. -/
def int64Indefinite : Int := -(2 ^ 63)

/-- The C conversion {lit}`(sqlite3_int64)value` as the compiled x86-64 SQLite does it:
truncation toward zero, and {name}`int64Indefinite` for a NaN or a value outside the
64-bit range. -/
def doubleToInt64 (value : Float) : Int :=
  if value.isNaN || value ≥ 9223372036854775808.0 || value < -9223372036854775808.0 then int64Indefinite
  else if value < 0 then -((-value).toUInt64.toNat : Int) else (value.toUInt64.toNat : Int)

/-- The C conversion {lit}`(int)value` as the compiled x86-64 SQLite does it: truncation
toward zero, and {lit}`-2^31` for a NaN or a value outside the 32-bit range. -/
def doubleToInt32 (value : Float) : Int :=
  if value.isNaN || value ≥ 2147483648.0 || value < -2147483648.0 then -(2 ^ 31)
  else if value < 0 then -((-value).toUInt64.toNat : Int) else (value.toUInt64.toNat : Int)

/-- The least year that {lit}`computeJD` accepts: 4714 BC. -/
def minimumYear : Int := -4713

/-- The greatest year that {lit}`computeJD` accepts. -/
def maximumYear : Int := 9999

/-- The Julian day milliseconds of the start of a day of the Gregorian calendar, as
{lit}`computeJD` computes it (Meeus, page 61). SQLite computes
{lit}`(X1 + X2 + D + B - 1524.5) * 86400000` in double arithmetic. The product is an
integer below {lit}`2^53` for every accepted date, so the double result is exact and
equals the integer formula here. -/
def julianMillisecondsOfDate (year month day : Int) : Int :=
  let (year, month) := if month ≤ 2 then (year - 1, month + 12) else (year, month)
  let a := (year + 4800).tdiv 100
  let b := 38 - a + a.tdiv 4
  let x1 := (36525 * (year + 4716)).tdiv 100
  let x2 := (306001 * (month + 1)).tdiv 10000
  (2 * (x1 + x2 + day + b) - 3049) * 43200000

/-- {lit}`computeJD`: set the Julian day field from the date and the time. Without a
valid date it takes 2000-01-01. A year outside {name}`minimumYear` to
{name}`maximumYear`, or a raw number, gives {name}`DateTime.error`. With a time zone
offset it moves the time to UTC, clears the date and the time, and marks the time as
UTC. -/
def DateTime.computeJulianDay (p : DateTime) : DateTime :=
  if p.validJulianMilliseconds then p else
  let (year, month, day) := if p.validDate then (p.year, p.month, p.day) else (2000, 1, 1)
  if year < minimumYear || year > maximumYear || p.rawSeconds then DateTime.error else
  let p := { p with julianMilliseconds := julianMillisecondsOfDate year month day,
                    validJulianMilliseconds := true }
  if !p.validTime then p else
  let withTime := wrapInt64 (p.julianMilliseconds + (p.hour * 3600000 + p.minute * 60000) +
    doubleToInt64 (p.seconds * 1000 + 0.5))
  if p.timezoneMinutes == 0 then { p with julianMilliseconds := withTime } else
    { p with julianMilliseconds := wrapInt64 (withTime - p.timezoneMinutes * 60000),
             validDate := false, validTime := false, timezoneMinutes := 0, isUtc := true, isLocal := false }

/-- {lit}`computeYMD`: set the date from the Julian day field by
{name}`civilDateOfValidClock`. Without a valid Julian day it takes 2000-01-01; a Julian
day that {name}`validJulianDay` refuses gives {name}`DateTime.error`. -/
def DateTime.computeCivilDate (p : DateTime) : DateTime :=
  if p.validDate then p
  else if !p.validJulianMilliseconds then { p with year := 2000, month := 1, day := 1, validDate := true }
  else if !validJulianDay p.julianMilliseconds then DateTime.error
  else
    let date := civilDateOfValidClock p.julianMilliseconds
    { p with year := date.year, month := date.month, day := date.day, validDate := true }

/-- {lit}`computeHMS`: set the time of day from the Julian day field, after
{name}`DateTime.computeJulianDay`. The seconds are the double
{lit}`(day_ms % 60000)/1000.0`, so they keep the milliseconds. The sum
{lit}`iJD + 43200000` wraps ({name}`wrapInt64`). -/
def DateTime.computeTimeOfDay (p : DateTime) : DateTime :=
  if p.validTime then p else
  let p := p.computeJulianDay
  let dayMilliseconds := (wrapInt64 (p.julianMilliseconds + 43200000)).tmod 86400000
  let dayMinutes := dayMilliseconds.tdiv 60000
  { p with seconds := Float.ofInt (dayMilliseconds.tmod 60000) / 1000.0,
           minute := dayMinutes.tmod 60, hour := dayMinutes.tdiv 60,
           rawSeconds := false, validTime := true }

/-- The structure that {lit}`setDateTimeToCurrent` installs for the statement's clock in
Julian-day milliseconds, or {lit}`none` when the clock is zero or less and the call
fails. -/
def DateTime.current (clock : Int) : Option DateTime :=
  if clock > 0 then some { julianMilliseconds := clock, validJulianMilliseconds := true, isUtc := true } else none

/-- The Julian day number of 9999-12-31 24:00:00. {lit}`setRawDateNumber` accepts a
number below it as a Julian day number. -/
def julianDayNumberLimit : Float := 5373484.5

/-- {lit}`setRawDateNumber`: keep the number as raw seconds and, when it is from 0 to
below {name}`julianDayNumberLimit`, also as the Julian day field. A number outside that
range has no Julian day: {name}`DateTime.computeJulianDay` gives an error, unless a
modifier such as {lit}`unixepoch` reads the raw number first. -/
def DateTime.ofRawNumber (number : Float) : DateTime :=
  let raw : DateTime := { seconds := number, rawSeconds := true }
  if number ≥ 0 && number < julianDayNumberLimit then
    { raw with julianMilliseconds := doubleToInt64 (number * 86400000.0 + 0.5),
               validJulianMilliseconds := true }
  else raw

/-- {lit}`clearYMD_HMS_TZ`: mark the date and the time as not valid and clear the time
zone offset, so that later conversions start from the Julian day field. -/
def DateTime.clearDateTimeZone (p : DateTime) : DateTime :=
  { p with validDate := false, validTime := false, timezoneMinutes := 0 }

/-- The bit mask of the months with 31 days ({lit}`0x15aa`): bit {lit}`M` is set for
January, March, May, July, August, October and December. -/
def thirtyOneDayMonthMask : Nat := 0x15aa

/-- {lit}`computeFloor`: set {name}`DateTime.dayOverflow` to the days by which the day of
the month is past the end of the month, or 0. February has 28 days, or 29 in a leap
year of the Gregorian calendar. -/
def DateTime.computeFloor (p : DateTime) : DateTime :=
  let overflow :=
    if p.day ≤ 28 then 0
    else if (1 <<< p.month.toNat) &&& thirtyOneDayMonthMask != 0 then 0
    else if p.month != 2 then (if p.day == 31 then 1 else 0)
    else if p.year.tmod 4 != 0 || (p.year.tmod 100 == 0 && p.year.tmod 400 != 0) then p.day - 28
    else p.day - 29
  { p with dayOverflow := overflow }

/-! The parse of a time value text, ported from the pinned SQLite 3.51.0 {lit}`date.c`
(ADR 0012, amendment 5, slice 6f): {lit}`getDigits`, {lit}`parseTimezone`,
{lit}`parseHhMmSs`, {lit}`parseYyyyMmDd` and {lit}`parseDateOrTime`. The text is the
bytes before the first zero byte, as C reads it. A failed parse gives {lit}`none`. The C
parse can change the structure before it fails, but no later branch of
{lit}`parseDateOrTime` that succeeds reads those changes, so the port starts each branch
from the cleared structure. -/

/-- Read exactly {lit}`count` decimal digits as a number, with the text after them, as
the digit loop of {lit}`getDigits` does. -/
def readDigitCount : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, value, bytes => some (value, bytes)
  | count + 1, value, byte :: rest =>
    if isDigitByte byte then readDigitCount count (value * 10 + digitValue byte) rest else none
  | _ + 1, _, [] => none

/-- One field of {lit}`getDigits`: {lit}`count` digits with a value from {lit}`minimum`
to {lit}`maximum`, then the separator byte if one is given. The result is the value and
the text after the separator. -/
def readDateField (count minimum maximum : Nat) (separator : Option UInt8) (bytes : List UInt8) :
    Option (Nat × List UInt8) :=
  match readDigitCount count 0 bytes with
  | none => none
  | some (value, rest) =>
    if value < minimum || value > maximum then none else
    match separator, rest with
    | none, rest => some (value, rest)
    | some expected, byte :: after => if byte == expected then some (value, after) else none
    | some _, [] => none

/-- The greatest year of the field format {lit}`40f` in {lit}`getDigits`. A field of
four digits never exceeds it. -/
def yearFieldMaximum : Nat := 14712

/-- The greatest month of a date field ({lit}`21a` in {lit}`getDigits`); a date offset
modifier also refuses this value. -/
def monthFieldMaximum : Nat := 12

/-- The greatest day of a date field ({lit}`21d`); a date offset modifier also refuses
this value. -/
def dayFieldMaximum : Nat := 31

/-- The greatest hour of a time field ({lit}`20c`): SQLite accepts {lit}`24`. -/
def hourFieldMaximum : Nat := 24

/-- The greatest minute or second of a time field ({lit}`20e`). -/
def minuteFieldMaximum : Nat := 59

/-- The greatest hour of a time zone suffix ({lit}`20b` in {lit}`parseTimezone`). -/
def timezoneHourMaximum : Nat := 14

/-- The text after trailing spaces is empty: the end check of {lit}`parseTimezone`. -/
def onlySpaces (bytes : List UInt8) : Bool := (dropSpaces bytes).isEmpty

/-- {lit}`parseTimezone`: the time zone offset in minutes after the time. Spaces come
first. {lit}`Z` or {lit}`z` is UTC; {lit}`+HH:MM` and {lit}`-HH:MM` with an hour to 14
and a minute to 59 give an offset; no text gives 0. Only spaces can follow. Other text
gives {lit}`none`. The flag is true when the text marks the time as UTC: {lit}`Z`, or
an offset of zero. -/
def parseTimezone (bytes : List UInt8) : Option (Int × Bool) :=
  match dropSpaces bytes with
  | [] => some (0, false)
  | marker :: rest =>
    if marker == 90 || marker == 122 then (if onlySpaces rest then some (0, true) else none)
    else if marker == 45 || marker == 43 then
      match readDateField 2 0 timezoneHourMaximum (some 58) rest with
      | none => none
      | some (hours, rest) => match readDateField 2 0 minuteFieldMaximum none rest with
        | none => none
        | some (minutes, rest) =>
          let offset : Int := (minutes : Int) + hours * 60
          if onlySpaces rest then some (if marker == 45 then -offset else offset, offset == 0) else none
    else none

/-- The fraction of the seconds in {lit}`parseHhMmSs`, digit by digit: the double
{lit}`ms*10.0 + *zDate - '0'`, which C computes from left to right, and the scale
{lit}`rScale`, each times ten. The result is the fraction, the scale and the rest. -/
def readFractionDigits (fraction scale : Float) : List UInt8 → Float × Float × List UInt8
  | byte :: rest =>
    if isDigitByte byte then readFractionDigits (fraction * 10.0 + Float.ofNat byte.toNat - 48.0) (scale * 10.0) rest
    else (fraction, scale, byte :: rest)
  | [] => (fraction, scale, [])

/-- The greatest fraction of a second that {lit}`parseHhMmSs` keeps; a greater fraction
is cut to it, so that rounding to milliseconds cannot reach the next second. -/
def maximumSecondFraction : Float := 0.999

/-- The seconds after {lit}`HH:MM` in {lit}`parseHhMmSs`: {lit}`:SS` with an optional
fraction, or 0 when no colon follows. A fraction is a point and one or more digits. -/
def parseSeconds : List UInt8 → Option (Float × List UInt8)
  | 58 :: rest => match readDateField 2 0 minuteFieldMaximum none rest with
    | none => none
    | some (seconds, 46 :: digit :: after) =>
      if isDigitByte digit then
        let (fraction, scale, after) := readFractionDigits 0 1 (digit :: after)
        let fraction := fraction / scale
        let fraction := if fraction > maximumSecondFraction then maximumSecondFraction else fraction
        some (Float.ofNat seconds + fraction, after)
      else some (Float.ofNat seconds, 46 :: digit :: after)
    | some (seconds, after) => some (Float.ofNat seconds, after)
  | bytes => some (0, bytes)

/-- {lit}`parseHhMmSs`: a time {lit}`HH:MM`, {lit}`HH:MM:SS` or {lit}`HH:MM:SS.FFF` with
an hour to 24, then {name}`parseTimezone`. The result has a valid time and no valid
Julian day. -/
def parseTimeOfDay (bytes : List UInt8) : Option DateTime :=
  match readDateField 2 0 hourFieldMaximum (some 58) bytes with
  | none => none
  | some (hour, rest) => match readDateField 2 0 minuteFieldMaximum none rest with
    | none => none
    | some (minute, rest) => match parseSeconds rest with
      | none => none
      | some (seconds, rest) => match parseTimezone rest with
        | none => none
        | some (offset, isUtc) => some { hour, minute, seconds, timezoneMinutes := offset, validTime := true, isUtc }

/-- Whether a byte is skipped between a date and its time: a space or {lit}`T`. -/
def isDateTimeSeparator (byte : UInt8) : Bool := isSpaceByte byte || byte == 84

/-- {lit}`parseYyyyMmDd`: a date {lit}`YYYY-MM-DD` with an optional minus, a month 1 to
12 and a day 1 to 31, then spaces and {lit}`T` bytes, then a time or the end. It sets
{name}`DateTime.dayOverflow` by {name}`DateTime.computeFloor`. With a time zone offset
it calls {name}`DateTime.computeJulianDay` at once. -/
def parseCalendarDate (bytes : List UInt8) : Option DateTime :=
  let (negative, body) := match bytes with
    | 45 :: rest => (true, rest)
    | _ => (false, bytes)
  match readDateField 4 0 yearFieldMaximum (some 45) body with
  | none => none
  | some (year, rest) => match readDateField 2 1 monthFieldMaximum (some 45) rest with
    | none => none
    | some (month, rest) => match readDateField 2 1 dayFieldMaximum none rest with
      | none => none
      | some (day, rest) =>
        let rest := rest.dropWhile isDateTimeSeparator
        let time? := match parseTimeOfDay rest with
          | some time => some time
          | none => if rest.isEmpty then some {} else none
        match time? with
        | none => none
        | some time =>
          let date := { time with year := if negative then -(year : Int) else year, month, day,
                                  validDate := true }.computeFloor
          some (if date.timezoneMinutes != 0 then date.computeJulianDay else date)

/-- The keyword {lit}`now` in lower-case ASCII bytes. -/
def nowKeyword : List UInt8 := bytes! "now"

/-- The keyword {lit}`subsec` in lower-case ASCII bytes. -/
def subsecKeyword : List UInt8 := bytes! "subsec"

/-- The keyword {lit}`subsecond` in lower-case ASCII bytes. -/
def subsecondKeyword : List UInt8 := bytes! "subsecond"

/-- {lit}`parseDateOrTime`: a date, a time, {lit}`now`, a number that
{name}`atof` reads in full (a Julian day number), or {lit}`subsec` or {lit}`subsecond`,
which is {lit}`now` with milliseconds shown. {lit}`now` reads the statement's clock in
Julian-day milliseconds. -/
def parseDateOrTime (clock : Int) (bytes : List UInt8) : Option DateTime :=
  match parseCalendarDate bytes with
  | some date => some date
  | none => match parseTimeOfDay bytes with
    | some time => some time
    | none =>
      if equalsKeyword bytes nowKeyword then DateTime.current clock else
      let (number, code) := atof bytes
      if code > 0 then some (DateTime.ofRawNumber number)
      else if equalsKeyword bytes subsecKeyword || equalsKeyword bytes subsecondKeyword then
        (DateTime.current clock).map fun current => { current with useSubsecond := true }
      else none

end Belay.Sqlite.Model

namespace Belay.Sqlite.Model.Resolved

/-- Whether a time value reads the clock in {lit}`parseDateOrTime`: text or a BLOB whose
bytes before the first NUL ({name}`bytesBeforeNul`) are {lit}`now`, {lit}`subsec` or
{lit}`subsecond` without ASCII case ({name}`equalsKeyword`). A BLOB counts because SQLite
reads it as its bytes ({lit}`sqlite3_value_text`). Every other value gives the same date
and time at every clock value. -/
def namesClock : Value → Bool
  | .text bytes | .blob bytes =>
    let text := bytesBeforeNul bytes
    equalsKeyword text nowKeyword || equalsKeyword text subsecKeyword || equalsKeyword text subsecondKeyword
  | .null | .integer _ | .real _ => false

end Belay.Sqlite.Model.Resolved
