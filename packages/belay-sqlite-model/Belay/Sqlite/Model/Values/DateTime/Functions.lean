module

public import Belay.Sqlite.Model.Values.Core.Functions
public import Belay.Sqlite.Model.Values.Core.Names
public import Belay.Sqlite.Model.Values.DateTime.Core
import Belay.Sqlite.Model.Values.DateTime.Formatting
import Belay.Sqlite.Model.Values.Scalar.Arithmetic
import Belay.Sqlite.Model.Values.Scalar.NumericText
import Belay.Sqlite.Model.Values.Scalar.Text

public section

set_option doc.verso true

/-! The arithmetic modifiers of {lit}`parseModifier` in the pinned SQLite 3.51.0
{lit}`date.c` (ADR 0012, amendment 5, slice 6g): {lit}`NNN days` and the other units,
{lit}`±YYYY-MM-DD` with an optional time, and {lit}`±HH:MM[:SS[.SSS]]`. Each function
returns the new structure, or {lit}`none` when SQLite refuses the modifier. -/

namespace Belay.Sqlite.Model

/-- The units of the modifier {lit}`NNN units` (the table {lit}`aXformType`). -/
inductive TimeUnit where
  /-- {lit}`second`. -/
  | second
  /-- {lit}`minute`. -/
  | minute
  /-- {lit}`hour`. -/
  | hour
  /-- {lit}`day`. -/
  | day
  /-- {lit}`month`: whole months move the month, a fraction counts 30 days. -/
  | month
  /-- {lit}`year`: whole years move the year, a fraction counts 365 days. -/
  | year
  deriving Repr, DecidableEq

/-- The units in the order of the table {lit}`aXformType`. -/
def TimeUnit.all : List TimeUnit := [.second, .minute, .hour, .day, .month, .year]

/-- The name of a unit in lower-case ASCII bytes. -/
def TimeUnit.name : TimeUnit → List UInt8
  | .second => bytes! "second"
  | .minute => bytes! "minute"
  | .hour => bytes! "hour"
  | .day => bytes! "day"
  | .month => bytes! "month"
  | .year => bytes! "year"

/-- The bound {lit}`rLimit` of the amount: the amount must be greater than its negative
and less than it. SQLite stores the bound as a C {lit}`float`, so the values are the
single-precision roundings of {lit}`4.6427e+14`, {lit}`7.7379e+12` and
{lit}`1.2897e+11`. -/
def TimeUnit.amountLimit : TimeUnit → Float
  | .second => 464269992787968.0
  | .minute => 7737900007424.0
  | .hour => 128969998336.0
  | .day => 5373485.0
  | .month => 176546.0
  | .year => 14713.0

/-- The seconds of one unit ({lit}`rXform`). -/
def TimeUnit.seconds : TimeUnit → Float
  | .second => 1.0
  | .minute => 60.0
  | .hour => 3600.0
  | .day => 86400.0
  | .month => 2592000.0
  | .year => 31536000.0

/-- The unit whose name the text equals without regard to ASCII case and whose bound
accepts the amount, as the loop over {lit}`aXformType` finds it. -/
def TimeUnit.find? (text : List UInt8) (amount : Float) : Option TimeUnit :=
  TimeUnit.all.find? fun unit =>
    text.map lowerAscii == unit.name && amount > -unit.amountLimit && amount < unit.amountLimit

/-- Bring the month into 1 to 12 and carry whole years into the year, with C's
truncating division: {lit}`x = M>0 ? (M-1)/12 : (M-12)/12`. -/
def DateTime.normalizeMonth (p : DateTime) : DateTime :=
  let carry := if p.month > 0 then (p.month - 1).tdiv 12 else (p.month - 12).tdiv 12
  { p with year := p.year + carry, month := p.month - carry * 12 }

/-- Add an amount of a unit, as the end of the digit branch of {lit}`parseModifier`
does. Whole months and years change the date fields first and set
{name}`DateTime.dayOverflow`; the rest of the amount is added as milliseconds, rounded
away from zero. -/
def DateTime.addUnits (p : DateTime) (unit : TimeUnit) (amount : Float) : DateTime :=
  let p := { p.computeJulianDay with dayOverflow := 0 }
  let rounder : Float := if amount < 0 then -0.5 else 0.5
  let whole := doubleToInt32 amount
  let (p, rest) := match unit with
    | .month =>
      let p := p.computeCivilDate.computeTimeOfDay
      ({ ({ p with month := p.month + whole }).normalizeMonth.computeFloor with validJulianMilliseconds := false },
        amount - Float.ofInt whole)
    | .year =>
      let p := p.computeCivilDate.computeTimeOfDay
      ({ ({ p with year := p.year + whole }).computeFloor with validJulianMilliseconds := false },
        amount - Float.ofInt whole)
    | .second | .minute | .hour | .day => (p, amount)
  let p := p.computeJulianDay
  { p with julianMilliseconds :=
      wrapInt64 (p.julianMilliseconds + doubleToInt64 (rest * 1000.0 * unit.seconds + rounder)) }.clearDateTimeZone

/-- The modifier {lit}`±YYYY-MM-DD`: add or subtract years, months (0 to 11) and days (0
to 30). The years and months change the date fields, then {name}`DateTime.computeFloor`
runs, then the days are added to the Julian day. -/
def DateTime.addDateOffset (p : DateTime) (negative : Bool) (years months days : Nat) : DateTime :=
  let p := { p.computeCivilDate.computeTimeOfDay with validJulianMilliseconds := false }
  let (year, month, dayDelta) : Int × Int × Int :=
    if negative then (p.year - years, p.month - months, -(days : Int)) else (p.year + years, p.month + months, days)
  let p := ({ p with year, month }).normalizeMonth.computeFloor.computeJulianDay
  { p with validTime := false, validDate := false,
           julianMilliseconds := wrapInt64 (p.julianMilliseconds + dayDelta * 86400000) }

/-- The milliseconds of a time modifier: the time of {name}`parseTimeOfDay`, after its
own time zone offset, modulo one day. {lit}`24:00` gives 0. -/
def timeOffsetMilliseconds (time : DateTime) : Int :=
  let sinceMidnight := time.computeJulianDay.julianMilliseconds - 43200000
  sinceMidnight - sinceMidnight.tdiv 86400000 * 86400000

/-- The modifier {lit}`±HH:MM[:SS[.SSS]]`: add or subtract the time of day of the text,
or {lit}`none` when {name}`parseTimeOfDay` refuses it. -/
def DateTime.addTimeOffset (p : DateTime) (negative : Bool) (text : List UInt8) : Option DateTime :=
  (parseTimeOfDay text).map fun time =>
    let offset := timeOffsetMilliseconds time
    let p := p.computeJulianDay.clearDateTimeZone
    { p with julianMilliseconds := wrapInt64 (p.julianMilliseconds + if negative then -offset else offset) }

/-- The end of the number in a digit modifier, as the first loop of the digit branch
finds it: the position of the first colon or space after the first byte, or of a minus
after four or five year digits; else the end of the text. -/
def numberEnd (body : List UInt8) : Nat → List UInt8 → Nat
  | index, [] => index
  | index, byte :: rest =>
    if byte == 58 || isSpaceByte byte then index
    else if byte == 45 && ((index == 5 && (readDateField 4 0 yearFieldMaximum none body).isSome) ||
        (index == 6 && (readDateField 5 0 yearFieldMaximum none body).isSome)) then index
    else numberEnd body (index + 1) rest

/-! The digit branch of {lit}`parseModifier` in the pinned SQLite 3.51.0 {lit}`date.c`
(ADR 0012, amendment 5, slice 6g): a modifier that starts with {lit}`+`, {lit}`-` or a
digit. It reads a number, then decides by the byte after it: a minus starts
{lit}`±YYYY-MM-DD`, a colon starts {lit}`±HH:MM`, and other text is a unit. -/

/-- The shortest unit text that the unit form accepts, before a final {lit}`s` is
removed. -/
def unitTextMinimum : Nat := 3

/-- The longest unit text that the unit form accepts, before a final {lit}`s` is
removed. -/
def unitTextMaximum : Nat := 10

/-- The unit form {lit}`NNN units`: the text after the number, after spaces, with one
final {lit}`s` or {lit}`S` removed, names a unit of {name}`TimeUnit.find?` that accepts
the amount. -/
def DateTime.applyUnitModifier (p : DateTime) (amount : Float) (rest : List UInt8) : Option DateTime :=
  let text := dropSpaces rest
  if text.length < unitTextMinimum || text.length > unitTextMaximum then none else
  let text := if text.getLast?.map lowerAscii == some 115 then text.dropLast else text
  (TimeUnit.find? text amount).map fun unit => p.addUnits unit amount

/-- Whether a time text starts with {lit}`HH:MM` as {lit}`getDigits` reads it with the
format {lit}`20c:20e`: an hour to {name}`hourFieldMaximum` and a minute to
{name}`minuteFieldMaximum`. -/
def startsWithHourMinute (text : List UInt8) : Bool :=
  match readDateField 2 0 hourFieldMaximum (some 58) text with
  | none => false
  | some (_, rest) => (readDateField 2 0 minuteFieldMaximum none rest).isSome

/-- The form {lit}`±YYYY-MM-DD[ HH:MM[:SS[.SSS]]]` after a sign: four or five year
digits, a month below {name}`monthFieldMaximum` and a day below {name}`dayFieldMaximum`. A time after one space is added or
subtracted by {name}`DateTime.addTimeOffset`. -/
def DateTime.applyDateModifier (p : DateTime) (negative : Bool) (yearDigits : Nat) (body : List UInt8) :
    Option DateTime :=
  match readDateField yearDigits 0 yearFieldMaximum (some 45) body with
  | none => none
  | some (years, rest) => match readDateField 2 0 monthFieldMaximum (some 45) rest with
    | none => none
    | some (months, rest) => match readDateField 2 0 dayFieldMaximum none rest with
      | none => none
      | some (days, rest) =>
        if months ≥ monthFieldMaximum || days ≥ dayFieldMaximum then none else
        let p := p.addDateOffset negative years months days
        match rest with
        | [] => some p
        | separator :: time =>
          if isSpaceByte separator && startsWithHourMinute time then p.addTimeOffset negative time else none

/-- The digit branch of {lit}`parseModifier`: the number before {name}`numberEnd` must
be a number that {name}`atof` reads in full. A minus after it needs a sign at the start
and gives {name}`DateTime.applyDateModifier`; a colon gives
{name}`DateTime.addTimeOffset` on the text without its sign; other text gives
{name}`DateTime.applyUnitModifier`. -/
def DateTime.applyNumericModifier (p : DateTime) (text : List UInt8) : Option DateTime :=
  match text with
  | [] => none
  | first :: body =>
    let length := numberEnd body 1 body
    let (amount, code) := atof (text.take length)
    if code ≤ 0 then none else
    let negative := first == 45
    match text.drop length with
    | 45 :: _ => if first == 43 || first == 45 then p.applyDateModifier negative (length - 1) body else none
    | 58 :: _ => p.addTimeOffset negative (if isDigitByte first then text else body)
    | rest => p.applyUnitModifier amount rest

/-! {lit}`parseModifier` of the pinned SQLite 3.51.0 {lit}`date.c` (ADR 0012,
amendment 5, slice 6g): the keyword modifiers and the dispatch on the first byte. A
modifier is the text of the argument up to its first zero byte. SQLite chooses a branch
by the ASCII lower case of the first byte, then compares the whole text without regard
to ASCII case. The modifiers {lit}`auto`, {lit}`julianday` and {lit}`unixepoch` must be
the first modifier. -/

/-- The modifier keyword {lit}`auto` in lower-case ASCII bytes. -/
def autoKeyword : List UInt8 := bytes! "auto"

/-- The modifier keyword {lit}`ceiling` in lower-case ASCII bytes. -/
def ceilingKeyword : List UInt8 := bytes! "ceiling"

/-- The modifier keyword {lit}`floor` in lower-case ASCII bytes. -/
def floorKeyword : List UInt8 := bytes! "floor"

/-- The modifier keyword {lit}`julianday` in lower-case ASCII bytes. -/
def juliandayKeyword : List UInt8 := bytes! "julianday"

/-- The modifier keyword {lit}`localtime` in lower-case ASCII bytes. -/
def localtimeKeyword : List UInt8 := bytes! "localtime"

/-- The modifier keyword {lit}`unixepoch` in lower-case ASCII bytes. -/
def unixepochKeyword : List UInt8 := bytes! "unixepoch"

/-- The modifier keyword {lit}`utc` in lower-case ASCII bytes. -/
def utcKeyword : List UInt8 := bytes! "utc"

/-- The modifier keyword {lit}`weekday` and its space in lower-case ASCII bytes. -/
def weekdayPrefix : List UInt8 := bytes! "weekday "

/-- The modifier keyword {lit}`start of` and its space in lower-case ASCII bytes. -/
def startOfPrefix : List UInt8 := bytes! "start of "

/-- The least raw number that {lit}`auto` reads as Unix seconds: -4713-11-24 12:00:00. -/
def autoUnixSecondsMinimum : Float := -210866760000.0

/-- The greatest raw number that {lit}`auto` reads as Unix seconds: 9999-12-31 23:59:59. -/
def autoUnixSecondsMaximum : Float := 253402300799.0

/-- The Julian day milliseconds of 10000-01-01 00:00:00, where {lit}`unixepoch` stops. -/
def julianMillisecondsLimit : Float := 464269060800000.0

/-- The Julian day of Unix seconds held as raw seconds: {lit}`s*1000.0 + 210866760000000.0`,
rounded to milliseconds, with the date, time and raw number cleared. -/
def DateTime.ofUnixSeconds (p : DateTime) (julianMilliseconds : Float) : DateTime :=
  { p.clearDateTimeZone with julianMilliseconds := doubleToInt64 (julianMilliseconds + 0.5),
                             validJulianMilliseconds := true, rawSeconds := false }

/-- {lit}`autoAdjustDate`: a raw number without a Julian day is read as Unix seconds when
it is from {name}`autoUnixSecondsMinimum` to {name}`autoUnixSecondsMaximum`; else the
structure does not change. A raw number that is a Julian day stays one. -/
def DateTime.autoAdjust (p : DateTime) : DateTime :=
  if !p.rawSeconds || p.validJulianMilliseconds then { p with rawSeconds := false }
  else if p.seconds ≥ autoUnixSecondsMinimum && p.seconds ≤ autoUnixSecondsMaximum then
    p.ofUnixSeconds (p.seconds * 1000.0 + Float.ofInt unixEpochJulianMilliseconds)
  else p

/-- The modifier {lit}`weekday N` for a whole number {lit}`N` from 0 (Sunday) to 6: move
the date forward by 0 to 6 days to that day of the week, at the same time. The number is
the text after {lit}`weekday ` that {name}`atof` reads in full. -/
def DateTime.applyWeekday (p : DateTime) (numberText : List UInt8) : Option DateTime :=
  let (number, code) := atof numberText
  let weekday := doubleToInt32 number
  if code ≤ 0 || number < 0 || number ≥ 7 || Float.ofInt weekday != number then none else
  let p := { p.computeCivilDate.computeTimeOfDay with timezoneMinutes := 0, validJulianMilliseconds := false }.computeJulianDay
  let current := ((p.julianMilliseconds + 129600000).tdiv 86400000).tmod 7
  let current := if current > weekday then current - 7 else current
  some { p with julianMilliseconds := wrapInt64 (p.julianMilliseconds + (weekday - current) * 86400000) }.clearDateTimeZone

/-- The modifiers {lit}`start of month`, {lit}`start of year` and {lit}`start of day`,
with {lit}`unit` the text after {lit}`start of `: set the time to midnight, and the day
or the month and day to 1. A structure without a valid Julian day, date or time is
refused. -/
def DateTime.applyStartOf (p : DateTime) (unit : List UInt8) : Option DateTime :=
  if !p.validJulianMilliseconds && !p.validDate && !p.validTime then none else
  let p := { p.computeCivilDate with validTime := true, hour := 0, minute := 0, seconds := 0,
                                     rawSeconds := false, timezoneMinutes := 0, validJulianMilliseconds := false }
  if equalsKeyword unit TimeUnit.month.name then some { p with day := 1 }
  else if equalsKeyword unit TimeUnit.year.name then some { p with month := 1, day := 1 }
  else if equalsKeyword unit TimeUnit.day.name then some p
  else none

/-- Whether the text starts with a lower-case keyword without regard to ASCII case, as
{lit}`sqlite3_strnicmp` compares the length of the keyword. -/
def startsWithKeyword (text keyword : List UInt8) : Bool := (text.take keyword.length).map lowerAscii == keyword

/-- The keyword modifiers that start with {lit}`s`: {lit}`start of ...`, or
{lit}`subsec` and {lit}`subsecond`, which show milliseconds. -/
def DateTime.applyStartOrSubsecond (p : DateTime) (text : List UInt8) : Option DateTime :=
  if startsWithKeyword text startOfPrefix then p.applyStartOf (text.drop startOfPrefix.length)
  else if equalsKeyword text subsecKeyword || equalsKeyword text subsecondKeyword then some { p with useSubsecond := true }
  else none

/-- The keyword modifiers that start with {lit}`u`: {lit}`unixepoch` reads a raw number
as Unix seconds below {name}`julianMillisecondsLimit`, only as the first modifier;
{lit}`utc` is {name}`DateTime.applyUtc`. -/
def DateTime.applyUnixepochOrUtc (p : DateTime) (index : Nat) (text : List UInt8) : Option DateTime :=
  if equalsKeyword text unixepochKeyword && p.rawSeconds then
    let julianMilliseconds := p.seconds * 1000.0 + Float.ofInt unixEpochJulianMilliseconds
    if index > 1 || julianMilliseconds < 0 || julianMilliseconds ≥ julianMillisecondsLimit then none
    else some (p.ofUnixSeconds julianMilliseconds)
  else if equalsKeyword text utcKeyword then some p.applyUtc
  else none

/-- {lit}`parseModifier`: apply the modifier text to the structure, or {lit}`none` when
SQLite refuses it. The {lit}`index` is the position of the modifier, from 1. The
keywords are {lit}`auto`, {lit}`ceiling`, {lit}`floor`, {lit}`julianday`,
{lit}`localtime`, {lit}`unixepoch`, {lit}`utc`, {lit}`weekday N`, {lit}`start of ...`,
{lit}`subsec` and {lit}`subsecond`; a text that starts with a sign or a digit is
{name}`DateTime.applyNumericModifier`. -/
def DateTime.applyModifier (p : DateTime) (index : Nat) (text : List UInt8) : Option DateTime :=
  match text with
  | [] => none
  | first :: _ =>
    let initial := lowerAscii first
    if initial == 97 then
      if equalsKeyword text autoKeyword && index ≤ 1 then some p.autoAdjust else none
    else if initial == 99 then
      if equalsKeyword text ceilingKeyword then
        some { p.computeJulianDay.clearDateTimeZone with dayOverflow := 0 }
      else none
    else if initial == 102 then
      if equalsKeyword text floorKeyword then
        let p := p.computeJulianDay
        some { p with julianMilliseconds := wrapInt64 (p.julianMilliseconds - p.dayOverflow * 86400000) }.clearDateTimeZone
      else none
    else if initial == 106 then
      if equalsKeyword text juliandayKeyword && index ≤ 1 &&
        p.validJulianMilliseconds && p.rawSeconds then some { p with rawSeconds := false } else none
    else if initial == 108 then
      if equalsKeyword text localtimeKeyword then some p.applyLocaltime else none
    else if initial == 117 then p.applyUnixepochOrUtc index text
    else if initial == 119 then
      if startsWithKeyword text weekdayPrefix then p.applyWeekday (text.drop weekdayPrefix.length) else none
    else if initial == 115 then p.applyStartOrSubsecond text
    else if first == 43 || first == 45 || isDigitByte first then p.applyNumericModifier text
    else none

/-- The text of a value as {lit}`sqlite3_value_text` gives it to C code: NULL has none;
a number is its text; TEXT and BLOB are their bytes up to the first zero byte. -/
def Value.sqliteValueText? : Value → Option (List UInt8)
  | .null => none
  | value@(.integer _) | value@(.real _) => some (bytesBeforeNul value.textBytes)
  | .text bytes | .blob bytes => some (bytesBeforeNul bytes)

/-- The structure of the time value argument after {lit}`setRawDateNumber` or
{lit}`parseDateOrTime`, or {lit}`none` when it is NULL or SQLite cannot read it. An
INTEGER or a REAL is a Julian day number; TEXT and BLOB are parsed. -/
def DateTime.ofArgument (clock : Int) : Value → Option DateTime
  | .integer number => some (DateTime.ofRawNumber (Float.ofInt number))
  | .real bits => some (DateTime.ofRawNumber (Float.ofBits bits))
  | .text bytes | .blob bytes => parseDateOrTime clock (bytesBeforeNul bytes)
  | .null => none

/-- The modifier loop of {lit}`isDate`: apply each modifier in order by
{name}`DateTime.applyModifier`, with its position from {lit}`index`. A NULL modifier or
a refused modifier gives {lit}`none`. -/
def DateTime.applyModifiers : Nat → List Value → DateTime → Option DateTime
  | _, [], p => some p
  | index, modifier :: rest, p => match modifier.sqliteValueText? with
    | none => none
    | some text => match p.applyModifier index text with
      | none => none
      | some p => DateTime.applyModifiers (index + 1) rest p

/-- {lit}`isDate`: the date and time of the time value argument after its modifiers, or
{lit}`none`, which makes the function NULL. With no argument it is {lit}`now` and has no
range check, so a clock after 9999 still gives a value. Else, after the modifiers,
{name}`DateTime.computeJulianDay` must succeed and {name}`validJulianDay` must accept the
result. Without modifiers, a parsed date with a day after 28 is marked as not valid, so
that {name}`DateTime.computeCivilDate` normalizes it: {lit}`2023-02-31` is
{lit}`2023-03-03`. -/
def DateTime.ofArguments (clock : Int) : List Value → Option DateTime
  | [] => DateTime.current clock
  | argument :: modifiers => match DateTime.ofArgument clock argument with
    | none => none
    | some parsed => match DateTime.applyModifiers 1 modifiers parsed with
      | none => none
      | some modified =>
        let p := modified.computeJulianDay
        if p.isError || !validJulianDay p.julianMilliseconds then none
        else some (if modifiers.isEmpty && p.validDate && p.day > 28 then { p with validDate := false } else p)

/-- The time text {lit}`HH:MM:SS`, or {lit}`HH:MM:SS.SSS` with {lit}`subsec`, of
{lit}`timeFunc` and {lit}`datetimeFunc` after {lit}`computeHMS`. The seconds are
truncated, or rounded to milliseconds with {lit}`subsec`. -/
def DateTime.timeText (x : DateTime) : List UInt8 :=
  let secondsText :=
    if x.useSubsecond then
      let milliseconds := doubleToInt32 (1000.0 * x.seconds + 0.5)
      [lastDigitByte (milliseconds.tdiv 10000), lastDigitByte (milliseconds.tdiv 1000), 46,
        lastDigitByte (milliseconds.tdiv 100), lastDigitByte (milliseconds.tdiv 10), lastDigitByte milliseconds]
    else twoDigitBytes (doubleToInt32 x.seconds)
  twoDigitBytes x.hour ++ [58] ++ twoDigitBytes x.minute ++ [58] ++ secondsText

/-- The date text {lit}`YYYY-MM-DD` of {lit}`dateFunc` and {lit}`datetimeFunc` after
{lit}`computeYMD`, by {name}`dateText`. -/
def DateTime.dateText (x : DateTime) : List UInt8 := Belay.Sqlite.Model.dateText ⟨x.year, x.month, x.day⟩

/-- {lit}`strftimeFunc`: the format text of the first argument with the date and time of
the rest, after {lit}`computeJD` and {lit}`computeYMD_HMS`. NULL when there is no
argument, the format is NULL, the time value or a modifier cannot be read, or the format
has an unknown specifier. An empty result is the empty text. -/
def strftimeValue (clock : Int) : List Value → Value
  | [] => .null
  | format :: timeValues => match format.sqliteValueText?, DateTime.ofArguments clock timeValues with
    | some formatBytes, some x =>
      match strftimeText x.computeJulianDay.computeCivilDate.computeTimeOfDay formatBytes with
      | some text => .text text
      | none => .null
    | some _, none | none, some _ | none, none => .null

/-- The value that SQLite 3.51.0 gives for a call of the date and time function with
these SQL argument values, when the statement's clock ({lit}`xCurrentTimeInt64`) is
{lit}`clock` Julian-day milliseconds. The arguments are, for {lit}`strftime`, the format
and then the time value and its modifiers; for the other functions, the time value and
its modifiers. No time value is {lit}`now`. Text results are TEXT, {lit}`julianday` is a REAL and
{lit}`unixepoch` is an INTEGER, or a REAL with {lit}`subsec`. A value that SQLite cannot
read, or a modifier that SQLite refuses, gives NULL. For example,
{lean}`Resolved.DateFunction.date.value 0 [.integer 2451545]` is the text
{lit}`2000-01-01`. -/
def Resolved.DateFunction.value (function : Resolved.DateFunction) (clock : Int) (arguments : List Value) : Value :=
  match function with
  | .strftime => strftimeValue clock arguments
  | .julianday | .unixepoch | .datetime | .time | .date =>
    match DateTime.ofArguments clock arguments with
    | none => .null
    | some x => match function with
      | .julianday => realValue (Float.ofInt x.computeJulianDay.julianMilliseconds / 86400000.0)
      | .unixepoch =>
        let x := x.computeJulianDay
        if x.useSubsecond then realValue (Float.ofInt (x.julianMilliseconds - unixEpochJulianMilliseconds) / 1000.0)
        else .integer (x.julianMilliseconds.tdiv 1000 - unixEpochJulianMilliseconds / 1000)
      | .datetime =>
        let x := x.computeCivilDate.computeTimeOfDay
        .text (x.dateText ++ [32] ++ x.timeText)
      | .time => .text x.computeTimeOfDay.timeText
      | .date => .text x.computeCivilDate.dateText
      | .strftime => strftimeValue clock arguments

end Belay.Sqlite.Model
