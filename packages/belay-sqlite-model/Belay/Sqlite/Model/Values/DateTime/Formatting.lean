module

public import Belay.Sqlite.Model.Values.DateTime.Core
import Belay.Sqlite.Model.Values.Scalar.NumericText

public section

set_option doc.verso true

/-! The conversions of SQLite's own printf ({lit}`sqlite3_str_vappendf` of the pinned
3.51.0 source) that {lit}`strftimeFunc` uses (ADR 0012, amendment 5, slice 6f), over the
front end of {lit}`RealText.lean`: {lit}`%d` with a width, with or without zeros,
{lit}`%lld`, {lit}`%.3f`, {lit}`%06.3f` and {lit}`%.16g`. The floating-point conversions
use {lit}`sqlite3FpDecode` without the {lit}`!` flag, so they round to at most 16
significant digits. Every double that {lit}`strftimeFunc` formats is finite; the port
has no branch for NaN or infinity. -/

namespace Belay.Sqlite.Model

/-- The bytes of the decimal digits of a natural number, most significant first. -/
def decimalDigitBytes (value : Nat) : List UInt8 := (decimalDigits value).map digitByte

/-- An integer by {lit}`%Wd`, {lit}`%0Wd` or {lit}`%lld` (width 0): a minus for a
negative number, the digits of its magnitude, and padding to the width. With
{lit}`zeroPad` the zeros go after the sign; else spaces go before it. -/
def formatInteger (width : Nat) (zeroPad : Bool) (value : Int) : List UInt8 :=
  let digits := decimalDigitBytes value.natAbs
  let sign : List UInt8 := if value < 0 then [45] else []
  let precision := if zeroPad then width - sign.length else 0
  let body := sign ++ List.replicate (precision - digits.length) 48 ++ digits
  List.replicate (width - body.length) 32 ++ body

/-- A double by {lit}`%.Pf` or {lit}`%0W.Pf`: the sign, then {name}`fixedDigitBytes`
after rounding to {lit}`precision` digits after the point. With {lit}`zeroPad`, zeros
after the sign fill the text to the width. -/
def formatFixed (width : Nat) (zeroPad : Bool) (precision : Nat) (value : Float) : List UInt8 :=
  let (negative, digits, point) := decodeDouble Bool.false value (-(precision : Int))
  let sign : List UInt8 := if negative then [45] else []
  let body := fixedDigitBytes Bool.false digits point precision
  let padding := if zeroPad then width - (sign.length + body.length) else 0
  sign ++ List.replicate padding 48 ++ body

/-- The significant digits of {lit}`%.16g`, which {lit}`strftime` uses for {lit}`%J`. -/
def julianDayTextDigits : Nat := 16

/-! The format specifiers of {lit}`strftimeFunc` in the pinned SQLite 3.51.0
{lit}`date.c` (ADR 0012, amendment 5, slice 6f, owner decision 3). Each specifier reads
a {name}`Belay.Sqlite.Model.DateTime` after {lit}`computeJD` and {lit}`computeYMD_HMS`; the week and day
helpers {lit}`daysAfterJan01`, {lit}`daysAfterMonday` and {lit}`daysAfterSunday` follow
the C code. -/

/-- The Julian day milliseconds of 1970-01-01 00:00:00, the Unix epoch. -/
def unixEpochJulianMilliseconds : Int := 210866760000000

/-- The milliseconds of one day. -/
def millisecondsPerDay : Int := 86400000

/-- {lit}`daysAfterJan01`: the days from January 1 of the year to the date, from 0.
SQLite computes the Julian day of January 1 with the same time of day by
{name}`DateTime.computeJulianDay`. -/
def DateTime.daysAfterJanuaryFirst (p : DateTime) : Int :=
  let januaryFirst := { p with validJulianMilliseconds := false, month := 1, day := 1 }.computeJulianDay
  (p.julianMilliseconds - januaryFirst.julianMilliseconds + 43200000).tdiv millisecondsPerDay

/-- {lit}`daysAfterMonday`: the day of the week, 0 for Monday to 6 for Sunday. -/
def DateTime.daysAfterMonday (p : DateTime) : Int :=
  ((p.julianMilliseconds + 43200000).tdiv millisecondsPerDay).tmod 7

/-- {lit}`daysAfterSunday`: the day of the week, 0 for Sunday to 6 for Saturday. -/
def DateTime.daysAfterSunday (p : DateTime) : Int :=
  ((p.julianMilliseconds + 129600000).tdiv millisecondsPerDay).tmod 7

/-- The Thursday of the ISO week of the date, as {lit}`%G`, {lit}`%g` and {lit}`%V`
compute it: the Julian day moved by {lit}`3 - daysAfterMonday` days, then
{name}`DateTime.computeCivilDate`. A move out of the valid range gives the cleared
structure of {name}`DateTime.error`. -/
def DateTime.isoWeekThursday (p : DateTime) : DateTime :=
  { p with julianMilliseconds := p.julianMilliseconds + (3 - p.daysAfterMonday) * millisecondsPerDay,
           validDate := false }.computeCivilDate

/-- The hour on a 12-hour clock, 12 for hour 0, as {lit}`%I` and {lit}`%l` write it. -/
def twelveHour (hour : Int) : Int :=
  let hour := if hour > 12 then hour - 12 else hour
  if hour == 0 then 12 else hour

/-- The format specifiers of {lit}`strftimeFunc`, each after a {lit}`%`. -/
inductive StrftimeSpecifier where
  /-- {lit}`%d`: the day of the month, {lit}`01` to {lit}`31`. -/
  | dayOfMonth
  /-- {lit}`%e`: the day of the month with a leading space. -/
  | dayOfMonthSpaced
  /-- {lit}`%f`: the seconds with milliseconds, {lit}`SS.SSS`. -/
  | fractionalSeconds
  /-- {lit}`%F`: the date {lit}`YYYY-MM-DD`. -/
  | isoDate
  /-- {lit}`%G`: the year of the ISO week. -/
  | isoYear
  /-- {lit}`%g`: the last two digits of the year of the ISO week. -/
  | isoYearShort
  /-- {lit}`%H`: the hour, {lit}`00` to {lit}`24`. -/
  | hour
  /-- {lit}`%k`: the hour with a leading space. -/
  | hourSpaced
  /-- {lit}`%I`: the hour on a 12-hour clock, {lit}`01` to {lit}`12`. -/
  | twelveHourPadded
  /-- {lit}`%l`: the hour on a 12-hour clock with a leading space. -/
  | twelveHourSpaced
  /-- {lit}`%j`: the day of the year, {lit}`001` to {lit}`366`. -/
  | dayOfYear
  /-- {lit}`%J`: the Julian day number. -/
  | julianDay
  /-- {lit}`%m`: the month, {lit}`01` to {lit}`12`. -/
  | month
  /-- {lit}`%M`: the minute. -/
  | minute
  /-- {lit}`%p`: {lit}`AM` or {lit}`PM`. -/
  | meridiemUpper
  /-- {lit}`%P`: {lit}`am` or {lit}`pm`. -/
  | meridiemLower
  /-- {lit}`%R`: {lit}`HH:MM`. -/
  | hourMinute
  /-- {lit}`%s`: the Unix time in seconds. -/
  | unixSeconds
  /-- {lit}`%S`: the whole seconds. -/
  | seconds
  /-- {lit}`%T`: {lit}`HH:MM:SS`. -/
  | timeOfDay
  /-- {lit}`%u`: the day of the week, 1 for Monday to 7 for Sunday. -/
  | weekdayFromMonday
  /-- {lit}`%w`: the day of the week, 0 for Sunday to 6 for Saturday. -/
  | weekdayFromSunday
  /-- {lit}`%U`: the week of the year; the first Sunday starts week 01. -/
  | weekFromSunday
  /-- {lit}`%V`: the ISO week of the year, {lit}`01` to {lit}`53`. -/
  | isoWeek
  /-- {lit}`%W`: the week of the year; the first Monday starts week 01. -/
  | weekFromMonday
  /-- {lit}`%Y`: the year. -/
  | year
  /-- {lit}`%%`: a percent sign. -/
  | percent
  deriving Repr, DecidableEq

/-- The specifier of the byte after a {lit}`%`, or {lit}`none` for a byte that
{lit}`strftimeFunc` does not know, which makes the result NULL. -/
def StrftimeSpecifier.ofByte (byte : UInt8) : Option StrftimeSpecifier :=
  match byte.toNat with
  | 100 => some .dayOfMonth | 101 => some .dayOfMonthSpaced | 102 => some .fractionalSeconds
  | 70 => some .isoDate | 71 => some .isoYear | 103 => some .isoYearShort
  | 72 => some .hour | 107 => some .hourSpaced | 73 => some .twelveHourPadded
  | 108 => some .twelveHourSpaced | 106 => some .dayOfYear | 74 => some .julianDay
  | 109 => some .month | 77 => some .minute | 112 => some .meridiemUpper
  | 80 => some .meridiemLower | 82 => some .hourMinute | 115 => some .unixSeconds
  | 83 => some .seconds | 84 => some .timeOfDay | 117 => some .weekdayFromMonday
  | 119 => some .weekdayFromSunday | 85 => some .weekFromSunday | 86 => some .isoWeek
  | 87 => some .weekFromMonday | 89 => some .year | 37 => some .percent
  | _ => none

/-- The greatest seconds that {lit}`%f` writes. -/
def maximumFractionalSeconds : Float := 59.999

/-- The bytes that a specifier writes for the date and time {lit}`x`. -/
def StrftimeSpecifier.text (x : DateTime) : StrftimeSpecifier → List UInt8
  | .dayOfMonth => formatInteger 2 true x.day
  | .dayOfMonthSpaced => formatInteger 2 false x.day
  | .fractionalSeconds =>
    formatFixed 6 true 3 (if x.seconds > maximumFractionalSeconds then maximumFractionalSeconds else x.seconds)
  | .isoDate => formatInteger 4 true x.year ++ [45] ++ formatInteger 2 true x.month ++ [45] ++ formatInteger 2 true x.day
  | .isoYear => formatInteger 4 true x.isoWeekThursday.year
  | .isoYearShort => formatInteger 2 true (x.isoWeekThursday.year.tmod 100)
  | .hour => formatInteger 2 true x.hour
  | .hourSpaced => formatInteger 2 false x.hour
  | .twelveHourPadded => formatInteger 2 true (twelveHour x.hour)
  | .twelveHourSpaced => formatInteger 2 false (twelveHour x.hour)
  | .dayOfYear => formatInteger 3 true (x.daysAfterJanuaryFirst + 1)
  | .julianDay => formatGeneral julianDayTextDigits Bool.false (Float.ofInt x.julianMilliseconds / 86400000.0)
  | .month => formatInteger 2 true x.month
  | .minute => formatInteger 2 true x.minute
  | .meridiemUpper => if x.hour ≥ 12 then [80, 77] else [65, 77]
  | .meridiemLower => if x.hour ≥ 12 then [112, 109] else [97, 109]
  | .hourMinute => formatInteger 2 true x.hour ++ [58] ++ formatInteger 2 true x.minute
  | .unixSeconds =>
    if x.useSubsecond then formatFixed 0 false 3 (Float.ofInt (x.julianMilliseconds - unixEpochJulianMilliseconds) / 1000.0)
    else formatInteger 0 false (x.julianMilliseconds.tdiv 1000 - unixEpochJulianMilliseconds / 1000)
  | .seconds => formatInteger 2 true (doubleToInt32 x.seconds)
  | .timeOfDay => formatInteger 2 true x.hour ++ [58] ++ formatInteger 2 true x.minute ++ [58] ++
      formatInteger 2 true (doubleToInt32 x.seconds)
  | .weekdayFromMonday => let day := x.daysAfterSunday; [lastDigitByte (if day == 0 then 7 else day)]
  | .weekdayFromSunday => [lastDigitByte x.daysAfterSunday]
  | .weekFromSunday => formatInteger 2 true ((x.daysAfterJanuaryFirst - x.daysAfterSunday + 7).tdiv 7)
  | .isoWeek => formatInteger 2 true (x.isoWeekThursday.daysAfterJanuaryFirst.tdiv 7 + 1)
  | .weekFromMonday => formatInteger 2 true ((x.daysAfterJanuaryFirst - x.daysAfterMonday + 7).tdiv 7)
  | .year => formatInteger 4 true x.year
  | .percent => [37]

/-- The loop of {lit}`strftimeFunc` over the format: other bytes are copied; a
{lit}`%` and the next byte write the specifier's text. An unknown specifier, or a
{lit}`%` at the end, gives {lit}`none`, which is NULL. -/
def strftimeText (x : DateTime) : List UInt8 → Option (List UInt8)
  | [] => some []
  | 37 :: code :: rest => match StrftimeSpecifier.ofByte code, strftimeText x rest with
    | some specifier, some text => some (specifier.text x ++ text)
    | some _, none | none, some _ | none, none => none
  | [37] => none
  | byte :: rest => (strftimeText x rest).map (byte :: ·)

/-! The {lit}`localtime` and {lit}`utc` modifiers of the pinned SQLite 3.51.0
{lit}`date.c` (ADR 0012, amendment 5, slice 6g, owner decision 6): {lit}`toLocaltime`
and the inverse loop of {lit}`utc`. SQLite calls the C library's {lit}`localtime_r`.
The model implements the time zone UTC, in which the recorder runs SQLite
({lit}`TZ=UTC0`); the execution profile refuses other zones. In UTC,
{lit}`localtime_r` has no offset and no daylight saving time, and it cannot fail for the
times that {lit}`toLocaltime` gives it, so the error {lit}`local time unavailable` cannot
occur. -/

/-- The broken-down time ({lit}`struct tm`) that {lit}`localtime_r` gives: the
calendar fields of a Unix time. -/
structure BrokenDownTime where
  /-- The year ({lit}`tm_year + 1900`). -/
  year : Int
  /-- The month 1 to 12 ({lit}`tm_mon + 1`). -/
  month : Int
  /-- The day of the month ({lit}`tm_mday`). -/
  day : Int
  /-- The hour ({lit}`tm_hour`). -/
  hour : Int
  /-- The minute ({lit}`tm_min`). -/
  minute : Int
  /-- The whole seconds ({lit}`tm_sec`). -/
  second : Int

/-- {lit}`localtime_r` in the time zone UTC, for a Unix time from 0 to below
{lit}`2^31` seconds, the range that {lit}`toLocaltime` gives it: the
Gregorian calendar date by {name}`civilDateOfValidClock` and the time of day, with no
offset and no leap seconds. Only the time zone UTC is modeled; another zone needs its
own offsets here. -/
def utcLocaltime (unixSeconds : Int) : BrokenDownTime :=
  let date := civilDateOfValidClock (unixSeconds * 1000 + unixEpochJulianMilliseconds)
  let secondOfDay := unixSeconds.emod 86400
  { year := date.year, month := date.month, day := date.day, hour := secondOfDay / 3600,
    minute := secondOfDay % 3600 / 60, second := secondOfDay % 60 }

/-- The Julian day milliseconds of 1970-01-01 00:00:00: below it, {lit}`toLocaltime` maps
the year into the range that {lit}`localtime_r` handles. -/
def localtimeRangeStart : Int := 2108667600 * 100000

/-- The Julian day milliseconds of 2038-01-18 12:00:00: above it, {lit}`toLocaltime`
maps the year into the range that {lit}`localtime_r` handles. -/
def localtimeRangeEnd : Int := 2130141456 * 100000

/-- The base year of the mapping in {lit}`toLocaltime`. A year outside 1970 to 2037 moves
to {lit}`2000 + Y%4`, which has the same leap-year rule for every year divisible by 4. -/
def localtimeBaseYear : Int := 2000

/-- {lit}`toLocaltime` in the time zone UTC: move the time to local time and set the
date and the time from {name}`utcLocaltime`. A Julian day outside
{name}`localtimeRangeStart` to {name}`localtimeRangeEnd` is first moved by whole years to
a year near {name}`localtimeBaseYear`, and the year difference is subtracted again after
the call. The seconds keep the milliseconds of the Julian day. The result has a valid
date and time, no valid Julian day and no error. The time zone is always UTC in the
model, because the execution profile accepts only UTC. -/
def DateTime.toLocaltime (p : DateTime) : DateTime :=
  let p := p.computeJulianDay
  let (unixSeconds, yearShift) :=
    if p.julianMilliseconds < localtimeRangeStart || p.julianMilliseconds > localtimeRangeEnd then
      let x := p.computeCivilDate.computeTimeOfDay
      let yearShift := localtimeBaseYear + x.year.tmod 4 - x.year
      let x := { x with year := x.year + yearShift, validJulianMilliseconds := false }.computeJulianDay
      (x.julianMilliseconds.tdiv 1000 - unixEpochJulianMilliseconds / 1000, yearShift)
    else (p.julianMilliseconds.tdiv 1000 - unixEpochJulianMilliseconds / 1000, 0)
  let localTime := utcLocaltime unixSeconds
  { p with year := localTime.year - yearShift, month := localTime.month, day := localTime.day,
           hour := localTime.hour, minute := localTime.minute,
           seconds := Float.ofInt localTime.second + Float.ofInt (p.julianMilliseconds.tmod 1000) * 0.001,
           validDate := true, validTime := true, validJulianMilliseconds := false,
           rawSeconds := false, timezoneMinutes := 0, isError := false }

/-- The {lit}`localtime` modifier: {name}`DateTime.toLocaltime` unless the time is
already local, then the time is marked as local and not UTC. -/
def DateTime.applyLocaltime (p : DateTime) : DateTime :=
  { (if p.isLocal then p else p.toLocaltime) with isUtc := false, isLocal := true }

/-- The number of extra guesses of the {lit}`utc` loop after the first one: SQLite stops
after four guesses at most. -/
def utcGuessRetries : Nat := 3

/-- The guess loop of the {lit}`utc` modifier: convert the guess to local time and back
to a Julian day; when it differs from the original local time, correct the guess by the
error and try again, at most {lit}`retries` more times. The result is the last guess. -/
def utcGuess (original : Int) : Nat → Int → Int
  | retries, guess =>
    let localTime := ({ julianMilliseconds := guess, validJulianMilliseconds := true } : DateTime).toLocaltime
    let error := localTime.computeJulianDay.julianMilliseconds - original
    match retries with
    | 0 => guess
    | retries + 1 => if error == 0 then guess else utcGuess original retries (wrapInt64 (guess - error))

/-- The {lit}`utc` modifier: when the time is not known to be UTC, find the UTC time
whose local time is the current value by {name}`utcGuess`. The result is a cleared
structure with only that Julian day, marked as UTC; this also clears {lit}`subsec`. -/
def DateTime.applyUtc (p : DateTime) : DateTime :=
  if p.isUtc then p else
  let original := p.computeJulianDay.julianMilliseconds
  { julianMilliseconds := utcGuess original utcGuessRetries original, validJulianMilliseconds := true,
    isUtc := true }

end Belay.Sqlite.Model
