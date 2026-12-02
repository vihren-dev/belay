-- Probe 1: sum, total and avg in two insertion orders of the same values (REAL inputs,
-- a large integer with a REAL, integer overflow, and inputs after an overflow). Lines a to h
-- and i1, i2 compare the two orders. Run: sqlite3 :memory: < p1.sql. The queries i1, i5 and i6
-- end with the error 'integer overflow'; that is the expected output.
SELECT sqlite_version();
CREATE TABLE a(x);
CREATE TABLE b(x);
INSERT INTO a VALUES (-1.1),(0.1),(-1e16);
INSERT INTO b VALUES (-1e16),(-1.1),(0.1);
SELECT 'a', printf('%.17g', sum(x)), printf('%.17g', total(x)), printf('%.17g', avg(x)) FROM a;
SELECT 'b', printf('%.17g', sum(x)), printf('%.17g', total(x)), printf('%.17g', avg(x)) FROM b;
CREATE TABLE c(x);
CREATE TABLE d(x);
INSERT INTO c VALUES (15032753528003299),(-2.4592126903026958e-14);
INSERT INTO d VALUES (-2.4592126903026958e-14),(15032753528003299);
SELECT 'c', printf('%.17g', sum(x)), typeof(sum(x)) FROM c;
SELECT 'd', printf('%.17g', sum(x)), typeof(sum(x)) FROM d;
CREATE TABLE e(x);
CREATE TABLE f(x);
INSERT INTO e VALUES (-9007199254740993),(9007199254740993),(0.1);
INSERT INTO f VALUES (0.1),(-9007199254740993),(9007199254740993);
SELECT 'e', printf('%.17g', sum(x)) FROM e;
SELECT 'f', printf('%.17g', sum(x)) FROM f;
CREATE TABLE g(x);
CREATE TABLE h(x);
INSERT INTO g VALUES (1e308),(-1e308),(1e308);
INSERT INTO h VALUES (1e308),(1e308),(-1e308);
SELECT 'g', sum(x), total(x), avg(x) FROM g;
SELECT 'h', sum(x), total(x), avg(x) FROM h;
CREATE TABLE i1(x);
CREATE TABLE i2(x);
INSERT INTO i1 VALUES (9223372036854775807),(1),(-1);
INSERT INTO i2 VALUES (9223372036854775807),(-1),(1);
SELECT 'i2', sum(x) FROM i2;
SELECT 'i1', sum(x) FROM i1;
SELECT 'i1 total', total(x), avg(x) FROM i1;
CREATE TABLE i3(x);
INSERT INTO i3 VALUES (9223372036854775807),(1),(-1),(0.0);
SELECT 'i3 real after overflow', sum(x), typeof(sum(x)) FROM i3;
CREATE TABLE i4(x);
INSERT INTO i4 VALUES (9223372036854775807),(1),(-1),('abc');
SELECT 'i4 text after overflow', sum(x), typeof(sum(x)) FROM i4;
CREATE TABLE i5(x);
INSERT INTO i5 VALUES (9223372036854775807),(1),(-1),('5');
SELECT 'i5 int text after overflow', sum(x) FROM i5;
SELECT 'i6 subquery order', sum(x) FROM (SELECT x FROM i2 ORDER BY x DESC);
SELECT 'i7 subquery order', sum(x) FROM (SELECT x FROM i2 ORDER BY x ASC);
