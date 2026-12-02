-- Probe 2: the integer part of the sums of probe 1, which the CLI shows rounded, to show
-- that the two orders give different values. Run: sqlite3 :memory: < p2.sql.
CREATE TABLE a(x);
CREATE TABLE b(x);
CREATE TABLE a3(x);
INSERT INTO a VALUES (-1.1),(0.1),(-1e16);
INSERT INTO b VALUES (-1e16),(-1.1),(0.1);
INSERT INTO a3 VALUES (0.1),(-1.1),(-1e16);
SELECT 'a', CAST(sum(x) AS INTEGER), sum(x) = -1.0000000000000002e16 FROM a;
SELECT 'b', CAST(sum(x) AS INTEGER), sum(x) = -1.0000000000000002e16 FROM b;
SELECT 'a3', CAST(sum(x) AS INTEGER) FROM a3;
CREATE TABLE c(x);
CREATE TABLE d(x);
INSERT INTO c VALUES (15032753528003299),(-2.4592126903026958e-14);
INSERT INTO d VALUES (-2.4592126903026958e-14),(15032753528003299);
SELECT 'c', CAST(sum(x) AS INTEGER) FROM c;
SELECT 'd', CAST(sum(x) AS INTEGER) FROM d;
SELECT 'e-order', printf('%!.20g', sum(x)) FROM b;
