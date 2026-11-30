-- Probe 4: JSON aggregates over BLOB and numeric labels, group_concat when a value holds
-- the separator, and avg and total over an integer overflow in two orders.
-- Run: sqlite3 :memory: < p4.sql. The first two queries end with the error
-- 'JSON cannot hold BLOB values'; that is the expected output.
SELECT 'blob json arr', json_group_array(x) FROM (SELECT x'4142' AS x);
SELECT 'blob json obj', json_group_object('k', x) FROM (SELECT x'4142' AS x);
SELECT 'blob label', json_group_object(x, 1) FROM (SELECT x'4142' AS x);
SELECT 'num label', json_group_object(x, 1) FROM (SELECT 1.0 AS x UNION ALL SELECT 1);
CREATE TABLE g1(x);
CREATE TABLE g2(x);
INSERT INTO g1 VALUES ('a'),('a,a');
INSERT INTO g2 VALUES ('a,a'),('a');
SELECT 'g1', group_concat(x) FROM g1;
SELECT 'g2', group_concat(x) FROM g2;
CREATE TABLE v1(x);
CREATE TABLE v2(x);
INSERT INTO v1 VALUES (9223372036854775807),(1),(-1);
INSERT INTO v2 VALUES (-1),(1),(9223372036854775807);
SELECT 'v1 avg', printf('%!.20g', avg(x)), printf('%!.20g', total(x)) FROM v1;
SELECT 'v2 avg', printf('%!.20g', avg(x)), printf('%!.20g', total(x)) FROM v2;
SELECT 'count distinct native', count(DISTINCT x) FROM v1;
SELECT 'gc text of int vs text', group_concat(x) FROM (SELECT 1 AS x UNION ALL SELECT '1' UNION ALL SELECT 1.0);
