# Integrated client protocol

## Four replay traces

Both clients start with next identity zero. Warehouse starts with three
available and zero reserved. Enumerate the first two approval decisions
in order yes/yes, yes/no, no/yes, no/no. Cards start in order ABC. Use
ABC, ACB, BAC, BCA, CAB, CBA for one shuffle and all 36 ordered pairs in
that order for two shuffles. A shuffle resets the whole deck. Positions
are zero-based. A question mark means the request ran but its reply
was lost.

| Trace | Requests and observed replies in order |
| --- | --- |
| Warehouse | reserve 2 → ?, available → 1, available → 3 |
| Warehouse long | reserve 2 → ?, reserve 1 → ?, release 1 → ?, available → 3, reserve 9 → insufficient |
| Cards | shuffle → done, peek → A, draw → ?, peek → B, peek → A |
| Cards long | shuffle → ?, position C → 1, draw → ?, size → 2, peek → C, shuffle → ?, peek → B |

For each prefix, including empty, execute the lowered handler directly
in each numbered world, without using search or replay. Carry the state
and next identity through each event. Match a seen reply exactly. A
lost reply admits any modeled reply, including errors. Compare the
ordered table of matching worlds, stocks or remaining cards and size,
and next identities with replay both at interruption and after completion.
Apply the same budget at each event, ranging over 0–12 for warehouse
and 0–16 for cards. This gives (4 + 6) × 13 + (6 + 8) × 17 = 368
combinations. Require completion within another 1,000 visits with at
most 64 completed nodes. Retain all successors after the first witness.

## Thirty regression checks

The warehouse checks use stock pairs (available, reserved). A number
after the pair denotes the next identity.

1. Search for refusals of reserve 2 finds only the false decision with (3,0), 1.
2. Declining reserve 2 reports declined and leaves (3,0), 1.
3. Declining then approving two requests for 2 reports declined then accepted and leaves (1,2), 2.
4. Reserve 4 reports insufficient and leaves (3,0), 0.
5. Approve reserve 2, release 1 and read availability. Both writes succeed and the read returns 2 with (2,1), 1.
6. The first warehouse event leaves distinct stocks (1,2) and (3,0).
7. The first two events leave only (1,2).
8. The third event excludes all stocks.
9. Compare every warehouse prefix and budget with direct enumeration.
10. Repeat for warehouse long.
11. Direct enumeration after the first event gives (1,2) in worlds 0 and 1 and (3,0) in 2 and 3, all at identity 1.
12. Removing rollback changes the latter two stocks to (1,0), violating conservation. Check all four results at identity 1.
13. After one node on the first event, replay remains unfinished.
14. That checkpoint has no completed nodes.
15. Append the second event with another one-node budget and finish. Only (1,2) remains.
16. Search finds ACB as the sole counterexample to B necessarily following A.
17. The six shuffle orders are distinct.
18. Shuffle to CAB and peek twice. Both replies are C. B moves from position 2 to 1 after drawing C. Size is 2. Draw A, B and then nothing. Finish empty at identity 1.
19. Shuffle to CAB, draw C, shuffle to BCA and peek B. The remaining deck is BCA of size 3 at identity 2.
20. Shuffle then size asks no question.
21. Shuffle, draw and size together ask one question.
22. The first cards event leaves six distinct decks.
23. The first two events leave ABC and ACB.
24. The lost draw leaves BC and CB.
25. The fourth event leaves BC.
26. The fifth event excludes every deck.
27. Compare every cards prefix and budget with direct enumeration.
28. Repeat for cards long over all order pairs.
29. Complete the shuffle and spend one node on the peek. Six nodes remain pending and none is complete.
30. Spend one node per event through the fourth cards event and finish. Only BC remains.
