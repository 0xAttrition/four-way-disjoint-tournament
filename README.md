# Four-Way Disjoint Tournament (Order 177)

0xAttrition, 2026

A 177-vertex tournament whose Banks, Slater, Copeland, and Bipartisan sets are all nonempty and mutually pairwise disjoint, formalized in Lean 4 without Mathlib.

## Background

A tournament is a round robin with no draws. Four classic ways to pick its winners are:

- Copeland: the players with the most wins.
- Slater: the players who come first in a ranking that contradicts as few results as possible.
- Banks: the players at the top of a transitive subtournament that cannot be extended.
- Bipartisan: the players played with positive probability in the unique mixed Nash equilibrium of the symmetric zero-sum tournament game.

Laffond and Laslier (1991) showed that Banks, Slater, and Copeland can be pairwise disjoint (recently reduced to 18 vertices in `0xAttrition/triple-disjoint-tournament`). Brandt and Grundbacher (2026) resolved a 30-year open problem by constructing a 36-vertex tournament separating Banks and Bipartisan, where Copeland equals Bipartisan.

This repository gives, to our knowledge, the first explicit tournament where all four sets (Banks, Slater, Copeland, and Bipartisan) are nonempty and mutually pairwise disjoint, proving an upper bound of order at most 177 in Lean 4.

## Construction

The tournament is a modular composition on an 11-vertex quotient `Q11` with block sizes `[1, 1, 36, 36, 36, 23, 21, 1, 3, 18, 1]` (total 177 vertices):

- Blocks 2, 3, and 4 are three copies of the 36-vertex Brandt-Grundbacher tournament (`BG36`). Because blocks 2, 3, and 4 form a 3-cycle in `Q11` that beats all other blocks with positive margin in the Nash equilibrium, the Bipartisan set is the union of the three 9-vertex bipartisan supports of `BG36` (27 vertices total).
- The remaining blocks are near-regular tournaments (or singletons) sized to pull the unique Copeland winner to vertex 1 and the unique Slater winner to vertex 0 without disturbing the Bipartisan equilibrium or letting 0, 1, or any Bipartisan vertex enter the Banks set.

The exact quotient matrix, block weights, and full 177-vertex specification are stored in `t177_data.json`.

Summary of the four solution sets on `T177`:

- Copeland set: `{1}`, with 102 wins (every other vertex has at most 101 wins).
- Slater set: `{0}`, with weighted quotient cost 3416 (every other top vertex costs at least 3419 on the quotient, and internal block costs cancel out).
- Bipartisan set: 27 vertices (the 9-vertex bipartisan support inside each of blocks 2, 3, and 4), certified by an exact integer Nash equilibrium vector.
- Banks set: nonempty (for example, vertex 11 is in the Banks set) and disjoint from `{0}`, `{1}`, and all 27 Bipartisan vertices.

## Proof

The definitions and main theorem (`FourWayDisjoint.exists_four_way_disjoint_tournament_order_177`) are in `Challenge.lean`.

- `FourWayDisjoint/Bipartisan.lean`: Proves skew-symmetric complementary slackness and certifies the exact 27-vertex Bipartisan set with integer arithmetic.
- `FourWayDisjoint/CopelandBanks.lean`: Proves `CO(T177) = {1}` by exact block out-degree sums; proves `0, 1 ∉ BA(T177)` by modular projection to `Q11`; proves `BP(T177) ∩ BA(T177) = ∅` via modular projection to `BG36` and a kernel-checked pruned DFS certificate on `BG36`; proves `BA(T177) ≠ ∅`.
- `FourWayDisjoint/SlaterDP.lean`: Kernel-checked 2,048-entry Held-Karp dynamic programming table on `Q11` proving minimum weighted upsets 3416 overall and at least 3419 for any ordering not starting at 0.
- `FourWayDisjoint/Slater.lean`: Proves modular Slater collapse (making every block contiguous never increases upsets) and cancels internal block optima via `Classical.choice`, concluding `SL(T177) = {0}`.

## Build

Needs Lean 4.36.0. Mathlib is not used.

```bash
lake build
```

The proof uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `native_decide`.

## References

- F. Brandt, F. Grundbacher. The Banks set and the bipartisan set may be disjoint. Social Choice and Welfare 66(2) (2026), 349-355, arXiv:2308.01881v3.
- G. Laffond, J.-F. Laslier, M. Le Breton. The bipartisan set of a tournament game. Games and Economic Behavior 5 (1993), 182-201.
- G. Laffond, J.-F. Laslier. Slater's winners of a tournament may not be in the Banks set. Social Choice and Welfare 8(4) (1991), 355-363.
- H. Moulin. Choosing from a tournament. Social Choice and Welfare 3 (1986), 271-291.
- O. Hudry. A smallest tournament for which the Banks set and the Copeland set are disjoint. Social Choice and Welfare 16 (1999), 137-143.
- P. Ostergard, V. Vaskelainen. A tournament of order 14 with disjoint Banks and Slater sets. Discrete Applied Mathematics 158 (2010), 588-591.

## Citation

```bibtex
@misc{attrition2026fourway,
  author = {{0xAttrition}},
  title  = {An order-177 tournament with mutually pairwise-disjoint Banks, Slater, Copeland, and Bipartisan sets},
  year   = {2026},
  url    = {https://github.com/0xAttrition/four-way-disjoint-tournament}
}
```
