# The 177-vertex four-way tournament

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24912573.svg)](https://doi.org/10.5281/zenodo.24912573)

0xAttrition, 2026

A 177-vertex tournament with disjoint Banks, Slater, Copeland and bipartisan sets.

![The 177-vertex tournament](tournament.png)

All 177 vertices and 15,576 arcs. Each arc has its winner's color and fades toward the loser. Gray vertices are in none of the four sets.

A tournament is a round robin with no draws. There are several standard ways to pick its winners:

- Copeland: the players with the most wins.
- Slater: the players who come first in a ranking that contradicts as few results as possible.
- Banks: the players at the top of a transitive subtournament that cannot be extended.
- Bipartisan: the players used by the optimal mixed strategy when two people each pick a player and the better one wins.

Laffond and Laslier (1991) showed that the first three can be pairwise disjoint, and [18 vertices](https://github.com/0xAttrition/triple-disjoint-tournament) are enough. Brandt and Grundbacher (2026) settled an open problem with a 36-vertex tournament whose Banks and bipartisan sets are disjoint. Its Copeland set equals its bipartisan set. This repository gives, to our knowledge, the first explicit tournament where all four sets are pairwise disjoint, and proves it in Lean 4.

Any such tournament also has disjoint Banks and bipartisan sets, and whether that was possible was open until Brandt and Grundbacher's preprint (arXiv 2308.01881, 2023). An earlier four-way example would have to be newer than that. A web search and the titles OpenAlex lists as citing their paper or Laffond and Laslier (1991) turned up none (December 2026).

Plugging the known examples into each other does not give this directly. Banks and bipartisan winners carry over from the blocks, but Copeland and Slater winners depend on the block sizes, so the base tournament and the sizes had to be found together.

We don't know whether 177 is minimal. Banks and Copeland alone need 13 vertices (Hudry 1999), so the minimum is between 13 and 177.

## The tournament

An 11-vertex tournament with each vertex replaced by a block. Row i, column j is 1 if block i beats block j.

```text
 i  row          size
 0  00001110010     1
 1  10100110110     1
 2  10010110001    36
 3  11001011111    36
 4  01100101110    36
 5  00010010100    23
 6  00001000111    21
 7  11100110100     1
 8  10100000001     3
 9  00100101100    18
10  11001101010     1
```

Blocks 2, 3 and 4 are copies of the Brandt-Grundbacher tournament. The other blocks are regular, or nearly regular for size 18. `t177_data.json` has the full 177 by 177 matrix.

![The blocks](t177.png)

Each box is a block of vertices, with its size. Arcs not drawn go from left to right. Black blocks are in the Banks set. Each gray block has 9 vertices in the bipartisan set and its other 27 in the Banks set.

- Copeland set: {1}, with 102 wins. Nobody else has more than 101.
- Slater set: {0}. The best ranking contradicts 3416 results between blocks, and any ranking with another block on top contradicts at least 3419.
- Bipartisan set: 27 vertices, 9 in each of blocks 2, 3 and 4.
- Banks set: 109 vertices. Blocks 5, 7, 8 and 10, and the other 27 vertices of each of blocks 2, 3 and 4.

Lean proves the Copeland, Slater and bipartisan sets in full. For Banks it proves what the theorem needs: the set is not empty, and it contains none of those 29 vertices. The full Banks set was computed in Python.

## Proof

Copeland is a direct count. For the bipartisan set, Lean checks an integer weight vector and proves that any optimal strategy has the same support. For Banks, a chain topped by 0 or 1 projects to the 11-vertex tournament, where some vertex always beats the whole chain. A chain topped by a bipartisan vertex reduces to the 36-vertex tournament, which the kernel searches. For Slater, moving each block together never adds contradictions. That leaves a weighted ranking of 11 blocks, which a dynamic programming table settles.

The definitions and the theorem are in `Challenge.lean`.

## Build

Needs Lean 4.36.0. Mathlib is not used.

```bash
lake build
```

The proof uses only Lean's three standard axioms.

The search and the Lean proof were done with AI (Gemini 4 Neon), and audited with a second model (Claude Opus 5.5).

## References

- G. Laffond, J.-F. Laslier. Slater's winners of a tournament may not be in the Banks set. Social Choice and Welfare 8 (1991), 355–363.
- G. Laffond, J.-F. Laslier, M. Le Breton. The bipartisan set of a tournament game. Games and Economic Behavior 5 (1993), 182–201.
- G. Laffond, J. Lainé, J.-F. Laslier. Composition-consistent tournament solutions and social choice functions. Social Choice and Welfare 13 (1996), 75–93.
- O. Hudry. A smallest tournament for which the Banks set and the Copeland set are disjoint. Social Choice and Welfare 16 (1999), 137–143.
- F. Brandt, F. Grundbacher. The Banks set and the bipartisan set may be disjoint. Social Choice and Welfare 66 (2026), 349–355.

## Citation

```bibtex
@misc{0xAttrition2026fourway,
  author    = {0xAttrition},
  title     = {A 177-Vertex Tournament with Pairwise Disjoint Banks, Slater, Copeland, and Bipartisan Sets},
  month     = dec,
  year      = 2026,
  publisher = {Zenodo},
  version   = {1.0},
  doi       = {10.5281/zenodo.24912573},
  url       = {https://doi.org/10.5281/zenodo.24912573}
}
```
