# The smallest switching components for seven lattice directions

**Daichi Sato · Lean 4.19.0 · Mathlib v4.19.0**

The minimum size per set is **n(2, 7) = 10**. Any seven pairwise nonparallel lattice directions uniquely determine every lattice set of at most nine points. For a particular choice of seven directions, two distinct ten-point sets have the same X-rays.

Start with [the planar threshold theorem and witness](SevenDirections_SharpThreshold.lean), [the uniqueness proof](SevenDirections_Uniqueness.lean), or [the recorded verification log](verification.log).

This repository accompanies *The smallest switching components for seven lattice directions*. It contains twelve proof source files, the axiom audit, the build script, and the verification log.

## Proposition 3 and proof correspondence

[Proposition 3](SevenDirections_Proposition3.lean) takes seven rational normals, equal line counts at all rational labels and a common polynomial of total degree three. It proves equality of polynomial sums through total degree seven. Neither set has a size limit.

See the [method-by-method comparison](PROOF_MAP.md) or [日本語の証明対応表](PROOF_MAP_JA.md). The [Zenodo archive](https://doi.org/10.5281/zenodo.25329402) preserves the earlier version with the weighted theorem and seven audited declarations.

## Correspondence with the manuscript

| Claim | Lean declaration | File |
|---|---|---|
| Uniqueness on rational point sets for arbitrary seven integer normals | `SevenDirections.Uniqueness.at_most_nine_unique_of_counts` | `SevenDirections_Uniqueness.lean` |
| Uniqueness on integer point sets in Theorem 1 | `SevenDirections.SharpThreshold.integer_unique` | `SevenDirections_SharpThreshold.lean` |
| The ten-point witness on the displayed grid | `SevenDirections.SharpThreshold.ten_point_collision` | `SevenDirections_SharpThreshold.lean` |
| Minimum for that grid and those seven directions | `SevenDirections.SharpThreshold.minimum_competing_size` | `SevenDirections_SharpThreshold.lean` |
| Minimum over all seven lattice directions and all finite integer point sets | `SevenDirections.SharpThreshold.minimum_competing_size_in_plane` | `SevenDirections_SharpThreshold.lean` |
| Rank-four statement in Lemma 2 | `SevenDirections.UniversalRank.rank_four_of_seven_rational_directions` | `SevenDirections_UniversalRank.lean` |
| Proposition 3 for rational normals and polynomial sums | `SevenDirections.proposition_three` | `SevenDirections_Proposition3.lean` |
| Count and exact check of the finite-field cases | `SevenDirections.Mod11.normalizedCases_count`, `SevenDirections.Mod11.normalizedCases_check` | `SevenDirections_Mod11Rank.lean` |

The generic determinant hypothesis on the seven integer normals excludes zero normals as well as parallel pairs. Projection counts agree at every integer line label in the integer theorem. The grid-only uniqueness theorem in `SparseViewSeven.lean` belongs to the explicit example module.

The weighted monomial identity used in Proposition 3 is proved for integer normals in [SevenDirections_UniversalRank.lean](SevenDirections_UniversalRank.lean) as `SevenDirections.MomentRank.moments_through_seven_of_lines_and_cubic`. It requires a common cubic and imposes no size bound.

## Reproduce the checks

Use Lean 4.19.0 and a Mathlib v4.19.0 checkout at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Prepare its dependencies first. From the Mathlib checkout run `lake exe cache get`, then return to the repository root and run:

```sh
set -o pipefail
bash verify.sh /path/to/mathlib4-v4.19.0 2>&1 | tee reproduction.log
```

The script records the SHA-256 hashes of every Lean source and of the build script, prints the Lean version and Mathlib commit, builds each module in dependency order, verifies that the source hashes are unchanged, and runs `Audit.lean`. It fails on Lean compilation errors, missing axiom reports, or axiom dependencies other than `propext`, `Classical.choice`, and `Quot.sound` in the eight audited results. The finite-field check uses `decide +kernel`.

`verification.log` contains the output of the supplied script from [GitHub Actions run 2](https://github.com/dsato108/seven-directions/actions/runs/50073015275) with the runner timestamps removed. The SHA-256 manifest appears at the start of the log. In the final `Audit` section, the unrestricted planar theorem reports the three standard axioms listed above.
