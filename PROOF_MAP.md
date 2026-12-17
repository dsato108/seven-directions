# Proof correspondence for manuscript v1.2

The paper and Lean both give the minimum **per set**, over the whole integer plane. The ten-point example uses one choice of seven normals. The uniqueness theorem quantifies over **all** pairwise nonparallel choices.

## Where the proofs differ

| Paper | Mathematical argument | Lean implementation | Shared conclusion |
|---|---|---|---|
| §1, Theorem 1 | Cancel the intersection before treating a disjoint pair. | [Uniqueness](SevenDirections_Uniqueness.lean) uses the two set differences. [SharpThreshold](SevenDirections_SharpThreshold.lean) states the minimum for distinct sets. | A smallest pair cannot overlap. Removing the intersection preserves the counts and reduces both sizes equally. |
| §2, Lemma 2 | The catalecticant has four independent columns for rational projective roots. | [UniversalRank](SevenDirections_UniversalRank.lean) uses integer homogeneous coordinates and injectivity (`FullRank`). Rational representatives can be rescaled independently. | The only cubic coefficient vector in the kernel is zero. |
| §2, Proposition 3 | The top part of the common cubic annihilates the degree-seven moment form. Linearity gives the result for every polynomial. | [Proposition3](SevenDirections_Proposition3.lean) clears denominators, rescales the line labels, uses signed weights and applies `sum_value_equal` to the monomial identities. | Equal sums for all bivariate rational polynomials of total degree at most seven, without any size bound. |
| §3, Lemma 4 | Count dimensions of the image and kernel of the polynomial multiplication map. Interpolate on at most 18 points. | [GeometricSeparator](SevenDirections_GeometricSeparator.lean) uses restricted polynomial spaces, `at_most_nine_common_zeros` and primality in the polynomial ring. | A second cubic vanishing on more than nine of these points must be a multiple of the first. |
| §4, Lemma 5 | At least 12 points off the line and seven off the quadratic contradict the 18-point bound. | [GeometricSeparator](SevenDirections_GeometricSeparator.lean) proves `seven_points_off_quadratic` and `not_line_and_quadratic` using polynomial separators. | A linear component cannot contribute a point outside the quadratic. |
| §4, Lemma 6 | Conjugate a finite rotation group into SO(2), then bound the order of a generator by its rational trace. | [ConicReflection](SevenDirections_ConicReflection.lean) counts possible matrices by integral trace and the sign of an off-diagonal entry, excluding incompatible traces. See `stabilizing_card_le_six`. | Seven distinct determinant-one symmetries cannot exist. |
| §5, ten-point example | Figure 1 gives two sets and §5 lists the normals. | [SparseViewSeven](SparseViewSeven.lean) stores A as `red`, B as `blue` and line directions (a,b). [SharpThreshold](SevenDirections_SharpThreshold.lean) uses normals (−b,a). | The coordinates and labels agree. The grid restriction applies only to the witness and a separate grid theorem. |
| Appendix A, rank transport | The chain rule transports cubic differential operators and quartic outputs. | [RankTransport](SevenDirections_RankTransport.lean) and [UniversalRank](SevenDirections_UniversalRank.lean) transport injectivity through the required transformations. | The changes of coordinates preserve full rank. |
| Appendix A, termination | Sum the 11-adic valuations of all pairwise determinants. | [Mod11Normalization](SevenDirections_Mod11Normalization.lean) handles infinity by a swap and descends on a bound for absolute determinants within crowded finite classes. See `balance_from_bound`. | Each residue class ultimately has multiplicity at most three. |
| Appendix A, finite check | Python enumerates multisets and tests four-row minors. | [Mod11Rank](SevenDirections_Mod11Rank.lean) checks 1,320 cases by kernel reduction. [Mod11CoefficientLift](SevenDirections_Mod11CoefficientLift.lean) handles reduction of coefficients. | A nonzero minor modulo 11 certifies rational full rank. |

## Proposition 3 in detail

The declaration is `SevenDirections.proposition_three`. Write the normal as (u,v) and take k equal to the product of the two positive denominators. The integer normal (ku,kv) at label t counts the original normal at label t/k. Each pairwise determinant acquires the factor kᵢkⱼ, which is nonzero.

* `cubic_coordinates` extracts the degree-three coefficients in order x³, x²y, xy², y³. Total degree exactly three guarantees a nonzero vector. The remaining terms have degree at most two.
* `moments_through_seven_of_lines_and_cubic` uses the weight 1_A − 1_B, zero on overlaps.
* `sum_value_equal` expands the test polynomial and sums term by term. The definition `value` evaluates variable 0 at the first coordinate and variable 1 at the second.

The new declaration derives the paper statement from the existing argument. It adds no premise on the number of points, disjointness, irreducibility or smoothness. The original proof of Theorem 1 still uses its earlier weighted intermediate result.

The [archived proof sources](https://doi.org/10.5281/zenodo.25329402) predate this standalone declaration. See the [original Git revision](https://github.com/dsato108/seven-directions/tree/16e8222dada67c357ba178585991b59c87e3e4db) for the matching seven-declaration audit.
