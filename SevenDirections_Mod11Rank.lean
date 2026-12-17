import Std

/-!
The finite-field rank lemma for seven-direction lattice tomography.

A direction is represented by its root in the projective line over F_11.
The number 11 denotes infinity. The normalized root multiset contains
0, 1 and infinity, with the four remaining roots listed in increasing order
with repetitions allowed. No root has multiplicity greater than three.

Run with Lean 4.19.0: lean SevenDirections_Mod11Rank.lean
-/

namespace SevenDirections.Mod11

/-- Coefficients are indexed by the exponent of v. A finite root r gives
    u - r*v, and infinity gives v. Each coefficient is reduced modulo 11. -/
def multiplyFactor (coefficients : List Nat) (r : Nat) : List Nat :=
  if r == 11 then
    0 :: coefficients
  else
    (coefficients ++ [0]).zipWith
      (fun a b => (a + (11 - r % 11) * b) % 11)
      (0 :: coefficients)

def rootPolynomial (roots : List Nat) : List Nat :=
  roots.foldl multiplyFactor [1]

/-- Inverses of the binomial coefficients (7 choose j) in F_11. -/
def dividedCoefficients (roots : List Nat) : List Nat :=
  (rootPolynomial roots).zipWith (fun c inv => (c * inv) % 11)
    [1, 8, 10, 6, 6, 10, 8, 1]

private def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- Determinant of a four-row minor. Row i of the coefficient matrix is
    (h_i, h_(i+1), h_(i+2), h_(i+3)). -/
def minor (h : List Nat) (i j k l : Nat) : Int :=
  let e (row col : Nat) : Int := Int.ofNat (h[row + col]?.getD 0)
  e i 0 * det3 (e j 1) (e j 2) (e j 3) (e k 1) (e k 2) (e k 3) (e l 1) (e l 2) (e l 3) -
  e i 1 * det3 (e j 0) (e j 2) (e j 3) (e k 0) (e k 2) (e k 3) (e l 0) (e l 2) (e l 3) +
  e i 2 * det3 (e j 0) (e j 1) (e j 3) (e k 0) (e k 1) (e k 3) (e l 0) (e l 1) (e l 3) -
  e i 3 * det3 (e j 0) (e j 1) (e j 2) (e k 0) (e k 1) (e k 2) (e l 0) (e l 1) (e l 2)

def hasNonzeroMinor (roots : List Nat) : Bool :=
  let h := dividedCoefficients roots
  minor h 0 1 2 3 % 11 != 0 ||
  minor h 0 1 2 4 % 11 != 0 ||
  minor h 0 1 3 4 % 11 != 0 ||
  minor h 0 2 3 4 % 11 != 0 ||
  minor h 1 2 3 4 % 11 != 0

def normalizedRoots (a b c d : Nat) : List Nat :=
  [0, 1, 11, a, b, c, d]

def multiplicitiesAtMostThree (roots : List Nat) : Bool :=
  roots.all fun r => decide (roots.count r ≤ 3)

private def suffix (a : Nat) : List Nat :=
  (List.range 12).filter fun x => decide (a ≤ x)

def normalizedCases : List (List Nat) :=
  ((List.range 12).flatMap fun a =>
    (suffix a).flatMap fun b =>
      (suffix b).flatMap fun c =>
        (suffix c).map fun d => normalizedRoots a b c d).filter
    multiplicitiesAtMostThree

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem normalizedCases_count : normalizedCases.length = 1320 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem normalizedCases_check :
    normalizedCases.all hasNonzeroMinor = true := by
  decide +kernel

/-- The modular arithmetic check applies to any normalized multiset
    specified by the bounds and multiplicity hypothesis. -/
theorem normalized_rank_minor {a b c d : Nat}
    (ha : a < 12) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 12)
    (hm : multiplicitiesAtMostThree (normalizedRoots a b c d) = true) :
    hasNonzeroMinor (normalizedRoots a b c d) = true := by
  have hb : b < 12 := Nat.lt_of_le_of_lt (Nat.le_trans hbc hcd) hd
  have hc : c < 12 := Nat.lt_of_le_of_lt hcd hd
  have hs {x y : Nat} (hxy : x ≤ y) (hy : y < 12) : y ∈ suffix x := by
    simp [suffix, hxy, hy]
  have hmem : normalizedRoots a b c d ∈ normalizedCases := by
    apply List.mem_filter.mpr
    refine ⟨?_, hm⟩
    apply List.mem_flatMap.mpr
    refine ⟨a, List.mem_range.mpr ha, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨b, hs hab hb, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨c, hs hbc hc, ?_⟩
    exact List.mem_map.mpr ⟨d, hs hcd hd, rfl⟩
  exact List.all_eq_true.mp normalizedCases_check _ hmem

#print axioms normalized_rank_minor
#print axioms normalizedCases_count

end SevenDirections.Mod11
