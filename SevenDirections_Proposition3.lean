import SevenDirections_GeometricSeparator

/-! Proposition 3 of the manuscript. No cardinality or disjointness hypothesis. -/
namespace SevenDirections

open MomentRank (Point lineMass moments_through_seven_of_lines_and_cubic)
open CommonCubic (massDifference mass_sum_difference allTerms mem_allTerms)
open GeometricSeparator (value sum_value_equal)

private theorem clear_pair (u v : ℚ) :
    ∃ x y : ℤ, ∃ k : ℚ, k ≠ 0 ∧ (x : ℚ) = k*u ∧ (y : ℚ) = k*v := by
  have hu : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have hv : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have eu := (div_eq_iff hu).mp (Rat.num_div_den u)
  have ev := (div_eq_iff hv).mp (Rat.num_div_den v)
  refine ⟨u.num * (v.den : ℤ), v.num * (u.den : ℤ),
    (u.den : ℚ) * v.den, mul_ne_zero hu hv, ?_, ?_⟩
  · push_cast
    rw [eu]
    ring
  · push_cast
    rw [ev]
    ring

private theorem scaled_mass (A B : Finset Point) (u v k : ℚ) (hk : k ≠ 0)
    (h : ∀ t : ℚ, (A.filter (fun p => u*p.1 + v*p.2 = t)).card =
      (B.filter (fun p => u*p.1 + v*p.2 = t)).card) (t : ℚ) :
    lineMass (A ∪ B) (massDifference A B) (k*u) (k*v) t = 0 := by
  have eq (p : Point) : (k*u*p.1 + k*v*p.2 = t) ↔ (u*p.1 + v*p.2 = t/k) := by
    rw [eq_div_iff hk]
    ring_nf
  have aux : lineMass (A ∪ B) (massDifference A B) (k*u) (k*v) t =
      (∑ p ∈ A, if u*p.1 + v*p.2 = t/k then (1 : ℚ) else 0) -
      (∑ p ∈ B, if u*p.1 + v*p.2 = t/k then (1 : ℚ) else 0) := by
    rw [← mass_sum_difference]
    simp only [lineMass, Finset.sum_filter, eq, mul_ite, mul_one, mul_zero]
  rw [aux, ← Finset.sum_filter, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h (t/k), sub_self]

/-- Proposition 3 (Extension of moment identities), for arbitrary finite
rational point sets on a common cubic and seven rational normals. -/
theorem proposition_three (A B : Finset (ℚ × ℚ)) (u v : Fin 7 → ℚ)
    (hd : ∀ i j, i ≠ j → u i * v j - u j * v i ≠ 0)
    (hcounts : ∀ (i : Fin 7) (t : ℚ),
      (A.filter (fun p => u i*p.1 + v i*p.2 = t)).card =
      (B.filter (fun p => u i*p.1 + v i*p.2 = t)).card)
    (P : MvPolynomial (Fin 2) ℚ) (hp : P.totalDegree = 3)
    (hon : ∀ p ∈ A ∪ B, value P p = 0) :
    ∀ f : MvPolynomial (Fin 2) ℚ, f.totalDegree ≤ 7 →
      (∑ p ∈ A, value f p) = ∑ p ∈ B, value f p := by
  choose x y k hk hx hy using fun i => clear_pair (u i) (v i)
  have det : ∀ i j, i ≠ j → x i*y j - x j*y i ≠ 0 := by
    intro i j hij hz
    have he : (x i : ℚ)*y j - (x j : ℚ)*y i = 0 := by exact_mod_cast hz
    apply (mul_ne_zero (mul_ne_zero (hk i) (hk j)) (hd i j hij))
    rw [hx, hx, hy, hy] at he
    linear_combination he
  have lines : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0 := by
    intro i t
    rw [hx i, hy i]
    exact scaled_mass A B (u i) (v i) (k i) (hk i) (hcounts i) t
  obtain ⟨a, ha, splitP⟩ := CubicIntersection.cubic_coordinates P hp
  intro f hf
  apply sum_value_equal A B f hf
  refine moments_through_seven_of_lines_and_cubic x y det (A ∪ B)
    (massDifference A B) lines a ha (allTerms 2) (fun j => CubicIntersection.coef P j.1 j.2)
    (fun j hj => (mem_allTerms 2 j).mp hj) ?_
  intro p h
  rw [← splitP p]
  exact hon p h

end SevenDirections
