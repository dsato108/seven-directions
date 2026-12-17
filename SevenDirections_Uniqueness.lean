import SevenDirections_ConicReflection

namespace SevenDirections.Uniqueness

open scoped BigOperators
open MvPolynomial
open SevenDirections.MomentRank (Point lineMass)
open SevenDirections.CommonCubic (massDifference mass_sum_difference)
open SevenDirections.GeometricSeparator (Form dot)
open SevenDirections.CubicIntersection (prime_or_linear_times_quadratic
  exists_common_cubic_form no_disjoint_prime_cubic_collision)

private theorem no_small_disjoint_collision (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0) :
    False := by
  have hm := SevenDirections.CommonCubic.moments_through_seven_of_small_images x y hd A B hA hline
  obtain ⟨P,hP,hzero⟩ := exists_common_cubic_form A B hA (fun a b hab => hm a b (by omega))
  rcases prime_or_linear_times_quadratic P hP with hprime | ⟨L,Q,hfac,hL,hQ⟩
  · exact no_disjoint_prime_cubic_collision x y hd A B hA hB hAn hdis hline P hprime hP hzero
  obtain ⟨u,v,t,hn,hv⟩ := SevenDirections.CubicIntersection.line_of_totalDegree_one L hL
  have hcover (p : Point) (hp : p ∈ A ∪ B) :
      SevenDirections.GeometricSeparator.value Q p = 0 ∨ dot u v p = t := by
    have h := hzero p hp
    rw [hfac] at h
    change MvPolynomial.eval _ (L*Q) = 0 at h
    rw [map_mul] at h
    rcases mul_eq_zero.mp h with hl | hq
    · exact .inr ((hv p).mp hl)
    · exact .inl hq
  have hq := SevenDirections.GeometricSeparator.not_line_and_quadratic x y hd A B hA hB hdis
    hline u v t hn Q hQ.le hcover
  obtain ⟨a,b,c,d,e,f,hn',hv'⟩ :=
    SevenDirections.CubicIntersection.quadratic_value_coordinates Q hQ
  let R : SevenDirections.ConicReflection.Quad := ⟨a,b,c,d,e,f⟩
  exact SevenDirections.ConicReflection.no_disjoint_conic_collision x y hd A B hA hB hAn hdis
    hline R hn' (fun p hp => (hv' p).symm.trans (hq p hp))

private theorem lineMass_eq_difference (A B : Finset Point) (u v t : ℚ) :
    lineMass (A ∪ B) (massDifference A B) u v t =
      (∑ p ∈ A, if dot u v p = t then (1 : ℚ) else 0) -
      (∑ p ∈ B, if dot u v p = t then (1 : ℚ) else 0) := by
  rw [← mass_sum_difference]
  simp only [lineMass, dot, Finset.sum_filter, mul_ite, mul_one, mul_zero]

private theorem sdiff_pair (A B : Finset Point) (f : Point → ℚ) :
    (∑ p ∈ A \ B, f p) - (∑ p ∈ B \ A, f p) =
      (∑ p ∈ A, f p) - (∑ p ∈ B, f p) := by
  classical
  have ha : (A \ B) ∪ (A ∩ B) = A := by ext p; simp; tauto
  have hb : (B \ A) ∪ (A ∩ B) = B := by ext p; simp; tauto
  have hdA : Disjoint (A \ B) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).2
  have hdB : Disjoint (B \ A) (A ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hq).1
  have hsumA : (∑ p ∈ A \ B, f p) + (∑ p ∈ A ∩ B, f p) = ∑ p ∈ A, f p := by
    rw [← Finset.sum_union hdA,ha]
  have hsumB : (∑ p ∈ B \ A, f p) + (∑ p ∈ A ∩ B, f p) = ∑ p ∈ B, f p := by
    rw [← Finset.sum_union hdB,hb]
  rw [← hsumA,← hsumB]
  ring

/-- Any seven pairwise nonparallel integer normals distinguish binary point
    sets in the rational plane, provided both sets contain at most nine points. -/
theorem at_most_nine_unique (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0) :
    A = B := by
  classical
  let U := A \ B
  let V := B \ A
  have hU : U.card ≤ 9 := (Finset.card_le_card Finset.sdiff_subset).trans hA
  have hV : V.card ≤ 9 := (Finset.card_le_card Finset.sdiff_subset).trans hB
  have hdis : Disjoint U V := Finset.disjoint_left.mpr fun _ hp hq =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
  have huv i t : lineMass (U ∪ V) (massDifference U V) (x i : ℚ) (y i : ℚ) t = 0 := by
    rw [lineMass_eq_difference, sdiff_pair A B, ← lineMass_eq_difference]
    exact hline i t
  have hvu i t : lineMass (V ∪ U) (massDifference V U) (x i : ℚ) (y i : ℚ) t = 0 := by
    have h := huv i t
    rw [lineMass_eq_difference,sub_eq_zero] at h ⊢
    exact h.symm
  apply Finset.Subset.antisymm
  · intro p hp
    by_contra hn
    exact no_small_disjoint_collision x y hd U V hU hV ⟨p,Finset.mem_sdiff.mpr ⟨hp,hn⟩⟩ hdis huv
  · intro p hp
    by_contra hn
    exact no_small_disjoint_collision x y hd V U hV hU ⟨p,Finset.mem_sdiff.mpr ⟨hp,hn⟩⟩ hdis.symm hvu

/-- Formulation directly in terms of the number of occupied pixels on each
    projection line. -/
theorem at_most_nine_unique_of_counts (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hcounts : ∀ (i : Fin 7) (t : ℚ),
      (A.filter (fun p => dot (x i : ℚ) (y i : ℚ) p = t)).card =
      (B.filter (fun p => dot (x i : ℚ) (y i : ℚ) p = t)).card) : A = B := by
  apply at_most_nine_unique x y hd A B hA hB
  intro i t
  rw [lineMass_eq_difference,← Finset.sum_filter,← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hcounts i t,sub_self]

#print axioms at_most_nine_unique_of_counts

end SevenDirections.Uniqueness
