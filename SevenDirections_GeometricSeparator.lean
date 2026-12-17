import Mathlib
import SevenDirections_CommonCubic

/-! Degree-seven separators built from one quadratic and at most five lines. -/
namespace SevenDirections.GeometricSeparator

noncomputable section

open scoped BigOperators
open MvPolynomial
open SevenDirections.MomentRank (Point lineMass evaluateMonomials)
open SevenDirections.CommonCubic (Exponent degree massDifference no_separator_for_small_images)

abbrev Form := MvPolynomial (Fin 2) ℚ

private def coord (p : Point) : Fin 2 → ℚ := ![p.1,p.2]

def value (P : Form) (p : Point) : ℚ := MvPolynomial.eval (coord p) P

private def toExponent : ((Fin 2) →₀ Nat) ↪ Exponent :=
  ⟨fun d => (d 0,d 1), by
    intro a b h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h⟩

private theorem sum_exponent (d : Fin 2 →₀ Nat) :
    (∑ i ∈ d.support, d i) = degree (toExponent d) := by
  classical
  have he : (∑ i ∈ d.support, d i) = ∑ i : Fin 2, d i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact Finsupp.not_mem_support_iff.mp hi
  rw [he]
  simp [Fin.sum_univ_two,degree,toExponent]

private theorem prod_exponent (p : Point) (d : Fin 2 →₀ Nat) :
    (d.prod fun i n => coord p i ^ n) = p.1 ^ d 0 * p.2 ^ d 1 := by
  classical
  unfold Finsupp.prod
  have he : (∏ i ∈ d.support, coord p i ^ d i) = ∏ i : Fin 2, coord p i ^ d i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [Finsupp.not_mem_support_iff.mp hi,pow_zero]
  rw [he]
  simp [Fin.prod_univ_two,coord]

private def termsOf (P : Form) : Finset Exponent := P.support.map toExponent

private def toFinsupp (e : Exponent) : Fin 2 →₀ Nat :=
  Finsupp.single 0 e.1 + Finsupp.single 1 e.2

private theorem toFinsupp_toExponent (d : Fin 2 →₀ Nat) :
    toFinsupp (toExponent d) = d := by
  ext i
  fin_cases i <;> simp [toFinsupp,toExponent,Finsupp.single_apply]

private theorem value_as_monomials (P : Form) (p : Point) :
    value P p = evaluateMonomials (termsOf P) (fun e => P.coeff (toFinsupp e)) p := by
  unfold value evaluateMonomials termsOf
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, Finset.sum_map, eval_monomial, toFinsupp_toExponent, prod_exponent, toExponent,
    Function.Embedding.coeFn_mk]
  apply Finset.sum_congr rfl
  intro d _
  rw [show toFinsupp (d 0,d 1) = d from toFinsupp_toExponent d]
  ring

/-- The moment obstruction applies to an ordinary multivariate polynomial. -/
theorem no_mv_separator (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (p : Point) (hpA : p ∈ A) (hpB : p ∉ B)
    (P : Form) (hdegree : P.totalDegree ≤ 7) (hp : value P p = 1)
    (hrest : ∀ q ∈ A ∪ B, q ≠ p → value P q = 0) : False := by
  apply no_separator_for_small_images x y hd A B hA hline p hpA hpB
    (termsOf P) (fun e => P.coeff (toFinsupp e))
  · intro e he
    obtain ⟨d,hd',rfl⟩ := Finset.mem_map.mp he
    rw [← sum_exponent]
    exact (MvPolynomial.le_totalDegree hd').trans hdegree
  · rwa [← value_as_monomials]
  · intro q hq hne
    rw [← value_as_monomials]
    exact hrest q hq hne

private def lineFactor (a b : Point) : Form :=
  C (b.2-a.2) * (X 0 - C a.1) - C (b.1-a.1) * (X 1 - C a.2)

private theorem line_degree (a b : Point) : (lineFactor a b).totalDegree ≤ 1 := by
  have h (v z : ℚ) (i : Fin 2) :
      (C v * (X i - C z) : Form).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (h _ _ _) (h _ _ _))

private theorem line_value (a b p : Point) :
    value (lineFactor a b) p =
      (b.2-a.2)*(p.1-a.1)-(b.1-a.1)*(p.2-a.2) := by
  simp [value,lineFactor,coord]

/-- Two points can be covered by one line avoiding the target when their
    affine determinant with the target is nonzero. -/
theorem pair_line (a b p : Point)
    (h : (b.2-a.2)*(p.1-a.1)-(b.1-a.1)*(p.2-a.2) ≠ 0) :
    ∃ L : Form, L.totalDegree ≤ 1 ∧ value L p ≠ 0 ∧ value L a = 0 ∧ value L b = 0 := by
  refine ⟨lineFactor a b,line_degree a b, by rwa [line_value],?_,?_⟩
  · rw [line_value]
    ring
  · rw [line_value]
    ring

theorem singleton_line (a p : Point) (hne : a ≠ p) :
    ∃ L : Form, L.totalDegree ≤ 1 ∧ value L p ≠ 0 ∧ value L a = 0 := by
  by_cases hx : a.1 = p.1
  · have hy : p.2 ≠ a.2 := fun hy => hne (Prod.ext hx hy.symm)
    refine ⟨X 1-C a.2, (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp),?_,?_⟩
    · simpa [value,coord] using sub_ne_zero.mpr hy
    · simp [value,coord]
  · refine ⟨X 0-C a.1, (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp),?_,?_⟩
    · simpa [value,coord] using sub_ne_zero.mpr (Ne.symm hx)
    · simp [value,coord]

private theorem list_degree (Ls : List Form) (h : ∀ L ∈ Ls, L.totalDegree ≤ 1) :
    Ls.prod.totalDegree ≤ Ls.length := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.prod_cons,List.length_cons]
    have hL := h L (by simp)
    have hrest := ih (fun L hL => h L (List.mem_cons_of_mem _ hL))
    have hm := MvPolynomial.totalDegree_mul L Ls.prod
    omega

/-- A quadratic plus five affine line factors gives a separator if they
    cover every point other than the target. -/
theorem separator_of_quadratic_and_lines (S : Finset Point) (p : Point)
    (Q : Form) (hQ : Q.totalDegree ≤ 2) (hQp : value Q p ≠ 0)
    (Ls : List Form) (hlen : Ls.length ≤ 5)
    (hdegree : ∀ L ∈ Ls, L.totalDegree ≤ 1)
    (hLp : ∀ L ∈ Ls, value L p ≠ 0)
    (hcover : ∀ q ∈ S, q ≠ p → value Q q = 0 ∨ ∃ L ∈ Ls, value L q = 0) :
    ∃ P : Form, P.totalDegree ≤ 7 ∧
      value P p = 1 ∧ ∀ q ∈ S, q ≠ p → value P q = 0 := by
  let P := Q * Ls.prod
  have hne : value P p ≠ 0 := by
    unfold P value
    rw [map_mul, map_list_prod]
    apply mul_ne_zero hQp
    apply List.prod_ne_zero
    intro hz
    obtain ⟨L,hL,he⟩ := List.mem_map.mp hz
    exact hLp L hL he
  have hv (q : Point) (hq : q ∈ S) (hn : q ≠ p) : value P q = 0 := by
    rcases hcover q hq hn with h | ⟨L,hL,hq⟩
    · have h' : value P q = value Q q * value Ls.prod q := map_mul _ _ _
      rw [h',h,zero_mul]
    · unfold P value
      rw [map_mul,map_list_prod]
      have hz : (Ls.map (MvPolynomial.eval (coord q))).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨L,hL,hq⟩)
      rw [hz,mul_zero]
  let R : Form := C (value P p)⁻¹ * P
  have hdeg : R.totalDegree ≤ 2 + Ls.length := by
    have hP := MvPolynomial.totalDegree_mul Q Ls.prod
    have hL := list_degree Ls hdegree
    have hR := MvPolynomial.totalDegree_mul (C (value P p)⁻¹ : Form) P
    rw [MvPolynomial.totalDegree_C,zero_add] at hR
    change P.totalDegree ≤ _ at hP
    exact hR.trans (hP.trans (add_le_add hQ hL))
  refine ⟨R,by omega,?_,?_⟩
  · have he : value R p = (value P p)⁻¹ * value P p := by simp [R,value]
    rw [he]
    exact inv_mul_cancel₀ hne
  · intro q hq hn
    have hh := hv q hq hn
    simpa [R,value] using congrArg (fun t => (value P p)⁻¹*t) hh

/-- The degree-seven case of the construction used for the small-image proof. -/
theorem quadratic_and_five_lines_obstruction (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (p : Point) (hpA : p ∈ A) (hpB : p ∉ B)
    (Q : Form) (hQ : Q.totalDegree ≤ 2) (hQp : value Q p ≠ 0)
    (Ls : List Form) (hlen : Ls.length ≤ 5)
    (hdegree : ∀ L ∈ Ls, L.totalDegree ≤ 1)
    (hLp : ∀ L ∈ Ls, value L p ≠ 0)
    (hcover : ∀ q ∈ A ∪ B, q ≠ p → value Q q = 0 ∨ ∃ L ∈ Ls, value L q = 0) : False := by
  obtain ⟨P,hdeg,hp,hrest⟩ := separator_of_quadratic_and_lines (A ∪ B) p Q hQ hQp
    Ls hlen hdegree hLp hcover
  exact no_mv_separator x y hd A B hA hline p hpA hpB P hdeg hp hrest


private theorem at_most_six_off_quad (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (p : Point) (hpA : p ∈ A) (hpB : p ∉ B)
    (Q : Form) (hQ : Q.totalDegree ≤ 2) (hQp : value Q p ≠ 0)
    (hcount : ((A ∪ B).filter (fun q => value Q q ≠ 0)).card ≤ 6) : False := by
  classical
  let T := (A ∪ B).filter (fun q => value Q q ≠ 0)
  let others := T.erase p
  have hm : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union_left B hpA,hQp⟩
  have hlen : others.card ≤ 5 := by
    have he := Finset.card_erase_add_one hm
    change others.card + 1 = T.card at he
    change T.card ≤ 6 at hcount
    omega
  have hL (q : ↥others) : ∃ L : Form, L.totalDegree ≤ 1 ∧ value L p ≠ 0 ∧ value L q.val = 0 :=
    singleton_line q.val p (Finset.ne_of_mem_erase q.property)
  let L (q : ↥others) := Classical.choose (hL q)
  have hchoose (q : ↥others) := Classical.choose_spec (hL q)
  let Ls := (others.attach.toList).map L
  have hlen' : Ls.length ≤ 5 := by simpa [Ls] using hlen
  apply quadratic_and_five_lines_obstruction x y hd A B hA hline p hpA hpB Q hQ hQp Ls hlen'
  · intro l hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    exact (hchoose q).1
  · intro l hl
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
    exact (hchoose q).2.1
  · intro q hq hne
    by_cases hval : value Q q = 0
    · exact .inl hval
    · have hqo : q ∈ others := Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hq,hval⟩⟩
      let q' : ↥others := ⟨q,hqo⟩
      exact .inr ⟨L q',List.mem_map.mpr ⟨q',by simp,rfl⟩,(hchoose q').2.2⟩

/-- A nonshared point outside a quadratic forces at least seven points outside it. -/
theorem seven_points_off_quadratic (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (p : Point) (hpA : p ∈ A) (hpB : p ∉ B)
    (Q : Form) (hQ : Q.totalDegree ≤ 2) (hQp : value Q p ≠ 0) :
    7 ≤ ((A ∪ B).filter (fun q => value Q q ≠ 0)).card := by
  by_contra! hc
  exact at_most_six_off_quad x y hd A B hA hline p hpA hpB Q hQ hQp (by omega)


def dot (u v : ℚ) (p : Point) : ℚ := u*p.1+v*p.2

private theorem equal_counts (A B : Finset Point) (u v t : ℚ)
    (h : lineMass (A ∪ B) (massDifference A B) u v t = 0) :
    (A.filter (fun p => dot u v p = t)).card = (B.filter (fun p => dot u v p = t)).card := by
  let f (p : Point) : ℚ := if dot u v p = t then 1 else 0
  have hh := SevenDirections.CommonCubic.mass_sum_difference A B f
  simp only [f,mul_ite,mul_one,mul_zero, ← Finset.sum_filter] at hh
  change lineMass (A ∪ B) (massDifference A B) u v t = _ at hh
  rw [h,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hh
  exact_mod_cast (sub_eq_zero.mp hh.symm)

private theorem dot_injective (a b c d : ℚ) (h : a*d-c*b ≠ 0)
    {p q : Point} (h1 : dot a b p = dot a b q) (h2 : dot c d p = dot c d q) : p = q := by
  unfold dot at h1 h2
  apply Prod.ext
  · have he : (a*d-c*b)*(p.1-q.1) = 0 := by linear_combination d*h1-b*h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h)
  · have he : (a*d-c*b)*(p.2-q.2) = 0 := by linear_combination a*h2-c*h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h)

private theorem rational_det (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) (i j : Fin 7) (hne : i ≠ j) :
    (x i : ℚ)*(y j : ℚ) - (x j : ℚ)*(y i : ℚ) ≠ 0 := by
  intro hz
  exact hd i j hne (by exact_mod_cast hz)

private theorem count_outside_line (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (p : Point) (hpA : p ∈ A) (hpB : p ∉ B)
    (hcounts : ∀ i t, (A.filter (fun q => dot (x i) (y i) q = t)).card =
      (B.filter (fun q => dot (x i) (y i) q = t)).card)
    (u v t : ℚ) (hn : u ≠ 0 ∨ v ≠ 0) (hp : dot u v p = t) :
    6 ≤ (B.filter (fun q => dot u v q ≠ t)).card := by
  classical
  let bad := (Finset.univ : Finset (Fin 7)).filter
    (fun i => (x i : ℚ)*v - u*(y i : ℚ) = 0)
  let good := (Finset.univ : Finset (Fin 7)) \ bad
  have hbad : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    have hr := rational_det x y hd i j hij
    rcases hn with hu | hv
    · have he : u*((x i : ℚ)*(y j : ℚ) - (x j : ℚ)*(y i : ℚ)) = 0 := by
        linear_combination (x j : ℚ)*h₁-(x i : ℚ)*h₂
      exact mul_ne_zero hu hr he
    · have he : v*((x i : ℚ)*(y j : ℚ) - (x j : ℚ)*(y i : ℚ)) = 0 := by
        linear_combination (y j : ℚ)*h₁-(y i : ℚ)*h₂
      exact mul_ne_zero hv hr he
  have hgood : 6 ≤ good.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    change good.card + bad.card = _ at h
    simp at h
    omega
  have ht (i : ↥good) : ∃ q ∈ B, dot (x i : ℚ) (y i : ℚ) q = dot (x i : ℚ) (y i : ℚ) p := by
    have hmem : p ∈ A.filter
        (fun q => dot (x i : ℚ) (y i : ℚ) q = dot (x i : ℚ) (y i : ℚ) p) :=
      Finset.mem_filter.mpr ⟨hpA,rfl⟩
    have hpos := Finset.card_pos.mpr ⟨p,hmem⟩
    rw [hcounts i (dot (x i : ℚ) (y i : ℚ) p)] at hpos
    obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
    exact ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩
  let f (i : ↥good) := Classical.choose (ht i)
  have hf (i : ↥good) := Classical.choose_spec (ht i)
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hn'
    have hj : dot (x j : ℚ) (y j : ℚ) (f i) = dot (x j : ℚ) (y j : ℚ) p := by
      rw [he]
      exact (hf j).2
    have hq := dot_injective (x i : ℚ) (y i : ℚ) (x j : ℚ) (y j : ℚ)
      (rational_det x y hd i j hn') (hf i).2 hj
    exact hpB (hq ▸ (hf i).1)
  let outside := B.filter (fun q => dot u v q ≠ t)
  have hout (i : ↥good) : f i ∈ outside := by
    refine Finset.mem_filter.mpr ⟨(hf i).1,?_⟩
    intro he
    have hz : (x i : ℚ)*v-u*(y i : ℚ) ≠ 0 := by
      intro hz
      exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
    have hq := dot_injective (x i : ℚ) (y i : ℚ) u v hz (hf i).2 (he.trans hp.symm)
    exact hpB (hq ▸ (hf i).1)
  have hcard := Fintype.card_le_of_injective (fun i : ↥good => (⟨f i,hout i⟩ : ↥outside))
    (fun i j h => hinj (congrArg Subtype.val h))
  simpa [outside] using hgood.trans (by simpa using hcard : good.card ≤ outside.card)

theorem sum_value_equal (A B : Finset Point) (P : Form) (hd : P.totalDegree ≤ 7)
    (hm : ∀ a b, a+b ≤ 7 →
      SevenDirections.MomentRank.signedMoment (A ∪ B) (massDifference A B) a b = 0) :
    (∑ p ∈ A, value P p) = ∑ p ∈ B, value P p := by
  have he := SevenDirections.CommonCubic.mass_sum_difference A B (value P)
  apply sub_eq_zero.mp
  rw [← he]
  simp_rw [value_as_monomials]
  simp only [evaluateMonomials, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hdeg : j.1+j.2 ≤ 7 := by
    obtain ⟨d,hd',rfl⟩ := Finset.mem_map.mp hj
    change degree (toExponent d) ≤ 7
    rw [← sum_exponent]
    exact (MvPolynomial.le_totalDegree hd').trans hd
  have hzero := hm j.1 j.2 hdeg
  calc
    _ = P.coeff (toFinsupp j) *
        SevenDirections.MomentRank.signedMoment (A ∪ B) (massDifference A B) j.1 j.2 := by
      rw [SevenDirections.MomentRank.signedMoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [hzero,mul_zero]

/-- A reducible cubic consisting of a line and a quadratic cannot support a
    small collision unless its entire support already lies on the quadratic. -/
theorem not_line_and_quadratic (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (u v t : ℚ) (hn : u ≠ 0 ∨ v ≠ 0)
    (Q : Form) (hQ : Q.totalDegree ≤ 2)
    (hcover : ∀ p ∈ A ∪ B, value Q p = 0 ∨ dot u v p = t) :
    ∀ p ∈ A ∪ B, value Q p = 0 := by
  classical
  have hm := SevenDirections.CommonCubic.moments_through_seven_of_small_images x y hd A B hA hline
  have hsq : (∑ p ∈ A, value Q p ^ 2) = ∑ p ∈ B, value Q p ^ 2 := by
    have hdeg : (Q*Q).totalDegree ≤ 7 := by
      have h := MvPolynomial.totalDegree_mul Q Q
      omega
    simpa only [value, map_mul, pow_two] using sum_value_equal A B (Q*Q) hdeg hm
  have existsA : (∃ p ∈ A ∪ B, value Q p ≠ 0) → ∃ p ∈ A, value Q p ≠ 0 := by
    rintro ⟨p,hp,hne⟩
    by_contra! ha
    have h₀ : (∑ p ∈ A, value Q p ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [ha p hp]
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (value Q q))).mp
      (hsq.symm.trans h₀)
    exact (Finset.mem_union.mp hp).elim (fun h => hne (ha p h)) (fun h => hne (pow_eq_zero (hb p h)))
  have existsB : (∃ p ∈ A ∪ B, value Q p ≠ 0) → ∃ p ∈ B, value Q p ≠ 0 := by
    rintro ⟨p,hp,hne⟩
    by_contra! hb
    have h₀ : (∑ p ∈ B, value Q p ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      simp [hb p hp]
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (value Q q))).mp
      (hsq.trans h₀)
    exact (Finset.mem_union.mp hp).elim (fun h => hne (pow_eq_zero (ha p h))) (fun h => hne (hb p h))
  intro p hp
  by_contra hpne
  obtain ⟨a,ha,hqa⟩ := existsA ⟨p,hp,hpne⟩
  obtain ⟨b,hb,hqb⟩ := existsB ⟨p,hp,hpne⟩
  have haB : a ∉ B := fun h => (Finset.disjoint_left.mp hdis) ha h
  have hbA : b ∉ A := fun h => (Finset.disjoint_left.mp hdis) h hb
  have hcnt (i : Fin 7) (t : ℚ) := equal_counts A B (x i : ℚ) (y i : ℚ) t (hline i t)
  have hAB := count_outside_line x y hd A B a ha haB hcnt u v t hn
    ((hcover a (Finset.mem_union_left B ha)).resolve_left hqa)
  have hBA := count_outside_line x y hd B A b hb hbA (fun i t => (hcnt i t).symm) u v t hn
    ((hcover b (Finset.mem_union_right A hb)).resolve_left hqb)
  have hq := seven_points_off_quadratic x y hd A B hA hline a ha haB Q hQ hqa
  let T := (A ∪ B).filter (fun p => value Q p ≠ 0)
  let U := A.filter (fun p => dot u v p ≠ t)
  let V := B.filter (fun p => dot u v p ≠ t)
  have hu : Disjoint U V := Finset.disjoint_left.mpr fun p hp hq =>
    Finset.disjoint_left.mp hdis (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
  have htv : Disjoint T (U ∪ V) := Finset.disjoint_left.mpr fun p hp hv => by
    have hh := Finset.mem_filter.mp hp
    have hl := (hcover p hh.1).resolve_left hh.2
    exact (Finset.mem_union.mp hv).elim
      (fun hp => (Finset.mem_filter.mp hp).2 hl) (fun hp => (Finset.mem_filter.mp hp).2 hl)
  have hs : T ∪ (U ∪ V) ⊆ A ∪ B := by
    intro p hp
    rcases Finset.mem_union.mp hp with ht | h
    · exact (Finset.mem_filter.mp ht).1
    · exact (Finset.mem_union.mp h).elim
        (fun h => Finset.mem_union_left B (Finset.mem_filter.mp h).1)
        (fun h => Finset.mem_union_right A (Finset.mem_filter.mp h).1)
  have hle := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint htv,Finset.card_union_of_disjoint hu,
    Finset.card_union_of_disjoint hdis] at hle
  change 7 ≤ T.card at hq
  change 6 ≤ U.card at hBA
  change 6 ≤ V.card at hAB
  omega

private def affineForm (u v t : ℚ) : Form :=
  C u * X 0 + C v * X 1 - C t

private theorem affine_degree (u v t : ℚ) : (affineForm u v t).totalDegree ≤ 1 := by
  have h (c : ℚ) (j : Fin 2) : (C c * X j : Form).totalDegree ≤ 1 := by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_sub_C_le _ _).trans
    ((MvPolynomial.totalDegree_add _ _).trans (max_le (h u 0) (h v 1)))

private theorem affine_value (u v t : ℚ) (p : Point) :
    value (affineForm u v t) p = 0 ↔ dot u v p = t := by
  simp [affineForm,value,coord,dot,sub_eq_zero]

/-- Even a union of two lines cannot support a nonempty disjoint small collision. -/
theorem empty_of_two_lines (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (u v t u' v' t' : ℚ) (hn : u ≠ 0 ∨ v ≠ 0) (hn' : u' ≠ 0 ∨ v' ≠ 0)
    (hcover : ∀ p ∈ A ∪ B, dot u v p = t ∨ dot u' v' p = t') :
    A ∪ B = ∅ := by
  have hall := not_line_and_quadratic x y hd A B hA hB hdis hline u' v' t' hn'
    (affineForm u v t) ((affine_degree u v t).trans (by decide)) (fun p hp =>
      (hcover p hp).elim (fun h => .inl ((affine_value u v t p).mpr h)) .inr)
  have hL (p : Point) (hp : p ∈ A ∪ B) := (affine_value u v t p).mp (hall p hp)
  have hcnt (i : Fin 7) (t : ℚ) := equal_counts A B (x i : ℚ) (y i : ℚ) t (hline i t)
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  rcases Finset.mem_union.mp hp with ha | hb
  · have h := count_outside_line x y hd A B p ha
      (fun h => (Finset.disjoint_left.mp hdis) ha h) hcnt u v t hn (hL p hp)
    have hz : (B.filter (fun q => dot u v q ≠ t)) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro q hq
      exact (Finset.mem_filter.mp hq).2 (hL q (Finset.mem_union_right A (Finset.mem_filter.mp hq).1))
    simp [hz] at h
  · have h := count_outside_line x y hd B A p hb
      (fun h => (Finset.disjoint_left.mp hdis) h hb) (fun i t => (hcnt i t).symm) u v t hn (hL p hp)
    have hz : (A.filter (fun q => dot u v q ≠ t)) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro q hq
      exact (Finset.mem_filter.mp hq).2 (hL q (Finset.mem_union_left B (Finset.mem_filter.mp hq).1))
    simp [hz] at h

#print axioms seven_points_off_quadratic
#print axioms not_line_and_quadratic
#print axioms empty_of_two_lines

end

end SevenDirections.GeometricSeparator

/-! A finite-dimensional proof of the intersection bound for plane cubics. -/
namespace SevenDirections.CubicIntersection

noncomputable section

open scoped BigOperators
open MvPolynomial
open SevenDirections.MomentRank (Point)
open SevenDirections.CommonCubic (allTerms mem_allTerms)
open SevenDirections.GeometricSeparator (Form value singleton_line)

private theorem top_ne_zero (P : Form) (hn : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  have hs : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hn
  obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_sup P.support hs (fun w => w.sum fun _ j => j)
  have hd : v.degree = P.totalDegree := he.symm
  intro hz
  have hh := congrArg (fun Q : Form => coeff v Q) hz
  simp only [coeff_homogeneousComponent, hd, if_true, coeff_zero] at hh
  exact (mem_support_iff.mp hv) hh

private theorem lower_degree (P : Form) (hn : 0 < P.totalDegree) :
    (P - homogeneousComponent P.totalDegree P).totalDegree < P.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hn]
  intro v hv
  have he : v.degree < P.totalDegree := by
    by_contra! h
    have hc := mem_support_iff.mp hv
    rw [coeff_sub, coeff_homogeneousComponent] at hc
    by_cases hv' : v.degree = P.totalDegree
    · simp [hv'] at hc
    · have hg : P.totalDegree < v.degree := lt_of_le_of_ne h (Ne.symm hv')
      have hz : coeff v P = 0 := coeff_eq_zero_of_totalDegree_lt hg
      simp [hv',hz] at hc
  exact he

private theorem degree_C_mul_eq (a : ℚ) (ha : a ≠ 0) (P : Form) :
    (C a * P).totalDegree = P.totalDegree := by
  apply le_antisymm
  · simpa using totalDegree_mul (C a : Form) P
  · have he : C a⁻¹ * (C a * P) = P := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha,C_1,one_mul]
    have hh := totalDegree_mul (C a⁻¹ : Form) (C a * P)
    simpa [he] using hh

/-- In two variables over the rationals the highest total degrees add. -/
theorem totalDegree_mul_eq (P Q : Form) (hp : P ≠ 0) (hq : Q ≠ 0) :
    (P*Q).totalDegree = P.totalDegree+Q.totalDegree := by
  by_cases hp0 : P.totalDegree = 0
  · let a := coeff 0 P
    have ha : C a = P := (totalDegree_eq_zero_iff_eq_C.mp hp0).symm
    have hna : a ≠ 0 := by intro h; apply hp; rw [← ha,h,C_0]
    rw [← ha,degree_C_mul_eq a hna Q,totalDegree_C,zero_add]
  by_cases hq0 : Q.totalDegree = 0
  · let a := coeff 0 Q
    have ha : C a = Q := (totalDegree_eq_zero_iff_eq_C.mp hq0).symm
    have hna : a ≠ 0 := by intro h; apply hq; rw [← ha,h,C_0]
    rw [← ha,mul_comm P,degree_C_mul_eq a hna P,totalDegree_C,add_zero]
  let T := homogeneousComponent P.totalDegree P
  let U := homogeneousComponent Q.totalDegree Q
  let P' := P-T
  let Q' := Q-U
  have hT : T.totalDegree = P.totalDegree :=
    (homogeneousComponent_isHomogeneous _ _).totalDegree (top_ne_zero P hp)
  have hU : U.totalDegree = Q.totalDegree :=
    (homogeneousComponent_isHomogeneous _ _).totalDegree (top_ne_zero Q hq)
  have hlP : P'.totalDegree < P.totalDegree := lower_degree P (Nat.pos_of_ne_zero hp0)
  have hlQ : Q'.totalDegree < Q.totalDegree := lower_degree Q (Nat.pos_of_ne_zero hq0)
  have htop : (T*U).totalDegree = P.totalDegree+Q.totalDegree :=
    ((homogeneousComponent_isHomogeneous _ _).mul
      (homogeneousComponent_isHomogeneous _ _)).totalDegree
        (mul_ne_zero (top_ne_zero P hp) (top_ne_zero Q hq))
  have hrest : (T*Q'+P'*U+P'*Q').totalDegree < P.totalDegree+Q.totalDegree := by
    apply lt_of_le_of_lt (totalDegree_add _ _)
    apply max_lt
    · apply lt_of_le_of_lt (totalDegree_add _ _)
      apply max_lt
      · have hh := totalDegree_mul T Q'
        omega
      · have hh := totalDegree_mul P' U
        omega
    · have hh := totalDegree_mul P' Q'
      omega
  have he : P*Q = T*U+(T*Q'+P'*U+P'*Q') := by
    dsimp only [P',Q']
    ring
  rw [he,totalDegree_add_eq_left_of_totalDegree_lt (hrest.trans_eq htop.symm),htop]

abbrev Space (d : Nat) := restrictTotalDegree (Fin 2) ℚ d

private theorem finsupp_sum_two (d : Fin 2 →₀ Nat) :
    (d.sum fun _ a => a) = d 0+d 1 := by
  classical
  unfold Finsupp.sum
  have h : (∑ i ∈ d.support,d i) = ∑ i : Fin 2,d i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    exact Finsupp.not_mem_support_iff.mp hi
  rw [h,Fin.sum_univ_two]

private def exponentEquiv (d : Nat) :
    {s : Fin 2 →₀ Nat // (s.sum fun _ e => e) ≤ d} ≃ (allTerms d : Finset (Nat × Nat)) where
  toFun s := ⟨(s.val 0,s.val 1),(mem_allTerms d _).mpr
    (by simpa [SevenDirections.CommonCubic.degree, finsupp_sum_two] using s.property)⟩
  invFun e := ⟨Finsupp.single 0 e.val.1+Finsupp.single 1 e.val.2,by
    rw [finsupp_sum_two]
    simpa [SevenDirections.CommonCubic.degree,Finsupp.single_apply] using
      (mem_allTerms d e.val).mp e.property⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Finsupp.single_apply]
  right_inv e := by
    apply Subtype.ext
    simp [Finsupp.single_apply]

theorem dim_space (d : Nat) : Module.finrank ℚ (Space d) = (allTerms d).card := by
  classical
  let s : Set (Fin 2 →₀ Nat) := {t | (t.sum fun _ e => e) ≤ d}
  let e : s ≃ (allTerms d : Finset (Nat × Nat)) := exponentEquiv d
  letI : Fintype s := Fintype.ofEquiv _ e.symm
  change Module.finrank ℚ (restrictSupport ℚ s) = _
  calc
    _ = Fintype.card s := Module.finrank_eq_card_basis (basisRestrictSupport ℚ s)
    _ = _ := (Fintype.card_congr e).trans (Fintype.card_coe _)

private theorem space_degree {d : Nat} (P : Space d) : (P.val : Form).totalDegree ≤ d :=
  (mem_restrictTotalDegree _ _ _).mp P.property

private def pairMap (P Q : Form) (hp : P.totalDegree ≤ 3) (hq : Q.totalDegree ≤ 3) :
    (Space 14 × Space 14) →ₗ[ℚ] Space 17 where
  toFun r := ⟨r.1.val*P+r.2.val*Q, (mem_restrictTotalDegree _ _ _).mpr (by
    apply (totalDegree_add _ _).trans
    have h₁ := (totalDegree_mul r.1.val P).trans (add_le_add (space_degree r.1) hp)
    have h₂ := (totalDegree_mul r.2.val Q).trans (add_le_add (space_degree r.2) hq)
    exact max_le h₁ h₂)⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add, Submodule.coe_add]
    ring
  map_smul' a b := by
    apply Subtype.ext
    simp only [Prod.smul_fst,Prod.smul_snd, Submodule.coe_smul, RingHom.id_apply]
    simp [Algebra.smul_def]
    ring

private def parameter (P Q : Form) (hp : P.totalDegree ≤ 3) (hq : Q.totalDegree ≤ 3) :
    Space 11 →ₗ[ℚ] LinearMap.ker (pairMap P Q hp hq) where
  toFun H :=
    ⟨(⟨H.val*Q,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_mul _ _).trans (add_le_add (space_degree H) hq))⟩,
      ⟨-(H.val*P),(mem_restrictTotalDegree _ _ _).mpr (by
        rw [totalDegree_neg]
        exact (totalDegree_mul _ _).trans (add_le_add (space_degree H) hp))⟩),
      (LinearMap.mem_ker).mpr (by
        apply Subtype.ext
        change H.val*Q*P + -(H.val*P)*Q = 0
        ring)⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change (a.val+b.val)*Q = a.val*Q+b.val*Q
      ring
    · change -((a.val+b.val)*P) = -(a.val*P)+ -(b.val*P)
      ring
  map_smul' a b := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change (a • b.val)*Q = a • (b.val*Q)
      simp [Algebra.smul_def,mul_assoc]
    · change -((a • b.val)*P) = a • (-(b.val*P))
      simp [Algebra.smul_def,mul_assoc]

private theorem parameter_surj (P Q : Form) (hP : Prime P) (hp : P.totalDegree = 3)
    (hq : Q.totalDegree ≤ 3) (hnd : ¬P ∣ Q) :
    Function.Surjective (parameter P Q hp.le hq) := by
  intro R
  have hr := congrArg Subtype.val (LinearMap.mem_ker.mp R.property)
  change R.val.1.val*P+R.val.2.val*Q = 0 at hr
  have hdiv : P ∣ R.val.2.val * Q := by
    refine ⟨-R.val.1.val,?_⟩
    linear_combination hr
  have hdvd := (hP.dvd_mul.mp hdiv).resolve_right hnd
  obtain ⟨H,hS⟩ := hdvd
  have hR : R.val.1.val = -H*Q := by
    apply mul_left_cancel₀ hP.ne_zero
    rw [hS] at hr
    linear_combination hr
  have hH : H.totalDegree ≤ 11 := by
    by_cases hz : H = 0
    · simp [hz]
    · have h := space_degree R.val.2
      rw [hS,totalDegree_mul_eq P H hP.ne_zero hz,hp] at h
      omega
  let T : Space 11 := ⟨-H,(mem_restrictTotalDegree _ _ _).mpr (by rwa [totalDegree_neg])⟩
  refine ⟨T,?_⟩
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change -H*Q=R.val.1.val
    exact hR.symm
  · change -(-H*P)=R.val.2.val
    rw [hS]
    ring

private def evalLinear (S : Finset Point) (d : Nat) : Space d →ₗ[ℚ] (S → ℚ) where
  toFun P p := value P.val p.val
  map_add' a b := by
    funext p
    simp [value]
  map_smul' a b := by
    funext p
    simp [value,Algebra.smul_def]


private theorem point_separator (S : Finset Point) (hS : S.card ≤ 18) (p : S) :
    ∃ P : Space 17, ∀ q : S, value P.val q.val = if q = p then 1 else 0 := by
  classical
  let T := S.erase p.val
  have hex (q : T) : ∃ L : Form, L.totalDegree ≤ 1 ∧ value L p.val ≠ 0 ∧ value L q.val = 0 :=
    singleton_line q.val p.val (Finset.ne_of_mem_erase q.property)
  let L (q : T) := Classical.choose (hex q)
  have hL (q : T) := Classical.choose_spec (hex q)
  let R : Form := ∏ q : T, L q
  have hRd : R.totalDegree ≤ T.card := by
    have h := totalDegree_finset_prod (Finset.univ : Finset T) L
    apply h.trans
    calc
      _ ≤ ∑ _ : T, 1 := Finset.sum_le_sum fun i _ => (hL i).1
      _ = _ := by simp
  have hRp : value R p.val ≠ 0 := by
    unfold R value
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun q _ => (hL q).2.1)
  let P : Form := C (value R p.val)⁻¹ * R
  have hdeg : P.totalDegree ≤ 17 := by
    have h := totalDegree_mul (C (value R p.val)⁻¹ : Form) R
    rw [totalDegree_C,zero_add] at h
    have hc : T.card = S.card-1 := Finset.card_erase_of_mem p.property
    change P.totalDegree ≤ _ at h
    omega
  refine ⟨⟨P,(mem_restrictTotalDegree _ _ _).mpr hdeg⟩,?_⟩
  intro q
  by_cases he : q = p
  · subst q
    rw [if_pos rfl]
    have h : value P p.val = (value R p.val)⁻¹ * value R p.val := by simp [value,P]
    exact h.trans (inv_mul_cancel₀ hRp)
  · rw [if_neg he]
    have hne : q.val ≠ p.val := fun h => he (Subtype.ext h)
    let r : T := ⟨q.val, Finset.mem_erase.mpr ⟨hne,q.property⟩⟩
    have hr : value R q.val = 0 := by
      unfold R value
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (hL r).2.2
    simp [P,value,show (MvPolynomial.eval _ R : ℚ) = 0 from hr]

private theorem eval_surj (S : Finset Point) (hS : S.card ≤ 18) :
    Function.Surjective (evalLinear S 17) := by
  classical
  intro f
  let G (p : S) := Classical.choose (point_separator S hS p)
  have hg (p q : S) : value (G p).val q.val = if q = p then 1 else 0 :=
    Classical.choose_spec (point_separator S hS p) q
  refine ⟨∑ p : S, f p • G p,?_⟩
  rw [map_sum]
  funext q
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ p : S, f p * value (G p).val q.val) = f q
  simp_rw [hg]
  simp

set_option synthInstance.maxHeartbeats 120000 in
set_option maxRecDepth 20000 in
private theorem dims_fixed :
    Module.finrank ℚ (Space 17) = 171 ∧
    Module.finrank ℚ (Space 14 × Space 14) = 240 ∧
    Module.finrank ℚ (Space 11) = 78 := by
  simp only [Module.finrank_prod,dim_space]
  decide

/-- Two plane polynomials of degree at most three have at most nine common
    points (among any set of at most eighteen) when one is a prime cubic
    and it does not divide the other. -/
theorem at_most_nine_common_zeros (S : Finset Point) (hS : S.card ≤ 18)
    (P Q : Form) (hP : Prime P) (hp : P.totalDegree = 3) (hq : Q.totalDegree ≤ 3)
    (hnd : ¬P ∣ Q) (hPv : ∀ s ∈ S, value P s = 0) (hQv : ∀ s ∈ S, value Q s = 0) :
    S.card ≤ 9 := by
  let f := pairMap P Q hp.le hq
  let g := evalLinear S 17
  have hf : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext s
    change value (r.1.val*P+r.2.val*Q) s.val = 0
    unfold value
    rw [map_add,map_mul,map_mul]
    have hpv : value P s.val = 0 := hPv s.val s.property
    have hqv : value Q s.val = 0 := hQv s.val s.property
    simp only [value] at hpv hqv
    rw [hpv,hqv,mul_zero,mul_zero,add_zero]
  have hker : Module.finrank ℚ (LinearMap.ker f) ≤ Module.finrank ℚ (Space 11) := by
    have h := LinearMap.finrank_range_le (parameter P Q hp.le hq)
    rw [LinearMap.range_eq_top.mpr (parameter_surj P Q hP hp hq hnd),finrank_top] at h
    exact h
  have hrank := Submodule.finrank_mono hf
  have hnullf := LinearMap.finrank_range_add_finrank_ker f
  have hnullg := LinearMap.finrank_range_add_finrank_ker g
  have hfull : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr (eval_surj S hS)
  rw [hfull,finrank_top] at hnullg
  have hc : Module.finrank ℚ (S → ℚ) = S.card := by
    simp [Module.finrank_pi_fintype]
  obtain ⟨hd17,hd14,hd11⟩ := dims_fixed
  rw [hd14] at hnullf
  rw [hc,hd17] at hnullg
  rw [hd11] at hker
  omega


private theorem vanishes_other (A B : Finset Point) (Q : Form) (hd : Q.totalDegree ≤ 3)
    (hm : ∀ a b, a+b ≤ 7 → SevenDirections.MomentRank.signedMoment (A ∪ B)
      (SevenDirections.CommonCubic.massDifference A B) a b = 0)
    (hA : ∀ p ∈ A, value Q p = 0) : ∀ p ∈ B, value Q p = 0 := by
  have hQ2 : (Q*Q).totalDegree ≤ 7 := by
    have h := totalDegree_mul Q Q
    omega
  have h := SevenDirections.GeometricSeparator.sum_value_equal A B (Q*Q) hQ2 hm
  have he : (∑ p ∈ A, value Q p ^ 2) = (∑ p ∈ B, value Q p ^ 2) := by
    simpa only [value,map_mul,pow_two] using h
  have h0 : (∑ p ∈ A, value Q p ^ 2) = 0 := by
    exact Finset.sum_eq_zero (fun p hp => by simp [hA p hp])
  rw [h0] at he
  intro p hp
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg (value Q q))).mp he.symm p hp
  exact pow_eq_zero hz

private theorem eval_surj_of_prime (A B : Finset Point) (hA : A.card ≤ 9)
    (hsize : 9 < (A ∪ B).card) (hmax : (A ∪ B).card ≤ 18)
    (P : Form) (hP : Prime P) (hp : P.totalDegree = 3)
    (hroot : ∀ p ∈ A ∪ B, value P p = 0)
    (hm : ∀ a b, a+b ≤ 7 → SevenDirections.MomentRank.signedMoment (A ∪ B)
      (SevenDirections.CommonCubic.massDifference A B) a b = 0) :
    Function.Surjective (evalLinear A 3) := by
  let f := evalLinear A 3
  let p3 : Space 3 := ⟨P,(mem_restrictTotalDegree _ _ _).mpr hp.le⟩
  have hpker : p3 ∈ LinearMap.ker f := by
    apply LinearMap.mem_ker.mpr
    funext p
    exact hroot p.val (Finset.mem_union_left B p.property)
  let pk : LinearMap.ker f := ⟨p3,hpker⟩
  let phi : ℚ →ₗ[ℚ] LinearMap.ker f :=
    { toFun := fun a => a • pk
      map_add' := fun a b => add_smul a b pk
      map_smul' := fun a b => mul_smul a b pk }
  have hs : Function.Surjective phi := by
    intro q
    have hqA (p : Point) (hpa : p ∈ A) : value q.val.val p = 0 :=
      congrFun (LinearMap.mem_ker.mp q.property) (⟨p,hpa⟩ : A)
    have hqd := space_degree q.val
    have hqB := vanishes_other A B q.val.val hqd hm hqA
    have hQ : P ∣ q.val.val := by
      by_contra hn
      have hb := at_most_nine_common_zeros (A ∪ B) hmax P q.val.val hP hp hqd hn hroot
        (fun p hp => (Finset.mem_union.mp hp).elim (hqA p) (hqB p))
      omega
    obtain ⟨R,hR⟩ := hQ
    have hr : R.totalDegree = 0 := by
      by_cases hz : R = 0
      · simp [hz]
      · rw [hR,totalDegree_mul_eq P R hP.ne_zero hz,hp] at hqd
        omega
    have hc : R = C (coeff 0 R) := totalDegree_eq_zero_iff_eq_C.mp hr
    refine ⟨coeff 0 R,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (coeff 0 R) • P = q.val.val
    rw [Algebra.smul_def]
    change C (coeff 0 R)*P = q.val.val
    rw [hR]
    conv_rhs => rw [hc]
    exact mul_comm _ _
  have hker : Module.finrank ℚ (LinearMap.ker f) ≤ 1 := by
    have h := LinearMap.finrank_range_le phi
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self] at h
    exact h
  have hn := LinearMap.finrank_range_add_finrank_ker f
  have hd3 : Module.finrank ℚ (Space 3) = 10 := by rw [dim_space]; decide
  rw [hd3] at hn
  have hdim : Module.finrank ℚ (A → ℚ) = A.card := by simp [Module.finrank_pi_fintype]
  have hle : Module.finrank ℚ (LinearMap.range f) ≤ A.card := by
    rw [← hdim]
    exact Submodule.finrank_le _
  have hrange : Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ (A → ℚ) := by
    rw [hdim]
    omega
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrange)

private theorem eval_to_interpolation (A : Finset Point) (hs : Function.Surjective (evalLinear A 3)) :
    SevenDirections.CommonCubic.HasCubicInterpolation A := by
  classical
  intro p hp
  obtain ⟨R,hR⟩ := hs (fun q => if q.val = p then 1 else 0)
  let T := SevenDirections.GeometricSeparator.termsOf R.val
  let coeffs := fun e => R.val.coeff (SevenDirections.GeometricSeparator.toFinsupp e)
  let c := fun e => if e ∈ T then coeffs e else 0
  have hT : T ⊆ allTerms 3 := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    apply (mem_allTerms _ _).mpr
    rw [← SevenDirections.GeometricSeparator.sum_exponent]
    exact (MvPolynomial.le_totalDegree hd).trans (space_degree R)
  refine ⟨c,?_⟩
  intro q hq
  have hv : value R.val q = (if q = p then 1 else 0) :=
    congrFun hR (⟨q,hq⟩ : A)
  rw [SevenDirections.GeometricSeparator.value_as_monomials] at hv
  have he : SevenDirections.MomentRank.evaluateMonomials (allTerms 3) c q =
      SevenDirections.MomentRank.evaluateMonomials T coeffs q := by
    unfold SevenDirections.MomentRank.evaluateMonomials
    rw [← Finset.sum_subset hT]
    · apply Finset.sum_congr rfl
      intro e he
      simp [c,he]
    · intro e _ he
      simp [c,he]
  simpa [he,T,coeffs] using hv

/-- The prime cubic case is incompatible with seven equal projections. -/
theorem no_disjoint_prime_cubic_collision (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, SevenDirections.MomentRank.lineMass (A ∪ B)
      (SevenDirections.CommonCubic.massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (P : Form) (hP : Prime P) (hp : P.totalDegree = 3)
    (hroot : ∀ p ∈ A ∪ B, value P p = 0) : False := by
  open SevenDirections.GeometricSeparator in
  have counts (i : Fin 7) (t : ℚ) :=
    equal_counts A B (x i : ℚ) (y i : ℚ) t (hline i t)
  obtain ⟨p,hpA⟩ := hAn
  have hpB : p ∉ B := fun h => Finset.disjoint_left.mp hdis hpA h
  have hcount (U V : Finset Point) (p : Point) (hp : p ∈ U) (hn : p ∉ V)
      (hproj : ∀ i t, (U.filter (fun q => SevenDirections.GeometricSeparator.dot (x i : ℚ) (y i : ℚ) q = t)).card =
        (V.filter (fun q => SevenDirections.GeometricSeparator.dot (x i : ℚ) (y i : ℚ) q = t)).card) : 6 ≤ V.card := by
    have h := SevenDirections.GeometricSeparator.count_outside_line x y hd U V p hp hn hproj
      1 0 (SevenDirections.GeometricSeparator.dot 1 0 p) (.inl one_ne_zero) rfl
    exact h.trans (Finset.card_filter_le _ _)
  have hB6 := hcount A B p hpA hpB counts
  obtain ⟨q,hqB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hqA : q ∉ A := fun h => Finset.disjoint_left.mp hdis h hqB
  have hA6 := hcount B A q hqB hqA (fun i t => (counts i t).symm)
  have hsize : 9 < (A ∪ B).card := by rw [Finset.card_union_of_disjoint hdis]; omega
  have hmax : (A ∪ B).card ≤ 18 := by rw [Finset.card_union_of_disjoint hdis]; omega
  have hm := SevenDirections.CommonCubic.moments_through_seven_of_small_images x y hd A B hA hline
  have hm' : ∀ a b, a+b ≤ 7 → SevenDirections.MomentRank.signedMoment (B ∪ A)
      (SevenDirections.CommonCubic.massDifference B A) a b = 0 := by
    intro a b hab
    have h := hm a b hab
    unfold SevenDirections.MomentRank.signedMoment at h ⊢
    let F (p : Point) := p.1^a*p.2^b
    have hmA := SevenDirections.CommonCubic.mass_sum_difference A B F
    have hmB := SevenDirections.CommonCubic.mass_sum_difference B A F
    simp only [F,← mul_assoc] at hmA hmB
    rw [hmA,sub_eq_zero] at h
    rw [hmB,sub_eq_zero]
    exact h.symm
  have hi := eval_to_interpolation A (eval_surj_of_prime A B hA hsize hmax P hP hp hroot hm)
  have hj := eval_to_interpolation B (eval_surj_of_prime B A hB (by simpa [Finset.union_comm] using hsize)
    (by simpa [Finset.union_comm] using hmax) P hP hp
    (fun r hr => hroot r (by simpa [Finset.union_comm] using hr)) hm')
  have he := SevenDirections.CommonCubic.equal_of_cubic_interpolation A B hi hj hm
  exact hpB (he ▸ hpA)


private theorem positive_degree_not_unit (P : Form) (hp : 0 < P.totalDegree) :
    ¬ IsUnit P := by
  intro hu
  obtain ⟨Q,hQ⟩ := hu.exists_right_inv
  have hPne : P ≠ 0 := fun hz => by simp [hz] at hQ
  have hQne : Q ≠ 0 := fun hz => by simp [hz] at hQ
  have h := totalDegree_mul_eq P Q hPne hQne
  rw [hQ,totalDegree_one] at h
  omega

private theorem degree_positive_of_nonunit (P : Form) (hp : P ≠ 0) (hu : ¬IsUnit P) :
    0 < P.totalDegree := by
  by_contra! h
  have hz : P.totalDegree = 0 := by omega
  have he : P = C (coeff 0 P) := totalDegree_eq_zero_iff_eq_C.mp hz
  have hne : coeff 0 P ≠ 0 := by
    intro h
    exact hp (he.trans (by rw [h,C_0]))
  apply hu
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hne).map (C : ℚ →+* Form)

/-- A rational cubic is prime or is the product of an affine linear
    polynomial and a quadratic. -/
theorem prime_or_linear_times_quadratic (P : Form) (hp : P.totalDegree = 3) :
    Prime P ∨ ∃ L Q : Form, P = L*Q ∧ L.totalDegree = 1 ∧ Q.totalDegree = 2 := by
  classical
  by_cases h : Irreducible P
  · exact .inl (UniqueFactorizationMonoid.irreducible_iff_prime.mp h)
  right
  have hu : ¬IsUnit P := positive_degree_not_unit P (by omega)
  have hex : ∃ L Q : Form, P=L*Q ∧ ¬IsUnit L ∧ ¬IsUnit Q := by
    by_contra hn
    apply h
    refine ⟨hu,?_⟩
    intro L Q he
    by_contra! hn'
    exact hn ⟨L,Q,he,hn'.1,hn'.2⟩
  obtain ⟨L,Q,he,hl,hq⟩ := hex
  have h0 : P ≠ 0 := by intro hz; simp [hz] at hp
  have hl0 : L ≠ 0 := by intro hz; exact h0 (by simp [he,hz])
  have hq0 : Q ≠ 0 := by intro hz; exact h0 (by simp [he,hz])
  have hLd := degree_positive_of_nonunit L hl0 hl
  have hQd := degree_positive_of_nonunit Q hq0 hq
  rw [he,totalDegree_mul_eq L Q hl0 hq0] at hp
  by_cases hL : L.totalDegree = 1
  · exact ⟨L,Q,he,hL,by omega⟩
  · exact ⟨Q,L,he.trans (mul_comm _ _),by omega,by omega⟩


private abbrev fromExp := SevenDirections.GeometricSeparator.toFinsupp

private theorem fromExp_zero_one (v : ℕ × ℕ) :
    (fromExp v) 0 = v.1 ∧ (fromExp v) 1 = v.2 := by
  simp [SevenDirections.GeometricSeparator.toFinsupp,Finsupp.single_apply]

private theorem exp_injective : Function.Injective fromExp := by
  intro a b h
  apply Prod.ext
  · have he := congrArg (fun s : Fin 2 →₀ Nat => s 0) h
    simpa only [(fromExp_zero_one a).1,(fromExp_zero_one b).1] using he
  · have he := congrArg (fun s : Fin 2 →₀ Nat => s 1) h
    simpa only [(fromExp_zero_one a).2,(fromExp_zero_one b).2] using he

private theorem fromExp_sum (v : ℕ × ℕ) :
    ((fromExp v).sum fun _ e => e) = v.1+v.2 := by
  rw [finsupp_sum_two,(fromExp_zero_one v).1,(fromExp_zero_one v).2]

private theorem value_monom (e : ℕ × ℕ) (c : ℚ) (p : Point) :
    value (monomial (fromExp e) c : Form) p = c*p.1^e.1*p.2^e.2 := by
  unfold value
  rw [eval_monomial,SevenDirections.GeometricSeparator.prod_exponent,
    (fromExp_zero_one e).1,(fromExp_zero_one e).2,mul_assoc]

private def cubicExp (j : Fin 4) : ℕ × ℕ := (3-j.val,j.val)

private theorem cubic_sum (j : Fin 4) : (cubicExp j).1+(cubicExp j).2 = 3 := by
  have := j.isLt
  dsimp [cubicExp]
  omega

/-- Convert the explicit common-cubic coefficients to a genuine
    two-variable polynomial of total degree exactly three. -/
theorem exists_common_cubic_form (A B : Finset Point) (hA : A.card ≤ 9)
    (hm : SevenDirections.MomentRank.lowerMomentsZero (A ∪ B)
      (SevenDirections.CommonCubic.massDifference A B)) :
    ∃ P : Form, P.totalDegree = 3 ∧ ∀ p ∈ A ∪ B, value P p = 0 := by
  classical
  obtain ⟨a,ha,terms,c,hterms,hv⟩ := SevenDirections.CommonCubic.common_cubic A B hA hm
  let T : Form := ∑ j : Fin 4, monomial (fromExp (cubicExp j)) (a j)
  let L : Form := ∑ j ∈ terms, monomial (fromExp j) (c j)
  let P := T+L
  have hT : T.totalDegree ≤ 3 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_monomial_le _ _).trans (by change ((fromExp (cubicExp i)).sum fun _ e => e) ≤ 3; rw [fromExp_sum,cubic_sum])
  have hL : L.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i hi
    exact (totalDegree_monomial_le _ _).trans (by
      change ((fromExp i).sum fun _ e => e) ≤ 2
      rw [fromExp_sum]
      exact hterms i hi)
  have hle := (totalDegree_add T L).trans (max_le hT (hL.trans (by decide)))
  obtain ⟨j,hj⟩ : ∃ j : Fin 4, a j ≠ 0 := by
    by_contra hn
    apply ha
    funext i
    by_contra hi
    exact hn ⟨i,hi⟩
  have hcoeff : coeff (fromExp (cubicExp j)) P = a j := by
    have hTc : coeff (fromExp (cubicExp j)) T = a j := by
      simp only [T,coeff_sum,coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : fromExp (cubicExp i) ≠ fromExp (cubicExp j) := by
          intro he
          exact hij (Fin.ext (congrArg Prod.snd (exp_injective he)))
        simp [hne,Ne.symm hne]
      · simp
    have hLc : coeff (fromExp (cubicExp j)) L = 0 :=
      coeff_eq_zero_of_totalDegree_lt (by
        change L.totalDegree < ((fromExp (cubicExp j)).sum fun _ e => e)
        rw [fromExp_sum,cubic_sum]
        omega)
    simp [P,coeff_add,hTc,hLc]
  have hmember : fromExp (cubicExp j) ∈ P.support := mem_support_iff.mpr (by rwa [hcoeff])
  have hge := MvPolynomial.le_totalDegree hmember
  rw [fromExp_sum,cubic_sum] at hge
  refine ⟨P,le_antisymm hle hge,?_⟩
  intro p hp
  have he : value P p =
      SevenDirections.MomentRank.cubicTop a p + SevenDirections.MomentRank.cubicLower terms c p := by
    have ha' : value (T+L) p = value T p+value L p := by simp [value]
    have ht : value T p = ∑ j : Fin 4, value (monomial (fromExp (cubicExp j)) (a j)) p := by
      simp [T,value]
    have hl : value L p = ∑ j ∈ terms, value (monomial (fromExp j) (c j)) p := by
      simp [L,value]
    change value (T+L) p = _
    rw [ha',ht,hl]
    simp [value_monom,cubicExp,SevenDirections.MomentRank.cubicTop,SevenDirections.MomentRank.cubicLower]
  rw [he]
  exact hv p hp

def coef (P : Form) (a b : ℕ) : ℚ := coeff (fromExp (a,b)) P

private theorem value_over_allTerms (P : Form) (d : ℕ) (hP : P.totalDegree ≤ d) (p : Point) :
    value P p = ∑ j ∈ allTerms d, coef P j.1 j.2 * p.1^j.1*p.2^j.2 := by
  classical
  rw [SevenDirections.GeometricSeparator.value_as_monomials]
  unfold SevenDirections.MomentRank.evaluateMonomials
  apply Finset.sum_subset
  · intro e he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp he
    exact (mem_allTerms d _).mpr
      ((SevenDirections.GeometricSeparator.sum_exponent s).symm ▸ ((MvPolynomial.le_totalDegree hs).trans hP))
  · intro j _ hj
    have hc : coef P j.1 j.2 = 0 := by
      by_contra h
      apply hj
      refine Finset.mem_map.mpr ⟨fromExp j,mem_support_iff.mpr h,?_⟩
      exact Prod.ext (fromExp_zero_one j).1 (fromExp_zero_one j).2
    change coef P j.1 j.2 * p.1^j.1*p.2^j.2 = 0
    simp [hc]

private theorem coeff_eq_of_bounded (P Q : Form) (d : ℕ)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d)
    (h : ∀ j ∈ allTerms d, coef P j.1 j.2 = coef Q j.1 j.2) : P = Q := by
  ext s
  let j := SevenDirections.GeometricSeparator.toExponent s
  by_cases hs : j ∈ allTerms d
  · have he := h j hs
    change coeff (fromExp j) P = coeff (fromExp j) Q at he
    dsimp [j,fromExp] at he
    rwa [SevenDirections.GeometricSeparator.toFinsupp_toExponent] at he
  · have hd : d < ∑ i ∈ s.support, s i := by
      rw [SevenDirections.GeometricSeparator.sum_exponent]
      exact lt_of_not_ge (fun h => hs ((mem_allTerms d j).mpr h))
    rw [coeff_eq_zero_of_totalDegree_lt (hP.trans_lt hd),coeff_eq_zero_of_totalDegree_lt (hQ.trans_lt hd)]

theorem line_of_totalDegree_one (L : Form) (hL : L.totalDegree = 1) :
    ∃ u v t : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ p, value L p = 0 ↔ SevenDirections.GeometricSeparator.dot u v p = t := by
  have ht : allTerms 1 = {(1,0),(0,1),(0,0)} := by decide
  have h10 : fromExp (1,0) ≠ 0 := fun h => by
    have he := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
    simp [(fromExp_zero_one (1,0)).1] at he
  have h01 : fromExp (0,1) ≠ 0 := fun h => by
    have he := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
    simp [(fromExp_zero_one (0,1)).2] at he
  have h00 : fromExp (0,0) = 0 := by simp [fromExp,SevenDirections.GeometricSeparator.toFinsupp]
  have hn : coef L 1 0 ≠ 0 ∨ coef L 0 1 ≠ 0 := by
    by_contra! h
    have he : L = C (coef L 0 0) := by
      apply coeff_eq_of_bounded L _ 1 hL.le (by simp)
      intro j hj
      rw [ht] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · rw [h.1]
        simp [coef,coeff_C,Ne.symm h10]
      · rw [h.2]
        simp [coef,coeff_C,Ne.symm h01]
      · change coeff (fromExp (0,0)) L =
          coeff (fromExp (0,0)) (C (coeff (fromExp (0,0)) L))
        rw [h00]
        simp
    rw [he,totalDegree_C] at hL
    omega
  refine ⟨coef L 1 0,coef L 0 1,-coef L 0 0,hn,?_⟩
  intro p
  rw [value_over_allTerms L 1 hL.le,ht]
  simp [SevenDirections.GeometricSeparator.dot]
  constructor <;> intro h <;> linarith

theorem quadratic_value_coordinates (Q : Form) (hQ : Q.totalDegree = 2) :
    ∃ a b c d e f : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      ∀ p, value Q p = a*p.1^2 + b*p.1*p.2 + c*p.2^2 + d*p.1 + e*p.2 + f := by
  have ht : allTerms 2 = {(2,0),(1,1),(0,2),(1,0),(0,1),(0,0)} := by decide
  refine ⟨coef Q 2 0,coef Q 1 1,coef Q 0 2,coef Q 1 0,coef Q 0 1,coef Q 0 0,?_,?_⟩
  · by_contra! h
    have he : Q = 0 := by
      apply coeff_eq_of_bounded Q 0 2 hQ.le (by simp)
      intro j hj
      rw [ht] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact h.1.trans (by simp [coef]) | exact h.2.1.trans (by simp [coef]) |
        exact h.2.2.1.trans (by simp [coef]) | exact h.2.2.2.1.trans (by simp [coef]) |
        exact h.2.2.2.2.1.trans (by simp [coef]) | exact h.2.2.2.2.2.trans (by simp [coef])
    simp [he] at hQ
  · intro p
    rw [value_over_allTerms Q 2 hQ.le,ht]
    rw [Finset.sum_insert (by decide : (2,0) ∉ ({(1,1),(0,2),(1,0),(0,1),(0,0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (1,1) ∉ ({(0,2),(1,0),(0,1),(0,0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (0,2) ∉ ({(1,0),(0,1),(0,0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (1,0) ∉ ({(0,1),(0,0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by decide : (0,1) ∉ ({(0,0)} : Finset (ℕ × ℕ))),
      Finset.sum_singleton]
    dsimp only [Prod.fst, Prod.snd]
    ring

/-- Split a degree-three form into its four leading coefficients and the
six coefficients of total degree at most two, as required by MomentRank. -/
theorem cubic_coordinates (P : Form) (hp : P.totalDegree = 3) :
    ∃ a : Fin 4 → ℚ, a ≠ 0 ∧ ∀ p : Point, value P p =
      SevenDirections.MomentRank.cubicTop a p +
      SevenDirections.MomentRank.cubicLower (allTerms 2) (fun e => coef P e.1 e.2) p := by
  let a : Fin 4 → ℚ := fun i => coef P (3-i.val) i.val
  refine ⟨a, ?_, ?_⟩
  · intro hz
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr (show P ≠ 0 by
        intro h
        simp [h] at hp)) (fun w => w.sum fun _ j => j)
    have hdeg : d 0 + d 1 = 3 := (finsupp_sum_two d).symm.trans (he.symm.trans hp)
    let i : Fin 4 := ⟨d 1, by omega⟩
    have hc : coef P (3-d 1) (d 1) = 0 := congrFun hz i
    rw [show 3 - d 1 = d 0 by omega] at hc
    have hd' : fromExp (d 0,d 1) = d :=
      SevenDirections.GeometricSeparator.toFinsupp_toExponent d
    unfold coef at hc
    rw [hd'] at hc
    exact (mem_support_iff.mp hd) hc
  · intro p
    have ht : allTerms 3 =
        insert (3,0) (insert (2,1) (insert (1,2) (insert (0,3) (allTerms 2)))) := by decide
    rw [value_over_allTerms P 3 hp.le, ht]
    rw [Finset.sum_insert (by decide : (3,0) ∉ insert (2,1) (insert (1,2) (insert (0,3) (allTerms 2)))),
        Finset.sum_insert (by decide : (2,1) ∉ insert (1,2) (insert (0,3) (allTerms 2))),
        Finset.sum_insert (by decide : (1,2) ∉ insert (0,3) (allTerms 2)),
        Finset.sum_insert (by decide : (0,3) ∉ allTerms 2)]
    unfold SevenDirections.MomentRank.cubicTop SevenDirections.MomentRank.cubicLower
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
    <;> rfl

#print axioms at_most_nine_common_zeros
#print axioms no_disjoint_prime_cubic_collision
#print axioms prime_or_linear_times_quadratic
#print axioms exists_common_cubic_form

end

end SevenDirections.CubicIntersection
