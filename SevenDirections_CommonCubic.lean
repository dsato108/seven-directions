import Mathlib
import SevenDirections_UniversalRank

/-! A common cubic and moments through degree seven for images of at most nine points. -/
namespace SevenDirections.CommonCubic

noncomputable section

open scoped BigOperators
open SevenDirections.MomentRank (Point signedMoment lowerMomentsZero lineMass
  evaluateMonomials cubicTop cubicLower)

abbrev Exponent := ℕ × ℕ

def degree (j : Exponent) : Nat := j.1 + j.2

def allTerms (d : Nat) : Finset Exponent :=
  ((Finset.range (d+1)).product (Finset.range (d+1))).filter (fun j => degree j ≤ d)

theorem mem_allTerms (d : Nat) (j : Exponent) : j ∈ allTerms d ↔ degree j ≤ d := by
  rcases j with ⟨a,b⟩
  simp only [allTerms, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, degree]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨by omega, by omega⟩,h⟩

private abbrev C3 := {j // j ∈ allTerms 3}

private def linearEval (A : Finset Point) : (C3 → ℚ) →ₗ[ℚ] (A → ℚ) where
  toFun c p := ∑ j : C3, c j * (p.val.1 ^ j.val.1 * p.val.2 ^ j.val.2)
  map_add' c d := by
    funext p
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, RingHom.id_apply]

private def extendCoeff (c : C3 → ℚ) (j : Exponent) : ℚ :=
  if h : j ∈ allTerms 3 then c ⟨j,h⟩ else 0

private theorem exists_vanishing_coefficients (A : Finset Point) (hA : A.card ≤ 9) :
    ∃ c : Exponent → ℚ, (∃ j ∈ allTerms 3, c j ≠ 0) ∧
      ∀ p ∈ A, evaluateMonomials (allTerms 3) c p = 0 := by
  have hdim : Module.finrank ℚ (A → ℚ) < Module.finrank ℚ (C3 → ℚ) := by
    have h10 : (allTerms 3).card = 10 := by decide
    simpa [Module.finrank_pi_fintype, h10, Fintype.card_coe] using (show A.card < 10 by omega)
  have hker : LinearMap.ker (linearEval A) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hsome : ∃ j : C3, v j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,hj⟩ := hsome
  refine ⟨extendCoeff v, ⟨j.val,j.property,by simpa [extendCoeff,j.property] using hj⟩,?_⟩
  intro p hp
  have he := congrFun (LinearMap.mem_ker.mp hv) (⟨p,hp⟩ : A)
  change (∑ j : C3, v j * (p.1 ^ j.val.1 * p.2 ^ j.val.2)) = 0 at he
  rw [evaluateMonomials, ← Finset.sum_attach]
  simpa [extendCoeff, Finset.sum_attach, mul_assoc] using he

def massDifference (A B : Finset Point) (p : Point) : ℚ :=
  (if p ∈ A then 1 else 0) - (if p ∈ B then 1 else 0)

theorem mass_sum_difference (A B : Finset Point) (f : Point → ℚ) :
    (∑ p ∈ A ∪ B, massDifference A B p * f p) =
      (∑ p ∈ A, f p) - (∑ p ∈ B, f p) := by
  classical
  simp only [massDifference, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hA : (A ∪ B).filter (fun p => p ∈ A) = A := by ext p; simp; tauto
  have hB : (A ∪ B).filter (fun p => p ∈ B) = B := by ext p; simp; tauto
  rw [hA,hB]

private theorem mass_product_zero (s : Finset Point) (mass : Point → ℚ)
    (bound u v : Nat) (hdeg : u+v+6 ≤ bound)
    (h : ∀ e f : Nat, e+f ≤ bound → signedMoment s mass e f = 0)
    (terms : Finset Exponent) (c d : Exponent → ℚ)
    (ht : ∀ j ∈ terms, degree j ≤ 3) :
    (∑ p ∈ s, mass p * (evaluateMonomials terms c p * evaluateMonomials terms d p) *
      p.1^u * p.2^v) = 0 := by
  let mon (coef : Exponent → ℚ) (p : Point) (j : Exponent) :=
    coef j * p.1 ^ j.1 * p.2 ^ j.2
  have he (p : Point) : mass p * (evaluateMonomials terms c p * evaluateMonomials terms d p) *
      p.1^u * p.2^v =
      ∑ j ∈ terms, ∑ k ∈ terms, mass p * (mon c p j * mon d p k) * p.1^u * p.2^v := by
    simp only [evaluateMonomials, Finset.sum_mul, Finset.mul_sum, mon]
    rw [Finset.sum_comm]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hr : (∑ p ∈ s, mass p * (mon c p j * mon d p k) * p.1^u * p.2^v) =
      signedMoment s mass (j.1+k.1+u) (j.2+k.2+v) * (c j*d k) := by
    rw [signedMoment, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [mon,pow_add]
    ring
  rw [hr,h,zero_mul]
  have h₁ := ht j hj
  have h₂ := ht k hk
  simp only [degree] at h₁ h₂
  omega

private theorem mass_square_zero (s : Finset Point) (mass : Point → ℚ)
    (h : lowerMomentsZero s mass) (terms : Finset Exponent) (c : Exponent → ℚ)
    (ht : ∀ j ∈ terms, degree j ≤ 3) :
    (∑ p ∈ s, mass p * (evaluateMonomials terms c p)^2) = 0 := by
  simpa only [pow_zero,mul_one,pow_two] using mass_product_zero s mass 6 0 0
    (by decide) h terms c c ht

private theorem common_low_degree_curve (A B : Finset Point) (hA : A.card ≤ 9)
    (h : lowerMomentsZero (A ∪ B) (massDifference A B)) :
    ∃ c : Exponent → ℚ, (∃ j ∈ allTerms 3, c j ≠ 0) ∧
      ∀ p ∈ A ∪ B, evaluateMonomials (allTerms 3) c p = 0 := by
  obtain ⟨c,hc,hv⟩ := exists_vanishing_coefficients A hA
  have hsq := mass_square_zero (A ∪ B) (massDifference A B) h (allTerms 3) c
    (fun j hj => (mem_allTerms 3 j).mp hj)
  rw [mass_sum_difference] at hsq
  have hz : (∑ p ∈ A, evaluateMonomials (allTerms 3) c p ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hv p hp, zero_pow (by decide)]
  rw [hz,zero_sub,neg_eq_zero] at hsq
  have hvB : ∀ p ∈ B, evaluateMonomials (allTerms 3) c p = 0 := by
    intro p hp
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg
      (evaluateMonomials (allTerms 3) c q))).mp hsq p hp
    exact pow_eq_zero hs
  exact ⟨c,hc,fun p hp => (Finset.mem_union.mp hp).elim (hv p) (hvB p)⟩


private def topEmb : Fin 4 ↪ Exponent :=
  ⟨fun j => (3-j.val,j.val), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩

private def topTerms : Finset Exponent := Finset.univ.map topEmb

private theorem mem_topTerms (j : Exponent) : j ∈ topTerms ↔ degree j = 3 := by
  unfold topTerms
  constructor
  · intro hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    have := k.isLt
    change (3-k.val)+k.val = 3
    omega
  · intro hj
    have hj' : j.1+j.2 = 3 := hj
    let k : Fin 4 := ⟨j.2, by omega⟩
    refine Finset.mem_map.mpr ⟨k,Finset.mem_univ _,?_⟩
    apply Prod.ext
    · change 3-j.2 = j.1
      omega
    · rfl

private def topCoeff (terms : Finset Exponent) (c : Exponent → ℚ) (j : Fin 4) : ℚ :=
  if topEmb j ∈ terms then c (topEmb j) else 0

private theorem split_eval (terms : Finset Exponent) (c : Exponent → ℚ) (p : Point)
    (hterms : ∀ j ∈ terms, degree j ≤ 3) :
    evaluateMonomials terms c p =
      cubicTop (topCoeff terms c) p + cubicLower (terms.filter (fun j => degree j ≤ 2)) c p := by
  let f (j : Exponent) := c j * p.1 ^ j.1 * p.2 ^ j.2
  have htop : cubicTop (topCoeff terms c) p =
      ∑ j ∈ topTerms, (if j ∈ terms then f j else 0) := by
    rw [topTerms, Finset.sum_map]
    simp [cubicTop, topCoeff, topEmb, f, ite_mul]
  rw [htop, ← Finset.sum_filter]
  have hset : (topTerms.filter (fun j => j ∈ terms)) =
      terms.filter (fun j => ¬ degree j ≤ 2) := by
    ext j
    simp only [Finset.mem_filter, mem_topTerms]
    constructor
    · intro ⟨hj,hm⟩
      exact ⟨hm,by omega⟩
    · intro ⟨hm,hj⟩
      have := hterms j hm
      exact ⟨by omega,hm⟩
  rw [hset]
  change (∑ j ∈ terms, f j) = (∑ j ∈ terms.filter (fun j => ¬ degree j ≤ 2), f j) +
    ∑ j ∈ terms.filter (fun j => degree j ≤ 2), f j
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]

private def shiftEmb (k : Nat) : Exponent ↪ Exponent :=
  ⟨fun j => (j.1+k,j.2), by
    intro a b h
    have he : (a.1+k,a.2) = (b.1+k,b.2) := h
    injection he with h₁ h₂
    exact Prod.ext (Nat.add_right_cancel h₁) h₂⟩

/-- A nonzero polynomial of degree at most three can be represented by a
    vanishing cubic with nonzero cubic part, after multiplication by a power of x. -/
private theorem lift_to_cubic (s : Finset Point) (c : Exponent → ℚ)
    (hn : ∃ j ∈ allTerms 3, c j ≠ 0)
    (hv : ∀ p ∈ s, evaluateMonomials (allTerms 3) c p = 0) :
    ∃ a : Fin 4 → ℚ, a ≠ 0 ∧ ∃ terms : Finset Exponent, ∃ c' : Exponent → ℚ,
      (∀ j ∈ terms, degree j ≤ 2) ∧
      ∀ p ∈ s, cubicTop a p + cubicLower terms c' p = 0 := by
  let active := (allTerms 3).filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hnj⟩ := hn
  have hnA : active.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hnj⟩⟩
  have hne : (active.image degree).Nonempty := hnA.image _
  let d := (active.image degree).max' hne
  have hd : d ∈ active.image degree := Finset.max'_mem _ _
  obtain ⟨t,ht,hdt⟩ := Finset.mem_image.mp hd
  have ht' := Finset.mem_filter.mp ht
  have hd3 : d ≤ 3 := hdt ▸ (mem_allTerms 3 t).mp ht'.1
  have hcap (z : Exponent) (hz : z ∈ active) : degree z ≤ d :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)
  let k := 3-d
  let T := active.map (shiftEmb k)
  let c' (j : Exponent) := c (j.1-k,j.2)
  have hdeg (z : Exponent) (hz : z ∈ T) : degree z ≤ 3 := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    have ht := hcap w hw
    change w.1+k+w.2 ≤ 3
    dsimp [degree,k] at ht ⊢
    omega
  have hmax : degree (shiftEmb k t) = 3 := by
    change t.1+k+t.2 = 3
    dsimp [degree,k] at hdt ⊢
    omega
  have hcoeff (z : Exponent) : c' (shiftEmb k z) = c z := by
    simp [c', shiftEmb, Nat.add_sub_cancel]
  have hvalue (p : Point) : evaluateMonomials T c' p =
      p.1^k * evaluateMonomials (allTerms 3) c p := by
    have he : evaluateMonomials active c p = evaluateMonomials (allTerms 3) c p := by
      unfold evaluateMonomials
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      have hz : c j = 0 := by
        by_contra h
        exact hn (Finset.mem_filter.mpr ⟨hj,h⟩)
      simp [hz]
    rw [← he, evaluateMonomials, evaluateMonomials, Finset.mul_sum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    rw [hcoeff]
    simp only [shiftEmb, Function.Embedding.coeFn_mk, pow_add]
    ring
  let a := topCoeff T c'
  have ha : a ≠ 0 := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ((mem_topTerms _).mpr hmax)
    have hmem : topEmb i ∈ T := hi.symm ▸ (Finset.mem_map.mpr ⟨t,ht,rfl⟩ : shiftEmb k t ∈ T)
    have hh := congrFun h i
    change (if topEmb i ∈ T then c' (topEmb i) else 0) = 0 at hh
    rw [if_pos hmem, hi, hcoeff] at hh
    exact ht'.2 hh
  refine ⟨a,ha,T.filter (fun j => degree j ≤ 2),c',fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  intro p hp
  rw [← split_eval T c' p hdeg, hvalue, hv p hp, mul_zero]

/-- Two images share a cubic once their moments through degree six agree
    and at least one of the images has at most nine points. -/
theorem common_cubic (A B : Finset Point) (hA : A.card ≤ 9)
    (h : lowerMomentsZero (A ∪ B) (massDifference A B)) :
    ∃ a : Fin 4 → ℚ, a ≠ 0 ∧ ∃ terms : Finset Exponent, ∃ c : Exponent → ℚ,
      (∀ j ∈ terms, degree j ≤ 2) ∧
      ∀ p ∈ A ∪ B, cubicTop a p + cubicLower terms c p = 0 := by
  obtain ⟨c,hn,hv⟩ := common_low_degree_curve A B hA h
  exact lift_to_cubic (A ∪ B) c hn hv


private theorem powers_of_lines (s : Finset Point) (mass : Point → ℚ) (u v : ℚ)
    (h : ∀ t, lineMass s mass u v t = 0) (d : Nat) :
    SevenDirections.MomentRank.projectedPower s mass u v d = 0 := by
  let label (p : Point) := u*p.1+v*p.2
  have hl : ∀ p ∈ s, label p ∈ s.image label := fun p hp => Finset.mem_image_of_mem _ hp
  unfold SevenDirections.MomentRank.projectedPower
  rw [← Finset.sum_fiberwise_of_maps_to hl]
  apply Finset.sum_eq_zero
  intro t _
  have he :
      (∑ p ∈ s.filter (fun p => label p = t), mass p * (label p)^d) =
        lineMass s mass u v t * t^d := by
    unfold lineMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  exact he.trans (by rw [h,zero_mul])

/-- The moment conclusion for small binary images, with no cubic hypothesis. -/
theorem moments_through_seven_of_small_images (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0) :
    ∀ e f : Nat, e+f ≤ 7 → signedMoment (A ∪ B) (massDifference A B) e f = 0 := by
  have hlo := SevenDirections.MomentRank.lower_moments_zero_of_powers x y hd
    (A ∪ B) (massDifference A B)
    (fun i d _ => powers_of_lines (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) (hline i) d)
  obtain ⟨a,ha,terms,c,hterms,hcurve⟩ := common_cubic A B hA hlo
  exact SevenDirections.MomentRank.moments_through_seven_of_lines_and_cubic
    x y hd (A ∪ B) (massDifference A B) hline a ha terms c hterms hcurve

/-- A separator of degree at most seven rules out a nonshared point
    under the seven equal projections. -/
theorem no_separator_for_small_images (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (p : Point) (hpA : p ∈ A) (hpB : p ∉ B)
    (terms : Finset Exponent) (c : Exponent → ℚ)
    (hterms : ∀ t ∈ terms, degree t ≤ 7)
    (hp : evaluateMonomials terms c p = 1)
    (hrest : ∀ q ∈ A ∪ B, q ≠ p → evaluateMonomials terms c q = 0) : False := by
  have hm := moments_through_seven_of_small_images x y hd A B hA hline
  exact SevenDirections.MomentRank.no_degree_seven_separator (A ∪ B)
    (massDifference A B) hm p (Finset.mem_union_left B hpA)
    (by simp [massDifference, hpA, hpB]) terms c hterms hp hrest

/-- Every point in the image can be isolated by a polynomial of degree at most three. -/
def HasCubicInterpolation (A : Finset Point) : Prop :=
  ∀ p ∈ A, ∃ c : Exponent → ℚ, ∀ q ∈ A,
    evaluateMonomials (allTerms 3) c q = if q = p then 1 else 0

private theorem interpolation_sum (A : Finset Point) (p : Point) (hp : p ∈ A)
    (c : Exponent → ℚ) (hc : ∀ q ∈ A,
      evaluateMonomials (allTerms 3) c q = if q = p then 1 else 0)
    (g : Point → ℚ) :
    (∑ q ∈ A, evaluateMonomials (allTerms 3) c q * g q) = g p := by
  rw [Finset.sum_eq_single p]
  · simp [hc p hp]
  · intro q hq hqp
    simp [hc q hq,hqp]
  · simp [hp]

/-- If cubic interpolation is available on both images, the moments through
    degree seven determine the images uniquely. -/
theorem equal_of_cubic_interpolation (A B : Finset Point)
    (hA : HasCubicInterpolation A) (hB : HasCubicInterpolation B)
    (hm : ∀ e f : Nat, e+f ≤ 7 → signedMoment (A ∪ B) (massDifference A B) e f = 0) :
    A = B := by
  classical
  have subset (U V : Finset Point) (hU : HasCubicInterpolation U) (hV : HasCubicInterpolation V)
      (h : ∀ e f : Nat, e+f ≤ 7 → signedMoment (U ∪ V) (massDifference U V) e f = 0) :
      U ⊆ V := by
    intro p hp
    by_contra hpn
    obtain ⟨c,hc⟩ := hU p hp
    let E (a : Exponent → ℚ) (q : Point) := evaluateMonomials (allTerms 3) a q
    have moments (u v : Nat) (huv : u+v+6 ≤ 7) (a b : Exponent → ℚ) :
        (∑ q ∈ U, E a q * (E b q * q.1^u * q.2^v)) =
        (∑ q ∈ V, E b q * (E a q * q.1^u * q.2^v)) := by
      let f (q : Point) := E a q * E b q * q.1^u * q.2^v
      have hz : (∑ q ∈ U ∪ V, massDifference U V q * f q) = 0 := by
        have hm' := mass_product_zero (U ∪ V) (massDifference U V) 7 u v huv
          h (allTerms 3) a b (fun j hj => (mem_allTerms 3 j).mp hj)
        simpa only [f,E,mul_assoc] using hm'
      rw [mass_sum_difference] at hz
      have hsum := sub_eq_zero.mp hz
      calc
        _ = ∑ q ∈ U, f q := by
          apply Finset.sum_congr rfl
          intro q _
          dsimp [f]
          ring
        _ = ∑ q ∈ V, f q := hsum
        _ = _ := by
          apply Finset.sum_congr rfl
          intro q _
          dsimp [f]
          ring
    have hzero (q : Point) (hq : q ∈ V) : E c q = 0 := by
      obtain ⟨b,hb⟩ := hV q hq
      have key (u v : Nat) (huv : u+v+6 ≤ 7) :
          E b p * p.1^u * p.2^v = E c q * q.1^u * q.2^v := by
        have hh := moments u v huv c b
        rw [interpolation_sum U p hp c hc, interpolation_sum V q hq b hb] at hh
        exact hh
      have h0 : E b p = E c q := by simpa using key 0 0 (by decide)
      have h1 : E c q * (p.1-q.1) = 0 := by
        have hh := key 1 0 (by decide)
        simp only [h0, pow_one, pow_zero, mul_one] at hh
        linear_combination hh
      have h2 : E c q * (p.2-q.2) = 0 := by
        have hh := key 0 1 (by decide)
        simp only [h0, pow_one, pow_zero, mul_one] at hh
        linear_combination hh
      by_contra hz
      have hx := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hz)
      have hy := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hz)
      exact hpn ((Prod.ext hx hy).symm ▸ hq)
    have hs := moments 0 0 (by decide) c c
    rw [interpolation_sum U p hp c hc] at hs
    have hz : (∑ q ∈ V, E c q * (E c q * q.1^0 * q.2^0)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      simp [hzero q hq]
    rw [hz] at hs
    have hh : E c p = 1 := by simpa using hc p hp
    simp [hh] at hs
  apply Finset.Subset.antisymm
  · exact subset A B hA hB hm
  · apply subset B A hB hA
    intro e f hef
    have h₁ := hm e f hef
    unfold signedMoment at h₁ ⊢
    let eval (p : Point) := p.1^e*p.2^f
    have h₂ := mass_sum_difference A B eval
    have h₃ := mass_sum_difference B A eval
    simp only [eval, ← mul_assoc] at h₂ h₃
    rw [h₃]
    rw [h₂, sub_eq_zero] at h₁
    exact sub_eq_zero.mpr h₁.symm

#print axioms common_cubic
#print axioms moments_through_seven_of_small_images
#print axioms no_separator_for_small_images
#print axioms equal_of_cubic_interpolation

end

end SevenDirections.CommonCubic
