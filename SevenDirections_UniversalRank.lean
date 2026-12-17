import Mathlib
import SevenDirections_Mod11Normalization
import SevenDirections_Mod11CoefficientLift

/-!
Full column rank for the direction polynomial of seven rational lattice directions.
Use Lean 4.19.0 with Mathlib v4.19.0 and compile SevenDirections_Mod11Normalization
and SevenDirections_Mod11CoefficientLift before this file.
-/
namespace SevenDirections.Mod11Projective

open SevenDirections.Mod11 (Configuration Direction Balanced classSize inFiniteClass inInfinityClass
  normalizedRoots multiplicitiesAtMostThree)
open SevenDirections.Mod11CoefficientLift (Point F reducedRoot)
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def detPair {R : Type*} [CommRing R] (p q : R × R) : R :=
  p.1*q.2 - q.1*p.2

def residue (p : Point) : F × F := (p.1, p.2)
def point (p : Direction) : Point := (p.x, p.y)

private theorem castInt_zero (x : ℤ) : (x : F) = 0 ↔ x % 11 = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
  rfl

theorem residue_nonzero (p : Direction) :
    (residue (point p)).1 ≠ 0 ∨ (residue (point p)).2 ≠ 0 := by
  rcases p.primitive with h | h
  · exact .inl (fun z => h ((castInt_zero _).mp z))
  · exact .inr (fun z => h ((castInt_zero _).mp z))

def rootF (p : F × F) : Nat := if p.2 = 0 then 11 else (p.1 / p.2).val

theorem rootF_lt (p : F × F) : rootF p < 12 := by
  unfold rootF
  split
  · decide
  · have := ZMod.val_lt (p.1 / p.2)
    omega

private theorem finite_root_val (p : F × F) (h : p.2 ≠ 0) :
    rootF p < 11 := by
  simpa [rootF, h] using ZMod.val_lt (p.1 / p.2)

theorem rootF_eq_iff_det_zero (p q : F × F)
    (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) :
    rootF p = rootF q ↔ detPair p q = 0 := by
  by_cases hpy : p.2 = 0 <;> by_cases hqy : q.2 = 0
  · simp [rootF, detPair, hpy, hqy]
  · have hpx : p.1 ≠ 0 := hp.resolve_right (fun h => h hpy)
    have hn : rootF p ≠ rootF q := by
      rw [show rootF p = 11 by simp [rootF, hpy]]
      have := finite_root_val q hqy
      omega
    simp [hn, detPair, hpy, hpx, hqy]
  · have hqx : q.1 ≠ 0 := hq.resolve_right (fun h => h hqy)
    have hn : rootF p ≠ rootF q := by
      rw [show rootF q = 11 by simp [rootF, hqy]]
      exact Nat.ne_of_lt (finite_root_val p hpy)
    simp [hn, detPair, hqy, hqx, hpy]
  · simp only [rootF, hpy, hqy, if_false]
    rw [(ZMod.val_injective 11).eq_iff, div_eq_div_iff hpy hqy, detPair, sub_eq_zero]

/-- Take three pairwise different projective points to 0, 1 and infinity. -/
def tripleMap {R : Type*} [CommRing R] (a b c z : R × R) : R × R :=
  (detPair z a * detPair b c, detPair z c * detPair b a)

theorem tripleMap_det {R : Type*} [CommRing R] (a b c p q : R × R) :
    detPair (tripleMap a b c p) (tripleMap a b c q) =
      (detPair a c * detPair b c * detPair b a) * detPair p q := by
  simp only [tripleMap, detPair]
  ring

theorem residue_tripleMap (a b c z : Point) :
    residue (tripleMap a b c z) = tripleMap (residue a) (residue b) (residue c) (residue z) := by
  simp [residue, tripleMap, detPair]

private theorem tripleMap_ne_zero (a b c z : F × F)
    (hd : detPair a c * detPair b c * detPair b a ≠ 0)
    (hz : z.1 ≠ 0 ∨ z.2 ≠ 0) :
    (tripleMap a b c z).1 ≠ 0 ∨ (tripleMap a b c z).2 ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : F × F, detPair z w ≠ 0 := by
    rcases hz with hz | hz
    · exact ⟨(0,1), by simpa [detPair]⟩
    · exact ⟨(1,0), by simpa [detPair]⟩
  have h := mul_ne_zero hd hw
  rw [← tripleMap_det] at h
  by_contra hn
  push_neg at hn
  simp [detPair, hn.1, hn.2] at h

theorem tripleMap_roots (a b c : F × F)
    (hac : detPair a c ≠ 0) (hbc : detPair b c ≠ 0) (hba : detPair b a ≠ 0) :
    rootF (tripleMap a b c a) = 0 ∧
    rootF (tripleMap a b c b) = 1 ∧
    rootF (tripleMap a b c c) = 11 := by
  have h₁ : detPair a c * detPair b a ≠ 0 := mul_ne_zero hac hba
  have h₂ : detPair b c * detPair b a ≠ 0 := mul_ne_zero hbc hba
  have hx : detPair b a * detPair b c = detPair b c * detPair b a := mul_comm ..
  have self (z : F × F) : detPair z z = 0 := by simp [detPair]
  constructor
  · simp [rootF, tripleMap, h₁, self]
  · constructor
    · simp [rootF, tripleMap, h₂, hx]
      decide
    · simp [rootF, tripleMap, self]

theorem tripleMap_preserves_root_equality (a b c p q : F × F)
    (hd : detPair a c * detPair b c * detPair b a ≠ 0)
    (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0) :
    rootF (tripleMap a b c p) = rootF (tripleMap a b c q) ↔ rootF p = rootF q := by
  rw [rootF_eq_iff_det_zero _ _ (tripleMap_ne_zero _ _ _ _ hd hp)
    (tripleMap_ne_zero _ _ _ _ hd hq), tripleMap_det, rootF_eq_iff_det_zero _ _ hp hq]
  simp [hd]


private theorem root_finite_iff (p : Direction) (r : Nat) (hr : r < 11) :
    rootF (residue (point p)) = r ↔ inFiniteClass (r : ℤ) p = true := by
  change rootF ((p.x : F), (p.y : F)) = r ↔ _
  constructor
  · intro h
    have hy : (p.y : F) ≠ 0 := by
      intro hy
      simp [rootF, hy] at h
      omega
    have he : (((p.x : F) / (p.y : F)).val) = r := by simpa [rootF, hy] using h
    have hc : (p.x : F) / (p.y : F) = (r : F) := by
      rw [← ZMod.natCast_zmod_val ((p.x : F) / (p.y : F)), he]
    have hm : (p.x : F) = (r : F) * p.y := (div_eq_iff hy).mp hc
    have hz : ((p.x - (r : ℤ) * p.y : ℤ) : F) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hm
    simpa [inFiniteClass, SevenDirections.Mod11.centered] using (castInt_zero _).mp hz
  · intro h
    have hi : SevenDirections.Mod11.centered (r : ℤ) p % 11 = 0 := by
      simpa [inFiniteClass] using h
    have hy : (p.y : F) ≠ 0 := fun h =>
      SevenDirections.Mod11.finite_implies_y_unit _ _ hi ((castInt_zero _).mp h)
    have hz : ((p.x - (r : ℤ) * p.y : ℤ) : F) = 0 :=
      (castInt_zero _).mpr hi
    push_cast at hz
    have hm : (p.x : F) / (p.y : F) = (r : F) := (div_eq_iff hy).mpr (sub_eq_zero.mp hz)
    simp [rootF, hy, hm, ZMod.val_natCast_of_lt hr]

private theorem root_infinity_iff (p : Direction) :
    rootF (residue (point p)) = 11 ↔ inInfinityClass p = true := by
  change rootF ((p.x : F), (p.y : F)) = 11 ↔ _
  by_cases hy : (p.y : F) = 0
  · simp [rootF, hy, inInfinityClass, (castInt_zero _).mp hy]
  · have hn := Nat.ne_of_lt (finite_root_val ((p.x : F), (p.y : F)) hy)
    have hz : p.y % 11 ≠ 0 := fun h => hy ((castInt_zero _).mpr h)
    simp [hn, inInfinityClass, hz, Int.dvd_iff_emod_eq_zero]

def rootsOf (p : Configuration) : List Nat :=
  (List.finRange 7).map fun i => rootF (residue (point (p i)))

private theorem length_roots (p : Configuration) : (rootsOf p).length = 7 := by
  simp [rootsOf]

private theorem count_roots (p : Configuration) (h : Balanced p) (r : Nat) :
    (rootsOf p).count r ≤ 3 := by
  rw [rootsOf, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  by_cases hr : r < 11
  · have hh := h.2 (r : ℤ)
    unfold classSize at hh
    convert hh using 3
    funext i
    apply Bool.eq_iff_iff.mpr
    simpa using root_finite_iff (p i) r hr
  · by_cases he : r = 11
    · subst r
      have hh := h.1
      unfold classSize at hh
      convert hh using 3
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa using root_infinity_iff (p i)
    · have hfilter : ((List.finRange 7).filter
          (fun i => rootF (residue (point (p i))) == r)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro i _
        have hz := rootF_lt (residue (point (p i)))
        simp only [beq_iff_eq, Bool.not_eq_true]
        omega
      change ((List.finRange 7).filter (fun i => rootF (residue (point (p i))) == r)).length ≤ 3
      rw [hfilter]
      decide

private theorem length_of_two_values (l : List Nat) (a b : Nat) (hab : a ≠ b)
    (h : ∀ x ∈ l, x = a ∨ x = b) : l.length = l.count a + l.count b := by
  induction l with
  | nil => simp
  | cons x tail ih =>
    have htail := ih (fun x hx => h x (by simp [hx]))
    rcases h x (by simp) with rfl | rfl
    · simp [hab, htail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [Ne.symm hab, htail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem three_roots (p : Configuration) (h : Balanced p) :
    ∃ a ∈ rootsOf p, ∃ b ∈ rootsOf p, ∃ c ∈ rootsOf p,
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hlen := length_roots p
  have hc := count_roots p h
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := rootsOf p) (by omega)
  have hb : ∃ b ∈ rootsOf p, b ≠ a := by
    by_contra hn
    have hall : ∀ x ∈ rootsOf p, x = a ∨ x = a+1 := by
      intro x hx
      by_cases he : x = a
      · exact .inl he
      · exact False.elim (hn ⟨x, hx, he⟩)
    have hsize := length_of_two_values (rootsOf p) a (a+1) (by omega) hall
    have h₁ := hc a
    have h₂ := hc (a+1)
    omega
  obtain ⟨b, hb, hba⟩ := hb
  have hc' : ∃ c ∈ rootsOf p, c ≠ a ∧ c ≠ b := by
    by_contra hn
    have hall : ∀ x ∈ rootsOf p, x = a ∨ x = b := by
      intro x hx
      by_cases hea : x = a
      · exact .inl hea
      · by_cases heb : x = b
        · exact .inr heb
        · exact False.elim (hn ⟨x, hx, hea, heb⟩)
    have hsize := length_of_two_values (rootsOf p) a b (Ne.symm hba) hall
    have h₁ := hc a
    have h₂ := hc b
    omega
  obtain ⟨c, hc', hca, hcb⟩ := hc'
  exact ⟨a, ha, b, hb, c, hc', Ne.symm hba, Ne.symm hca, Ne.symm hcb⟩

/-- A balanced set admits three source points for an invertible projective
    change modulo 11. The change is implemented with integer coordinates. -/
theorem exists_triple (p : Configuration) (h : Balanced p) :
    ∃ i j k : Fin 7,
      detPair (residue (point (p i))) (residue (point (p k))) ≠ 0 ∧
      detPair (residue (point (p j))) (residue (point (p k))) ≠ 0 ∧
      detPair (residue (point (p j))) (residue (point (p i))) ≠ 0 := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := three_roots p h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨i,j,k,
    fun hz => hac ((rootF_eq_iff_det_zero _ _ (residue_nonzero _) (residue_nonzero _)).mpr hz),
    fun hz => hbc ((rootF_eq_iff_det_zero _ _ (residue_nonzero _) (residue_nonzero _)).mpr hz),
    fun hz => Ne.symm hab ((rootF_eq_iff_det_zero _ _ (residue_nonzero _) (residue_nonzero _)).mpr hz)⟩


private theorem normalize_list (l : List Nat) (hlen : l.length = 7)
    (h0 : 0 ∈ l) (h1 : 1 ∈ l) (h11 : 11 ∈ l)
    (hlt : ∀ r ∈ l, r < 12) (hc : ∀ r, l.count r ≤ 3) :
    ∃ a b c d, l.Perm (normalizedRoots a b c d) ∧
      a < 12 ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < 12 ∧
      multiplicitiesAtMostThree (normalizedRoots a b c d) = true := by
  let l0 := l.erase 0
  have h1' : 1 ∈ l0 := (List.mem_erase_of_ne (by decide : (1 : Nat) ≠ 0)).mpr h1
  have h11' : 11 ∈ l0 := (List.mem_erase_of_ne (by decide : (11 : Nat) ≠ 0)).mpr h11
  let l1 := l0.erase 1
  have h11'' : 11 ∈ l1 := (List.mem_erase_of_ne (by decide : (11 : Nat) ≠ 1)).mpr h11'
  let tail := l1.erase 11
  let sorted := tail.mergeSort (fun a b => decide (a ≤ b))
  have he : l.Perm (0 :: 1 :: 11 :: sorted) :=
    (List.perm_cons_erase h0).trans ((List.perm_cons_erase h1').cons 0 |>.trans
      (((List.perm_cons_erase h11'').trans
        ((List.mergeSort_perm tail (fun a b => decide (a ≤ b))).symm.cons 11)).cons 1 |>.cons 0))
  have hs : sorted.length = 4 := by
    have h := he.length_eq
    simp only [List.length_cons] at h
    omega
  have hsorted : sorted.Pairwise (fun a b => a ≤ b) := by
    simpa only [decide_eq_true_eq] using List.sorted_mergeSort
      (le := fun a b : Nat => decide (a ≤ b))
      (fun a b c h₁ h₂ => by simp_all; omega)
      (fun a b => by simp; omega) tail
  obtain ⟨a,b,c,d,heq⟩ : ∃ a b c d, sorted = [a,b,c,d] := by
    generalize h : sorted = xs at hs ⊢
    cases xs with
    | nil => simp at hs
    | cons a xs =>
      cases xs with
      | nil => simp at hs
      | cons b xs =>
        cases xs with
        | nil => simp at hs
        | cons c xs =>
          cases xs with
          | nil => simp at hs
          | cons d xs =>
            cases xs with
            | nil => exact ⟨a,b,c,d,rfl⟩
            | cons e xs => simp at hs
  rw [heq] at he hsorted
  have hs' : a ≤ b ∧ b ≤ c ∧ c ≤ d := by
    simpa using ⟨(List.pairwise_cons.mp hsorted).1 b (by simp),
      (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 d (by simp)⟩
  have he' : l.Perm (normalizedRoots a b c d) := he
  refine ⟨a,b,c,d,he', hlt _ (he'.mem_iff.mpr (by simp [normalizedRoots])),
    hs'.1, hs'.2.1, hs'.2.2, hlt _ (he'.mem_iff.mpr (by simp [normalizedRoots])), ?_⟩
  apply List.all_eq_true.mpr
  intro r _
  simp only [decide_eq_true_eq]
  rw [← he'.count_eq r]
  exact hc r

/-- Apply the finite-field certificate after normalizing a balanced configuration. -/
theorem balanced_triple_rank (p : Configuration) (hb : Balanced p) :
    ∃ i j k : Fin 7,
      detPair (residue (point (p i))) (residue (point (p k))) *
      detPair (residue (point (p j))) (residue (point (p k))) *
      detPair (residue (point (p j))) (residue (point (p i))) ≠ 0 ∧
      SevenDirections.RankTransport.FullRank
        (SevenDirections.RankTransport.rationalWeights
          (SevenDirections.Mod11CoefficientLift.rawCoefficients
            (List.ofFn fun t => tripleMap (point (p i)) (point (p j)) (point (p k)) (point (p t))))) := by
  obtain ⟨i,j,k,hac,hbc,hba⟩ := exists_triple p hb
  refine ⟨i,j,k,mul_ne_zero (mul_ne_zero hac hbc) hba,?_⟩
  let A := point (p i)
  let B := point (p j)
  let C := point (p k)
  let f := fun t => tripleMap A B C (point (p t))
  let roots := List.ofFn (reducedRoot ∘ f)
  have hr (t : Fin 7) :
      reducedRoot (f t) = rootF (tripleMap (residue A) (residue B) (residue C)
        (residue (point (p t)))) := by
    change rootF (residue (f t)) = _
    rw [show f t = tripleMap A B C (point (p t)) by rfl, residue_tripleMap]
  have hd := mul_ne_zero (mul_ne_zero hac hbc) hba
  have same (s t : Fin 7) :
      reducedRoot (f s) = reducedRoot (f t) ↔
        rootF (residue (point (p s))) = rootF (residue (point (p t))) := by
    rw [hr, hr]
    exact tripleMap_preserves_root_equality _ _ _ _ _ hd (residue_nonzero _) (residue_nonzero _)
  obtain ⟨h0,h1,h11⟩ := tripleMap_roots (residue A) (residue B) (residue C) hac hbc hba
  have hb0 : 0 ∈ roots := List.mem_ofFn.mpr ⟨i, (hr i).trans h0⟩
  have hb1 : 1 ∈ roots := List.mem_ofFn.mpr ⟨j, (hr j).trans h1⟩
  have hb11 : 11 ∈ roots := List.mem_ofFn.mpr ⟨k, (hr k).trans h11⟩
  have hl : ∀ r ∈ roots, r < 12 := by
    intro r h
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp h
    change reducedRoot (f t) < 12
    rw [hr]
    exact rootF_lt _
  have hc : ∀ r, roots.count r ≤ 3 := by
    intro r
    by_cases hm : r ∈ roots
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hm
      have he : roots.count (reducedRoot (f s)) =
          (rootsOf p).count (rootF (residue (point (p s)))) := by
        unfold roots rootsOf
        rw [List.ofFn_eq_map, List.count_eq_countP, List.count_eq_countP,
          List.countP_map, List.countP_map]
        congr 1
        funext t
        apply Bool.eq_iff_iff.mpr
        simpa [Function.comp_def] using same t s
      simpa [Function.comp_def, he] using count_roots p hb (rootF (residue (point (p s))))
    · simp [List.count_eq_zero_of_not_mem hm]
  obtain ⟨a,b,c,d,hperm,ha,hab,hbc,hcd,hd',hm⟩ :=
    normalize_list roots (by simp [roots]) hb0 hb1 hb11 hl hc
  apply SevenDirections.Mod11CoefficientLift.normalized_integer_rank (List.ofFn f)
  · intro z hz
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hz
    change (residue (f t)).1 ≠ 0 ∨ (residue (f t)).2 ≠ 0
    change (residue (tripleMap A B C (point (p t)))).1 ≠ 0 ∨
      (residue (tripleMap A B C (point (p t)))).2 ≠ 0
    rw [residue_tripleMap]
    exact tripleMap_ne_zero _ _ _ _ hd (residue_nonzero _)
  · simpa [roots, List.map_ofFn] using hperm
  · exact ha
  · exact hab
  · exact hbc
  · exact hcd
  · exact hd'
  · exact hm

end SevenDirections.Mod11Projective

/-! Transport the rank from the normalized configuration to the original directions. -/
namespace SevenDirections.UniversalRank

noncomputable section

open Polynomial
open scoped BigOperators
open SevenDirections.Mod11 (Configuration Direction Distinct Reaches balance_integer_coordinates
  swap zoom zoomScale)
open SevenDirections.Mod11Projective (detPair point residue tripleMap balanced_triple_rank)
open SevenDirections.Mod11CoefficientLift (Point rawFactor rawPolynomial rawCoefficients)
open SevenDirections.RankTransport (FullRank rationalWeights homogeneous shear stretch flip
  homogeneous_shear homogeneous_stretch homogeneous_flip fullRank_shear fullRank_stretch
  fullRank_flip fullRank_scale)

private def univar (h : Fin 8 → ℚ) (u : ℚ) : Polynomial ℚ :=
  ∑ i : Fin 8, C ((Nat.choose 7 i.val : ℚ) * h i * u ^ (7-i.val)) * X ^ i.val

private theorem univar_eval (h : Fin 8 → ℚ) (u v : ℚ) :
    (univar h u).eval v = homogeneous h u v := by
  simp only [univar, homogeneous, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]

private theorem univar_coeff (h : Fin 8 → ℚ) (i : Fin 8) :
    (univar h 1).coeff i.val = (Nat.choose 7 i.val : ℚ) * h i := by
  simp only [univar, finset_sum_coeff, coeff_C_mul, coeff_X_pow, one_pow, mul_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have he : i.val ≠ j.val := fun he => hj (Fin.ext he.symm)
    simp [he]
  · simp

private theorem choose_ne (i : Fin 8) : (Nat.choose 7 i.val : ℚ) ≠ 0 := by
  fin_cases i <;> decide

private theorem homogeneous_inj {h g : Fin 8 → ℚ}
    (he : ∀ u v, homogeneous h u v = homogeneous g u v) : h = g := by
  have hu : univar h 1 = univar g 1 := Polynomial.funext (fun v => by
    rw [univar_eval, univar_eval, he])
  funext i
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff i.val) hu
  simp only [univar_coeff] at hc
  exact mul_left_cancel₀ (choose_ne i) hc

private theorem raw_degree (ps : List Point) : (rawPolynomial ps).natDegree ≤ ps.length := by
  induction ps with
  | nil => simp [rawPolynomial]
  | cons p ps ih =>
    rw [rawPolynomial]
    have hp : (rawFactor p).natDegree ≤ 1 := by
      unfold rawFactor
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by
        simpa using natDegree_C_mul_X_pow_le p.1 1))
    simpa [Nat.add_comm] using natDegree_mul_le_of_le hp ih

private theorem univar_raw (ps : List Point) (hlen : ps.length = 7) :
    univar (rationalWeights (rawCoefficients ps)) 1 =
      (rawPolynomial ps).map (Int.castRingHom ℚ) := by
  ext n
  by_cases hn : n < 8
  · let j : Fin 8 := ⟨n, hn⟩
    change (univar (rationalWeights (rawCoefficients ps)) 1).coeff j.val = _
    rw [univar_coeff, Polynomial.coeff_map]
    simp only [rationalWeights, rawCoefficients]
    field_simp [choose_ne j]
    rfl
  · have hd : ((rawPolynomial ps).map (Int.castRingHom ℚ)).natDegree ≤ 7 :=
      (natDegree_map_le).trans (hlen ▸ raw_degree ps)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : ((rawPolynomial ps).map (Int.castRingHom ℚ)).natDegree < n)]
    simp only [univar, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    apply Finset.sum_eq_zero
    intro j _
    have hj : n ≠ j.val := by have := j.isLt; omega
    simp [hj]

private def productEval (ps : List Point) (u v : ℚ) : ℚ :=
  (ps.map fun p => (p.2 : ℚ)*u - (p.1 : ℚ)*v).prod

private theorem raw_eval (ps : List Point) (v : ℚ) :
    ((rawPolynomial ps).map (Int.castRingHom ℚ)).eval v = productEval ps 1 v := by
  induction ps with
  | nil => simp [rawPolynomial, productEval]
  | cons p ps ih =>
    rw [rawPolynomial, Polynomial.map_mul, eval_mul, ih]
    simp [rawFactor, productEval]

private theorem homogeneous_factor_u (h : Fin 8 → ℚ) (u v : ℚ) (hu : u ≠ 0) :
    homogeneous h u v = u ^ 7 * homogeneous h 1 (v/u) := by
  simp only [homogeneous, one_pow, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ 7 := by have := i.isLt; omega
  have he : u ^ (7-i.val) * v ^ i.val = u ^ 7 * (v/u)^i.val := by
    rw [div_pow, ← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ hu)).2
    calc
      _ = (u ^ (7-i.val) * u ^ i.val) * v ^ i.val := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi]
  calc
    _ = ((Nat.choose 7 i.val : ℚ) * h i) * (u ^ (7-i.val) * v ^ i.val) := by ring
    _ = _ := by rw [he]; ring

private theorem product_factor_u (ps : List Point) (u v : ℚ) (hu : u ≠ 0) :
    productEval ps u v = u ^ ps.length * productEval ps 1 (v/u) := by
  induction ps with
  | nil => simp [productEval]
  | cons p ps ih =>
    have he : (p.2 : ℚ)*u - (p.1 : ℚ)*v =
        u * ((p.2 : ℚ)*1 - (p.1 : ℚ)*(v/u)) := by field_simp [hu]
    simp only [productEval, List.map_cons, List.prod_cons, List.length_cons, pow_succ] at ih ⊢
    rw [he, ih]
    ring

private def inU (h : Fin 8 → ℚ) (v : ℚ) : Polynomial ℚ :=
  ∑ i : Fin 8, C ((Nat.choose 7 i.val : ℚ) * h i * v ^ i.val) * X ^ (7-i.val)

private theorem inU_eval (h : Fin 8 → ℚ) (u v : ℚ) :
    (inU h v).eval u = homogeneous h u v := by
  unfold inU homogeneous
  simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  apply Finset.sum_congr rfl
  intro i _
  ring

private def productInU (ps : List Point) (v : ℚ) : Polynomial ℚ :=
  (ps.map fun p => C (p.2 : ℚ) * X - C ((p.1 : ℚ)*v)).prod

private theorem productInU_eval (ps : List Point) (u v : ℚ) :
    (productInU ps v).eval u = productEval ps u v := by
  induction ps with
  | nil => simp [productInU, productEval]
  | cons p ps ih =>
    change ((C (p.2 : ℚ)*X - C ((p.1 : ℚ)*v)) * productInU ps v).eval u = _
    rw [eval_mul, ih]
    simp [productEval]

private theorem raw_homogeneous (ps : List Point) (hlen : ps.length = 7) (u v : ℚ) :
    homogeneous (rationalWeights (rawCoefficients ps)) u v = productEval ps u v := by
  let h := rationalWeights (rawCoefficients ps)
  have hnonzero (u : ℚ) (hu : u ≠ 0) : homogeneous h u v = productEval ps u v := by
    rw [homogeneous_factor_u _ _ _ hu, product_factor_u _ _ _ hu, hlen, ← univar_eval,
      univar_raw ps hlen, raw_eval]
  have hpoly : inU h v = productInU ps v := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.infinite_univ (α := ℚ)).diff (Set.finite_singleton 0)).mono
    intro x hx
    rw [Set.mem_setOf, inU_eval, productInU_eval]
    exact hnonzero x hx.2
  rw [← inU_eval, hpoly, productInU_eval]


private def lower (s : ℚ) (h : Fin 8 → ℚ) : Fin 8 → ℚ :=
  flip (shear s (flip h))

private def stretchFirst (s : ℚ) (h : Fin 8 → ℚ) : Fin 8 → ℚ :=
  flip (stretch s (flip h))

private theorem rank_subst_pivot (a b c d : ℚ) {h g : Fin 8 → ℚ}
    (hd : d ≠ 0) (hdet : a*d-b*c ≠ 0)
    (he : ∀ u v, homogeneous g u v = homogeneous h (a*u+b*v) (c*u+d*v)) :
    FullRank g ↔ FullRank h := by
  let t := (a*d-b*c)/d
  have ht : t ≠ 0 := div_ne_zero hdet hd
  let g' := lower (c/d) (stretch d (stretchFirst t (shear (b/d) h)))
  have hg : g = g' := by
    apply homogeneous_inj
    intro u v
    rw [he]
    simp only [g', lower, stretchFirst, homogeneous_flip, homogeneous_shear, homogeneous_stretch]
    have h₁ : t*u+(b/d)*(d*(v+(c/d)*u)) = a*u+b*v := by
      dsimp only [t]
      field_simp [hd]
      ring
    have h₂ : d*(v+(c/d)*u) = c*u+d*v := by field_simp [hd]; ring
    rw [h₁, h₂]
  rw [hg]
  simp only [g', lower, stretchFirst, fullRank_flip, fullRank_stretch hd,
    fullRank_stretch ht, fullRank_shear]

private theorem rank_subst (a b c d : ℚ) {h g : Fin 8 → ℚ}
    (hdet : a*d-b*c ≠ 0)
    (he : ∀ u v, homogeneous g u v = homogeneous h (a*u+b*v) (c*u+d*v)) :
    FullRank g ↔ FullRank h := by
  by_cases hd : d = 0
  · have hc : c ≠ 0 := by
      intro hc
      apply hdet
      simp [hc, hd]
    have hdet' : b*c-a*d ≠ 0 := by
      intro hz
      exact hdet (by linarith only [hz])
    have he' (u v : ℚ) : homogeneous (flip g) u v =
        homogeneous h (b*u+a*v) (d*u+c*v) := by
      rw [homogeneous_flip, he, add_comm (a*v), add_comm (c*v)]
    exact (fullRank_flip g).symm.trans (rank_subst_pivot b a d c hc hdet' he')
  · exact rank_subst_pivot a b c d hd hdet he

def weights (p : Fin 7 → Point) : Fin 8 → ℚ :=
  rationalWeights (rawCoefficients (List.ofFn p))

theorem weights_eval (p : Fin 7 → Point) (u v : ℚ) :
    homogeneous (weights p) u v = ∏ i, (((p i).2 : ℚ)*u - ((p i).1 : ℚ)*v) := by
  rw [weights, raw_homogeneous _ (by simp)]
  simp only [productEval, List.map_ofFn, List.prod_ofFn, Function.comp_def]

private theorem rank_transform (p q : Fin 7 → Point) (a b c d : ℤ)
    (hd : a*d-b*c ≠ 0) (k : Fin 7 → ℤ) (hk : ∀ i, k i ≠ 0)
    (hx : ∀ i, k i * (q i).1 = a*(p i).1+b*(p i).2)
    (hy : ∀ i, k i * (q i).2 = c*(p i).1+d*(p i).2) :
    FullRank (weights q) ↔ FullRank (weights p) := by
  let scale : ℚ := ∏ i, (k i : ℚ)
  have hscale : scale ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast hk i
  have hdet : ((d : ℚ)*a - (- (b : ℚ))*(-(c : ℚ))) ≠ 0 := by
    intro hz
    apply hd
    exact_mod_cast (show (a : ℚ)*d-b*c = 0 by linarith only [hz])
  have he (u v : ℚ) : homogeneous (fun i => scale * weights q i) u v =
      homogeneous (weights p) ((d : ℚ)*u-(b : ℚ)*v) ((a : ℚ)*v-(c : ℚ)*u) := by
    have hl : homogeneous (fun i => scale * weights q i) u v =
        scale * homogeneous (weights q) u v := by
      unfold homogeneous
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hl, weights_eval, weights_eval]
    dsimp only [scale]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hxi : (k i : ℚ)*(q i).1 = (a : ℚ)*(p i).1+(b : ℚ)*(p i).2 := by exact_mod_cast hx i
    have hyi : (k i : ℚ)*(q i).2 = (c : ℚ)*(p i).1+(d : ℚ)*(p i).2 := by exact_mod_cast hy i
    calc
      _ = ((k i : ℚ)*(q i).2)*u - ((k i : ℚ)*(q i).1)*v := by ring
      _ = _ := by rw [hxi, hyi]; ring
  have he' (u v : ℚ) : homogeneous (fun i => scale * weights q i) u v =
      homogeneous (weights p) ((d : ℚ)*u+(-(b : ℚ))*v) ((-(c : ℚ))*u+(a : ℚ)*v) := by
    simpa [sub_eq_add_neg, neg_mul, add_comm] using he u v
  exact (fullRank_scale hscale (weights q)).symm.trans
    (rank_subst (d : ℚ) (- (b : ℚ)) (- (c : ℚ)) (a : ℚ) hdet he')


private theorem rank_swap (p : Configuration) :
    FullRank (weights (point ∘ swap ∘ p)) ↔ FullRank (weights (point ∘ p)) := by
  apply rank_transform (point ∘ p) (point ∘ swap ∘ p) 0 1 1 0 (by decide) (fun _ => 1)
  · intro _
    decide
  · intro i
    simp [point, swap]
  · intro i
    simp [point, swap]

private theorem rank_zoom (p : Configuration) (r : ℤ) :
    FullRank (weights (point ∘ zoom r ∘ p)) ↔ FullRank (weights (point ∘ p)) := by
  apply rank_transform (point ∘ p) (point ∘ zoom r ∘ p) 1 (-r) 0 11 (by simp)
    (fun i => zoomScale r (p i))
  · intro i
    by_cases h : SevenDirections.Mod11.centered r (p i) % 11 = 0 <;> simp [zoomScale, h]
  · intro i
    change zoomScale r (p i) * (zoom r (p i)).x = 1 * (p i).x + (-r) * (p i).y
    by_cases h : SevenDirections.Mod11.centered r (p i) % 11 = 0
    · simp only [zoomScale, zoom, h, if_true, dite_true]
      have he : 11 * (SevenDirections.Mod11.centered r (p i) / 11) =
          SevenDirections.Mod11.centered r (p i) := by
        have ht := Int.emod_add_ediv (SevenDirections.Mod11.centered r (p i)) 11
        omega
      rw [he]
      simp [SevenDirections.Mod11.centered, sub_eq_add_neg]
    · simp only [zoomScale, zoom, h, if_false, dite_false, one_mul]
      simp only [SevenDirections.Mod11.centered, neg_mul, sub_eq_add_neg]
  · intro i
    change zoomScale r (p i) * (zoom r (p i)).y = _
    by_cases h : SevenDirections.Mod11.centered r (p i) % 11 = 0 <;> simp [zoomScale, zoom, h, point]

private theorem rank_reaches {p q : Configuration} (hr : Reaches p q) :
    FullRank (weights (point ∘ q)) ↔ FullRank (weights (point ∘ p)) := by
  induction hr with
  | refl _ => rfl
  | @swapThen p _ h ih => exact ih.trans (rank_swap p)
  | @zoomThen p _ r h ih => exact ih.trans (rank_zoom p r)

private theorem rank_triple (p : Configuration) (A B C : Point)
    (hd : detPair (residue A) (residue C) * detPair (residue B) (residue C) *
      detPair (residue B) (residue A) ≠ 0) :
    FullRank (weights (fun i => tripleMap A B C (point (p i)))) ↔
      FullRank (weights (point ∘ p)) := by
  let a := A.2 * detPair B C
  let b := -A.1 * detPair B C
  let c := C.2 * detPair B A
  let d := -C.1 * detPair B A
  have hdet : a*d-b*c = detPair A C * detPair B C * detPair B A := by
    dsimp [a,b,c,d,detPair]
    ring
  have hne : a*d-b*c ≠ 0 := by
    intro hz
    rw [hdet] at hz
    apply hd
    have h := congrArg (fun t : ℤ => (t : SevenDirections.Mod11CoefficientLift.F)) hz
    simpa [residue, detPair] using h
  apply rank_transform (point ∘ p) (fun i => tripleMap A B C (point (p i)))
    a b c d hne (fun _ => 1)
  · intro _
    decide
  · intro i
    simp [a,b,point,tripleMap,detPair]
    ring
  · intro i
    simp [c,d,point,tripleMap,detPair]
    ring

/-- For seven pairwise distinct directions in integer homogeneous coordinates,
    the divided-coefficient Hankel matrix has independent rational columns.
    Integer homogeneous coordinates represent all rational directions. -/
theorem rank_four_of_seven_rational_directions (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) :
    FullRank (weights (fun i => (x i, y i))) := by
  obtain ⟨p,q,hp,hr,hb,_⟩ := balance_integer_coordinates x y hd
  obtain ⟨i,j,k,hdet,hfull⟩ := balanced_triple_rank q hb
  have hq : FullRank (weights (point ∘ q)) :=
    (rank_triple q (point (q i)) (point (q j)) (point (q k)) hdet).mp hfull
  have hpfull := (rank_reaches hr).mp hq
  choose m hm hmx hmy using hp
  apply (rank_transform (fun i => (x i,y i)) (point ∘ p) 1 0 0 1 (by decide)
    m hm ?_ ?_).mp hpfull
  · intro t
    simpa [point] using (hmx t).symm
  · intro t
    simpa [point] using (hmy t).symm

#print axioms rank_four_of_seven_rational_directions

end

end SevenDirections.UniversalRank

/-! Connect the universal direction rank theorem to signed point moments. -/
namespace SevenDirections.MomentRank

noncomputable section

open scoped BigOperators Matrix
open SevenDirections.RankTransport (hankel FullRank fullRank_scale homogeneous)
open SevenDirections.UniversalRank (weights rank_four_of_seven_rational_directions)

abbrev Point := ℚ × ℚ

def signedMoment (s : Finset Point) (mass : Point → ℚ) (a b : Nat) : ℚ :=
  ∑ p ∈ s, mass p * p.1 ^ a * p.2 ^ b

def lowerMomentsZero (s : Finset Point) (mass : Point → ℚ) : Prop :=
  ∀ a b : Nat, a+b ≤ 6 → signedMoment s mass a b = 0

def seventhWeights (s : Finset Point) (mass : Point → ℚ) (i : Fin 8) : ℚ :=
  signedMoment s mass (7-i.val) i.val

def cubicTop (a : Fin 4 → ℚ) (p : Point) : ℚ :=
  ∑ j : Fin 4, a j * p.1 ^ (3-j.val) * p.2 ^ j.val

def cubicLower (support : Finset (Nat × Nat)) (c : Nat × Nat → ℚ) (p : Point) : ℚ :=
  ∑ j ∈ support, c j * p.1 ^ j.1 * p.2 ^ j.2

private theorem shifted_term (s : Finset Point) (mass : Point → ℚ)
    (a b r t : Nat) (k : ℚ) :
    (∑ p ∈ s, (mass p * p.1 ^ a * p.2 ^ b) *
      (k * p.1 ^ r * p.2 ^ t)) = signedMoment s mass (a+r) (b+t) * k := by
  rw [signedMoment, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [pow_add]
  ring

/-- If the moments through degree six vanish, the leading part of any common
    cubic is in the kernel of the seventh-moment Hankel matrix. -/
theorem cubic_in_kernel (s : Finset Point) (mass : Point → ℚ)
    (hlo : lowerMomentsZero s mass) (a : Fin 4 → ℚ)
    (support : Finset (Nat × Nat)) (c : Nat × Nat → ℚ)
    (hsupport : ∀ j ∈ support, j.1+j.2 ≤ 2)
    (hcubic : ∀ p ∈ s, cubicTop a p + cubicLower support c p = 0) :
    (hankel (seventhWeights s mass)).mulVec a = 0 := by
  funext i
  let xm (p : Point) := mass p * p.1 ^ (4-i.val) * p.2 ^ i.val
  have hz : (∑ p ∈ s, xm p * (cubicTop a p + cubicLower support c p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hcubic p hp, mul_zero]
  have ht : (∑ p ∈ s, xm p * cubicTop a p) =
      (hankel (seventhWeights s mass)).mulVec a i := by
    simp only [xm, cubicTop, Finset.mul_sum, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [shifted_term]
    have hi := i.isLt
    have hj := j.isLt
    have he : (4-i.val)+(3-j.val) = 7-(i.val+j.val) := by omega
    simp only [he, hankel, seventhWeights]
  have hl : (∑ p ∈ s, xm p * cubicLower support c p) = 0 := by
    simp only [xm, cubicLower, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    rw [shifted_term, hlo, zero_mul]
    have hi := i.isLt
    have h := hsupport j hj
    omega
  simpa only [mul_add, Finset.sum_add_distrib, ht, hl, add_zero, Pi.zero_apply] using hz

/-- The universally full-rank matrix rules out a nonzero seventh-moment
    multiple of the direction product when a common cubic is present. -/
theorem scalar_zero_of_cubic (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (s : Finset Point) (mass : Point → ℚ)
    (hlo : lowerMomentsZero s mass) (a : Fin 4 → ℚ) (ha : a ≠ 0)
    (support : Finset (Nat × Nat)) (c : Nat × Nat → ℚ)
    (hsupport : ∀ j ∈ support, j.1+j.2 ≤ 2)
    (hcubic : ∀ p ∈ s, cubicTop a p + cubicLower support c p = 0)
    (k : ℚ)
    (hm : seventhWeights s mass = fun i => k * weights (fun j => (x j,y j)) i) :
    k = 0 := by
  by_contra hk
  have hf : FullRank (seventhWeights s mass) := by
    rw [hm]
    exact (fullRank_scale hk _).mpr (rank_four_of_seven_rational_directions x y hd)
  apply ha (hf _)
  rw [cubic_in_kernel s mass hlo a support c hsupport hcubic, Matrix.mulVec_zero]


open Polynomial

private def binary (h : Fin 8 → ℚ) : Polynomial ℚ :=
  ∑ i : Fin 8, C ((Nat.choose 7 i.val : ℚ) * h i) * X ^ i.val

private theorem binary_eval (h : Fin 8 → ℚ) (t : ℚ) :
    (binary h).eval t = homogeneous h 1 t := by
  simp only [binary, homogeneous, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X,
    one_pow, mul_one]

private theorem binary_coeff (h : Fin 8 → ℚ) (i : Fin 8) :
    (binary h).coeff i.val = (Nat.choose 7 i.val : ℚ) * h i := by
  simp only [binary, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have he : i.val ≠ j.val := fun he => hj (Fin.ext he.symm)
    simp [he]
  · simp

private theorem binom_ne (i : Fin 8) : (Nat.choose 7 i.val : ℚ) ≠ 0 := by
  fin_cases i <;> decide

private theorem binary_deg7 (h : Fin 8 → ℚ) : (binary h).natDegree ≤ 7 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [binary, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
  apply Finset.sum_eq_zero
  intro j _
  have he : n ≠ j.val := by have := j.isLt; omega
  simp [he]

private theorem binary_deg6 (h : Fin 8 → ℚ) (hz : h 7 = 0) :
    (binary h).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n = 7
  · subst n
    simpa [hz] using binary_coeff h (7 : Fin 8)
  · exact coeff_eq_zero_of_natDegree_lt (by have := binary_deg7 h; omega)

/-- A degree-seven homogeneous form vanishes on these projective directions. -/
def vanishesOn (x y : Fin 7 → ℤ) (h : Fin 8 → ℚ) : Prop :=
  ∀ i, homogeneous h (x i : ℚ) (y i : ℚ) = 0

private theorem homogeneous_scaling (h : Fin 8 → ℚ) (u v k : ℚ) :
    homogeneous h (k*u) (k*v) = k ^ 7 * homogeneous h u v := by
  simp only [homogeneous, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ 7 := by have := i.isLt; omega
  simp only [mul_pow]
  calc
    _ = (k ^ (7-i.val) * k ^ i.val) *
        ((Nat.choose 7 i.val : ℚ) * h i * u ^ (7-i.val) * v ^ i.val) := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi]

private theorem at_infinity (h : Fin 8 → ℚ) (v : ℚ) :
    homogeneous h 0 v = h 7 * v ^ 7 := by
  unfold homogeneous
  rw [Finset.sum_eq_single (7 : Fin 8)]
  · change (Nat.choose 7 7 : ℚ) * h 7 * 0 ^ (7-7) * v ^ 7 = _
    norm_num [Nat.choose]
  · intro j _ hj
    have hlt : j.val < 7 := by
      have he : j.val ≠ 7 := fun he => hj (Fin.ext he)
      have := j.isLt
      omega
    rw [zero_pow (by omega)]
    ring
  · simp

private theorem finite_eval_of_vanishes (x y : Fin 7 → ℤ) (h : Fin 8 → ℚ)
    (hv : vanishesOn x y h) (i : Fin 7) (hi : x i ≠ 0) :
    (binary h).eval ((y i : ℚ) / (x i : ℚ)) = 0 := by
  have hiq : (x i : ℚ) ≠ 0 := by exact_mod_cast hi
  have he := homogeneous_scaling h (x i : ℚ) (y i : ℚ) (x i : ℚ)⁻¹
  rw [hv i, mul_zero, inv_mul_cancel₀ hiq] at he
  simpa [binary_eval, div_eq_mul_inv, mul_comm] using he

private theorem leading_zero_at_infinity (x y : Fin 7 → ℤ) (h : Fin 8 → ℚ)
    (hv : vanishesOn x y h) (i : Fin 7) (hi : x i = 0) (hy : y i ≠ 0) :
    h 7 = 0 := by
  have hyq : (y i : ℚ) ≠ 0 := by exact_mod_cast hy
  have he := hv i
  rw [hi, Int.cast_zero, at_infinity] at he
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hyq)

private theorem same_root_forces_same_index (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) :
    Function.Injective (fun i : {i : Fin 7 // x i ≠ 0} =>
      (y i : ℚ)/(x i : ℚ)) := by
  intro i j h
  by_contra hn
  have hn' : i.val ≠ j.val := fun he => hn (Subtype.ext he)
  have hi : (x i : ℚ) ≠ 0 := by exact_mod_cast i.property
  have hj : (x j : ℚ) ≠ 0 := by exact_mod_cast j.property
  have he := (div_eq_div_iff hi hj).mp h
  exact hd i j hn' (by exact_mod_cast (show (x i : ℚ)*y j-(x j : ℚ)*y i = 0 by
    linarith only [he]))

private theorem pick_degree_bound (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) :
    ∃ n : Fin 8, 0 < n.val ∧
      Fintype.card {i : Fin 7 // x i ≠ 0} = n.val ∧
      ∀ h, vanishesOn x y h → (binary h).natDegree ≤ n.val := by
  classical
  by_cases he : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := he
    have hiff (j : Fin 7) : x j ≠ 0 ↔ j ≠ i := by
      constructor
      · intro hj hji
        exact hj (hji ▸ hi)
      · intro hj hz
        exact hd j i hj (by simp [hz, hi])
    have hy : y i ≠ 0 := by
      let j : Fin 7 := if i = 0 then 1 else 0
      have hne : i ≠ j := by
        by_cases h : i = 0 <;> simp [j, h]
      intro h
      exact hd i j hne (by simp [hi,h])
    refine ⟨6, by decide, ?_, fun h hv => binary_deg6 h
      (leading_zero_at_infinity x y h hv i hi hy)⟩
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
    simp
    decide
  · have hh (i : Fin 7) : x i ≠ 0 := fun hi => he ⟨i, hi⟩
    refine ⟨7, by decide, ?_, fun h _ => binary_deg7 h⟩
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hh)]
    simp
    decide

private theorem binary_zero_if_top_zero (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (n : Fin 8) (hn : 0 < n.val) (hcard : Fintype.card {i : Fin 7 // x i ≠ 0} = n.val)
    (h : Fin 8 → ℚ) (hv : vanishesOn x y h)
    (hdeg : (binary h).natDegree ≤ n.val) (hz : h n = 0) :
    h = 0 := by
  have hlt : (binary h).natDegree < n.val := by
    by_contra! he
    have heq : (binary h).natDegree = n.val := Nat.le_antisymm hdeg he
    have hcoef : (binary h).coeff n.val = 0 := by rw [binary_coeff, hz, mul_zero]
    have hp : binary h = 0 := by
      apply leadingCoeff_eq_zero.mp
      simpa [leadingCoeff, heq] using hcoef
    rw [hp, natDegree_zero] at he
    omega
  have hp : binary h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (same_root_forces_same_index x y hd)
    · intro i
      exact finite_eval_of_vanishes x y h hv i i.property
    · simpa [hcard] using hlt
  funext j
  have hj := congrArg (fun p : Polynomial ℚ => p.coeff j.val) hp
  simp only [binary_coeff, coeff_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_left (binom_ne j)

/-- Vanishing at seven distinct projective directions forces a degree-seven
    form to be a scalar multiple of the direction product. -/
theorem proportional_of_vanishes (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (h : Fin 8 → ℚ) (hv : vanishesOn x y h) :
    ∃ k : ℚ, h = fun j => k * weights (fun i => (x i, y i)) j := by
  let g := weights (fun i => (x i,y i))
  have hg : vanishesOn x y g := by
    intro i
    rw [SevenDirections.UniversalRank.weights_eval]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only
    ring
  obtain ⟨n,hn,hcard,hdeg⟩ := pick_degree_bound x y hd
  have hgn : g n ≠ 0 := by
    intro hzero
    have hg0 := binary_zero_if_top_zero x y hd n hn hcard g hg (hdeg g hg) hzero
    have hf : FullRank g := rank_four_of_seven_rational_directions x y hd
    have hzM : hankel (0 : Fin 8 → ℚ) = 0 := rfl
    have he : (1 : Fin 4 → ℚ) = 0 :=
      hf (by rw [hg0, hzM, Matrix.zero_mulVec, Matrix.mulVec_zero])
    have h10 := congrFun he (0 : Fin 4)
    norm_num at h10
  let k := h n / g n
  let r := fun i => h i - k * g i
  have hr : vanishesOn x y r := by
    intro i
    have he (u v : ℚ) : homogeneous r u v = homogeneous h u v - k * homogeneous g u v := by
      simp only [homogeneous, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [r]
      ring
    rw [he, hv i, hg i]
    ring
  have hzero : r n = 0 := by
    dsimp only [r,k]
    field_simp [hgn]
  have hr0 := binary_zero_if_top_zero x y hd n hn hcard r hr (hdeg r hr) hzero
  refine ⟨k, ?_⟩
  funext i
  exact sub_eq_zero.mp (congrFun hr0 i)

/-- If lower moments vanish, a common cubic and seven zero projected seventh
    moments force every seventh-order mixed moment to vanish as well. -/
theorem seventh_moments_zero (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (s : Finset Point) (mass : Point → ℚ)
    (hlo : lowerMomentsZero s mass) (a : Fin 4 → ℚ) (ha : a ≠ 0)
    (support : Finset (Nat × Nat)) (c : Nat × Nat → ℚ)
    (hsupport : ∀ j ∈ support, j.1+j.2 ≤ 2)
    (hcubic : ∀ p ∈ s, cubicTop a p + cubicLower support c p = 0)
    (hv : vanishesOn x y (seventhWeights s mass)) :
    seventhWeights s mass = 0 := by
  obtain ⟨k, hk⟩ := proportional_of_vanishes x y hd _ hv
  have hz := scalar_zero_of_cubic x y hd s mass hlo a ha support c hsupport hcubic k hk
  rw [hk, hz]
  funext i
  simp


def projectedPower (s : Finset Point) (mass : Point → ℚ) (u v : ℚ) (d : Nat) : ℚ :=
  ∑ p ∈ s, mass p * (u * p.1 + v * p.2)^d

theorem seventh_projected_power (s : Finset Point) (mass : Point → ℚ) (u v : ℚ) :
    homogeneous (seventhWeights s mass) u v = projectedPower s mass u v 7 := by
  simp only [homogeneous, seventhWeights, signedMoment, projectedPower,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  norm_num [Fin.sum_univ_succ, Fin.succ, Nat.choose]
  ring

/-- In terms of ordinary directional powers rather than homogeneous-form coefficients. -/
theorem seventh_moments_zero_of_projections (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (s : Finset Point) (mass : Point → ℚ)
    (hlo : lowerMomentsZero s mass) (a : Fin 4 → ℚ) (ha : a ≠ 0)
    (support : Finset (Nat × Nat)) (c : Nat × Nat → ℚ)
    (hsupport : ∀ j ∈ support, j.1+j.2 ≤ 2)
    (hcubic : ∀ p ∈ s, cubicTop a p + cubicLower support c p = 0)
    (hv : ∀ i, projectedPower s mass (x i : ℚ) (y i : ℚ) 7 = 0) :
    seventhWeights s mass = 0 := by
  apply seventh_moments_zero x y hd s mass hlo a ha support c hsupport hcubic
  intro i
  rw [seventh_projected_power]
  exact hv i


private def projectedPoly (s : Finset Point) (mass : Point → ℚ) (d : Nat) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (d+1), C ((Nat.choose d j : ℚ) * signedMoment s mass (d-j) j) * X ^ j

private theorem projectedPoly_coeff (s : Finset Point) (mass : Point → ℚ)
    (d j : Nat) (hj : j ≤ d) :
    (projectedPoly s mass d).coeff j = (Nat.choose d j : ℚ) * signedMoment s mass (d-j) j := by
  simp only [projectedPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp [Finset.mem_range.mpr (by omega : j < d+1)]

private theorem projectedPoly_degree (s : Finset Point) (mass : Point → ℚ) (d : Nat) :
    (projectedPoly s mass d).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [projectedPoly, finset_sum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j hj
  have he : n ≠ j := by have := Finset.mem_range.mp hj; omega
  simp [he]

private theorem projectedPoly_eval (s : Finset Point) (mass : Point → ℚ)
    (d : Nat) (t : ℚ) : (projectedPoly s mass d).eval t = projectedPower s mass 1 t d := by
  simp only [projectedPoly, projectedPower, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X,
    signedMoment, Finset.mul_sum, Finset.sum_mul, one_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [add_comm p.1, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

private theorem finite_projectedPoly_zero (x y : Fin 7 → ℤ)
    (s : Finset Point) (mass : Point → ℚ) (d : Nat)
    (hz : ∀ i, projectedPower s mass (x i : ℚ) (y i : ℚ) d = 0)
    (i : Fin 7) (hi : x i ≠ 0) :
    (projectedPoly s mass d).eval ((y i : ℚ)/(x i : ℚ)) = 0 := by
  have hx : (x i : ℚ) ≠ 0 := by exact_mod_cast hi
  have he : projectedPower s mass (x i : ℚ) (y i : ℚ) d =
      (x i : ℚ)^d * projectedPower s mass 1 ((y i : ℚ)/(x i : ℚ)) d := by
    unfold projectedPower
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hf : (x i : ℚ)*p.1 + (y i : ℚ)*p.2 =
        (x i : ℚ)*(1*p.1 + ((y i : ℚ)/(x i : ℚ))*p.2) := by field_simp [hx]; ring
    rw [hf, mul_pow]
    ring
  rw [projectedPoly_eval]
  exact (mul_eq_zero.mp (he.symm.trans (hz i))).resolve_left (pow_ne_zero _ hx)

private theorem projectedPoly_zero (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (s : Finset Point) (mass : Point → ℚ) (d : Nat) (hdeg : d ≤ 6)
    (hz : ∀ i, projectedPower s mass (x i : ℚ) (y i : ℚ) d = 0) :
    projectedPoly s mass d = 0 := by
  classical
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (same_root_forces_same_index x y hd)
  · intro i
    exact finite_projectedPoly_zero x y s mass d hz i i.property
  · by_cases hx : ∃ i, x i = 0
    · obtain ⟨i, hi⟩ := hx
      have hp (j : Fin 7) : x j ≠ 0 ↔ j ≠ i := by
        constructor
        · intro hj hh
          exact hj (hh ▸ hi)
        · intro hj h
          exact hd j i hj (by simp [h, hi])
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hp)]
      simp
      have hle := projectedPoly_degree s mass d
      by_cases h6 : d < 6
      · omega
      have he : d = 6 := by omega
      subst d
      have hy : y i ≠ 0 := by
        let j : Fin 7 := if i = 0 then 1 else 0
        have hij : i ≠ j := by by_cases hh : i = 0 <;> simp [j, hh]
        intro h
        exact hd i j hij (by simp [hi, h])
      have hyq : (y i : ℚ) ≠ 0 := by exact_mod_cast hy
      have hv : (y i : ℚ)^6 * signedMoment s mass 0 6 = 0 := by
        have h := hz i
        simp only [hi, Int.cast_zero, zero_mul, zero_add, projectedPower, mul_pow] at h
        simpa [signedMoment, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h
      have hv' : signedMoment s mass 0 6 = 0 :=
        (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hyq)
      by_contra! hge
      have htop : (projectedPoly s mass 6).natDegree = 6 := by omega
      have hc' : (projectedPoly s mass 6).leadingCoeff = 0 := by
        rw [leadingCoeff, htop, projectedPoly_coeff s mass 6 6 (by decide)]
        simpa using hv'
      have hz' := leadingCoeff_eq_zero.mp hc'
      rw [hz', natDegree_zero] at htop
      omega
    · have hh (i : Fin 7) : x i ≠ 0 := fun hi => hx ⟨i,hi⟩
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hh)]
      simp
      have := projectedPoly_degree s mass d
      omega

/-- The first seven degree levels (zero through six) follow already
    from the seven separate directional power conditions. -/
theorem lower_moments_zero_of_powers (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (s : Finset Point) (mass : Point → ℚ)
    (hz : ∀ i d, d ≤ 6 → projectedPower s mass (x i : ℚ) (y i : ℚ) d = 0) :
    lowerMomentsZero s mass := by
  intro a b hb
  have hp := projectedPoly_zero x y hd s mass (a+b) hb (fun i => hz i (a+b) hb)
  have hc := projectedPoly_coeff s mass (a+b) b (by omega)
  rw [hp, coeff_zero, show a+b-b=a by omega] at hc
  have hn : (Nat.choose (a+b) b : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : b ≤ a+b)))
  exact (mul_eq_zero.mp hc.symm).resolve_left hn

def lineMass (s : Finset Point) (mass : Point → ℚ) (u v t : ℚ) : ℚ :=
  ∑ p ∈ s.filter (fun p => u*p.1+v*p.2=t), mass p

private theorem powers_zero_of_lines (s : Finset Point) (mass : Point → ℚ) (u v : ℚ)
    (h : ∀ t, lineMass s mass u v t = 0) (d : Nat) :
    projectedPower s mass u v d = 0 := by
  let f (p : Point) := u*p.1+v*p.2
  let T := s.image f
  have hf : ∀ i ∈ s, f i ∈ T := fun i hi => Finset.mem_image_of_mem _ hi
  rw [projectedPower, ← Finset.sum_fiberwise_of_maps_to hf]
  apply Finset.sum_eq_zero
  intro t _
  calc
    _ = (∑ p ∈ s.filter (fun p => f p = t), mass p) * t^d := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      change mass p * (f p)^d = _
      rw [he]
    _ = _ := by change lineMass s mass u v t * t^d = 0; rw [h, zero_mul]

/-- Seven equal line projections and a common cubic force all mixed
    moments of degree at most seven to agree. -/
theorem moments_through_seven_of_lines_and_cubic (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (s : Finset Point) (mass : Point → ℚ)
    (hline : ∀ i t, lineMass s mass (x i : ℚ) (y i : ℚ) t = 0)
    (a : Fin 4 → ℚ) (ha : a ≠ 0)
    (support : Finset (Nat × Nat)) (c : Nat × Nat → ℚ)
    (hsupport : ∀ j ∈ support, j.1+j.2 ≤ 2)
    (hcubic : ∀ p ∈ s, cubicTop a p + cubicLower support c p = 0) :
    ∀ e f : Nat, e+f ≤ 7 → signedMoment s mass e f = 0 := by
  have hp (i : Fin 7) (d : Nat) :=
    powers_zero_of_lines s mass (x i : ℚ) (y i : ℚ) (hline i) d
  have hlo := lower_moments_zero_of_powers x y hd s mass (fun i d _ => hp i d)
  have hseven := seventh_moments_zero_of_projections x y hd s mass hlo a ha
    support c hsupport hcubic (fun i => hp i 7)
  intro e f he
  by_cases hl : e+f ≤ 6
  · exact hlo e f hl
  · let j : Fin 8 := ⟨f, by omega⟩
    have h := congrFun hseven j
    change signedMoment s mass (7-f) f = 0 at h
    simpa [show 7-f=e by omega] using h


def evaluateMonomials (terms : Finset (Nat × Nat)) (c : Nat × Nat → ℚ) (p : Point) : ℚ :=
  ∑ j ∈ terms, c j * p.1 ^ j.1 * p.2 ^ j.2

/-- A polynomial separator of degree at most seven is incompatible with
    vanishing moments through degree seven. -/
theorem no_degree_seven_separator (s : Finset Point) (mass : Point → ℚ)
    (hm : ∀ a b : Nat, a+b ≤ 7 → signedMoment s mass a b = 0)
    (p : Point) (hp : p ∈ s) (hn : mass p ≠ 0)
    (terms : Finset (Nat × Nat)) (c : Nat × Nat → ℚ)
    (hterms : ∀ t ∈ terms, t.1+t.2 ≤ 7)
    (hvalue : evaluateMonomials terms c p = 1)
    (hvanish : ∀ q ∈ s, q ≠ p → evaluateMonomials terms c q = 0) :
    False := by
  have hz : (∑ q ∈ s, mass q * evaluateMonomials terms c q) = 0 := by
    simp only [evaluateMonomials, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have h := shifted_term s mass 0 0 j.1 j.2 (c j)
    simp only [pow_zero, mul_one, zero_add, hm _ _ (hterms j hj), zero_mul] at h
    exact h
  rw [Finset.sum_eq_single p] at hz
  · exact hn (by simpa [hvalue] using hz)
  · intro q hq hne
    simp [hvanish q hq hne]
  · simp [hp]

#print axioms moments_through_seven_of_lines_and_cubic
#print axioms no_degree_seven_separator

end

end SevenDirections.MomentRank
