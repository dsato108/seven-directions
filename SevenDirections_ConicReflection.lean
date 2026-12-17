import Mathlib
import SevenDirections_GeometricSeparator

/-! The chord involution of a conic as a rational affine map. -/
namespace SevenDirections.ConicReflection

open SevenDirections.MomentRank (Point lineMass)
open SevenDirections.CommonCubic (massDifference)
open SevenDirections.GeometricSeparator (dot)

structure Quad where
  xx : ℚ
  xy : ℚ
  yy : ℚ
  x : ℚ
  y : ℚ
  c : ℚ

def value (Q : Quad) (p : Point) : ℚ :=
  Q.xx*p.1^2 + Q.xy*p.1*p.2 + Q.yy*p.2^2 + Q.x*p.1 + Q.y*p.2 + Q.c

def lead (Q : Quad) (w : Point) : ℚ :=
  Q.xx*w.1^2 + Q.xy*w.1*w.2 + Q.yy*w.2^2

def cross (Q : Quad) (v w : Point) : ℚ :=
  2*Q.xx*v.1*w.1 + Q.xy*(v.1*w.2+v.2*w.1) + 2*Q.yy*v.2*w.2

def slope (Q : Quad) (p w : Point) : ℚ :=
  cross Q p w + Q.x*w.1 + Q.y*w.2

def advance (p w : Point) (t : ℚ) : Point :=
  (p.1+t*w.1,p.2+t*w.2)

theorem value_along (Q : Quad) (p w : Point) (t : ℚ) :
    value Q (advance p w t) = value Q p + t*slope Q p w + t^2*lead Q w := by
  simp only [value,advance,slope,cross,lead]
  ring

theorem slope_along (Q : Quad) (p w : Point) (t : ℚ) :
    slope Q (advance p w t) w = slope Q p w + 2*t*lead Q w := by
  simp only [slope,advance,cross,lead]
  ring

def chordMap (Q : Quad) (w p : Point) : Point :=
  advance p w (-slope Q p w / lead Q w)

/-- The chord involution is an affine map on the whole plane. -/
theorem chord_affine (Q : Quad) (w p q : Point) (t : ℚ) :
    chordMap Q w (advance p q t) =
      advance (chordMap Q w p)
        (q.1 - cross Q q w / lead Q w * w.1,
         q.2 - cross Q q w / lead Q w * w.2) t := by
  apply Prod.ext <;> simp only [chordMap,advance,slope,cross,div_eq_mul_inv] <;> ring

theorem chord_preserves_value (Q : Quad) (w : Point) (hw : lead Q w ≠ 0) (p : Point) :
    value Q (chordMap Q w p) = value Q p := by
  rw [chordMap,value_along]
  field_simp [hw]
  ring

theorem chord_involutive (Q : Quad) (w : Point) (hw : lead Q w ≠ 0) :
    Function.Involutive (chordMap Q w) := by
  intro p
  unfold chordMap at *
  rw [slope_along]
  apply Prod.ext <;> simp only [advance] <;> field_simp [hw] <;> ring

/-- When two distinct points on the conic lie along the same chord, the
    rational affine formula exchanges them. -/
theorem chord_exchanges (Q : Quad) (p w : Point) (hw : lead Q w ≠ 0) (t : ℚ)
    (ht : t ≠ 0)
    (hp : value Q p = 0) (hq : value Q (advance p w t) = 0) :
    chordMap Q w p = advance p w t := by
  rw [value_along,hp,zero_add] at hq
  have hz : t*(slope Q p w + t*lead Q w) = 0 := by linear_combination hq
  have he := (mul_eq_zero.mp hz).resolve_left ht
  have hh : -slope Q p w / lead Q w = t := by
    apply (div_eq_iff hw).mpr
    linarith only [he]
  simp [chordMap, hh]

theorem opposite_direction (Q : Quad) (w p : Point) (hw : lead Q w ≠ 0) (t : ℚ) :
    chordMap Q w (advance p w t) = advance (chordMap Q w p) w (-t) := by
  unfold chordMap
  rw [slope_along]
  apply Prod.ext <;> simp only [advance] <;> field_simp [hw] <;> ring

def GivenNonzero (Q : Quad) : Prop :=
  Q.xx ≠ 0 ∨ Q.xy ≠ 0 ∨ Q.yy ≠ 0 ∨ Q.x ≠ 0 ∨ Q.y ≠ 0 ∨ Q.c ≠ 0

private theorem not_identically_zero (Q : Quad) (h : GivenNonzero Q) :
    ¬ ∀ p, value Q p = 0 := by
  intro hh
  have h0 := hh (0,0)
  have hx := hh (1,0)
  have hnx := hh (-1,0)
  have hy := hh (0,1)
  have hny := hh (0,-1)
  have hxy := hh (1,1)
  norm_num [value] at h0 hx hnx hy hny hxy
  rcases h with h | h | h | h | h | h <;> apply h <;>
    linarith only [h0,hx,hnx,hy,hny,hxy]

/-- The coordinates of a point on a projection line differ by a multiple
    of the tangent direction (-v,u). -/
theorem same_projection_param (p q : Point) (u v : ℚ) (hn : u ≠ 0 ∨ v ≠ 0)
    (hpq : dot u v q = dot u v p) :
    ∃ t : ℚ, q = advance p (-v,u) t := by
  unfold dot at hpq
  by_cases hu : u = 0
  · have hv := hn.resolve_left (fun h => h hu)
    have hqy : q.2 = p.2 := by
      apply mul_left_cancel₀ hv
      simpa [hu] using hpq
    refine ⟨(p.1-q.1)/v,Prod.ext ?_ ?_⟩
    · simp only [advance]
      field_simp [hv]
      ring
    · simp [advance,hu,hqy]
  · refine ⟨(q.2-p.2)/u,Prod.ext ?_ ?_⟩
    · simp only [advance]
      field_simp [hu]
      linear_combination hpq
    · simp only [advance]
      field_simp [hu]


/-- If the restriction of a nonzero quadratic to a line vanishes identically,
    its zero set is contained in the union of that line and one more line. -/
theorem line_component (Q : Quad) (hQ : GivenNonzero Q) (p : Point) (u v : ℚ)
    (hn : u ≠ 0 ∨ v ≠ 0)
    (hp : value Q p = 0) (hlead : lead Q (-v,u) = 0) (hslope : slope Q p (-v,u) = 0) :
    ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q, value Q q = 0 →
      dot u v q = dot u v p ∨ dot a b q = c := by
  let D := u^2+v^2
  have hD : D ≠ 0 := by
    rcases hn with hn | hn
    · have hu := sq_pos_of_ne_zero hn
      have hv := sq_nonneg v
      dsimp [D]
      linarith
    · have hu := sq_nonneg u
      have hv := sq_pos_of_ne_zero hn
      dsimp [D]
      linarith
  let S := cross Q (-v,u) (u,v)
  let L := lead Q (u,v)
  let a := S*(-v)+L*u
  let b := S*u+L*v
  let c := dot a b p-D*slope Q p (u,v)
  have factor (q : Point) :
      D^2 * value Q q = (dot u v q-dot u v p)*(dot a b q-c) := by
    dsimp [D,S,L,a,b,c]
    unfold dot
    unfold value lead slope cross at *
    dsimp only at hp hlead hslope ⊢
    linear_combination (u^2+v^2)^2*hp +
      ((-v)*q.1+u*q.2-((-v)*p.1+u*p.2))*(u^2+v^2)*hslope +
      ((-v)*q.1+u*q.2-((-v)*p.1+u*p.2))^2*hlead
  have zeros (q : Point) (hq : value Q q = 0) :
      dot u v q = dot u v p ∨ dot a b q = c := by
    have hh := factor q
    rw [hq,mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).imp sub_eq_zero.mp sub_eq_zero.mp
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · exact ⟨a,b,c,hab,zeros⟩
  · have ha : a = 0 := by by_contra h; exact hab (.inl h)
    have hb : b = 0 := by by_contra h; exact hab (.inr h)
    have hc : c ≠ 0 := by
      intro hc
      apply not_identically_zero Q hQ
      intro q
      have hh := factor q
      have hz : dot a b q = 0 := by simp [dot,ha,hb]
      rw [hz,hc,sub_zero,mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hD)
    refine ⟨u,v,dot u v p,hn,?_⟩
    intro q hq
    have hh := zeros q hq
    refine .inl (hh.resolve_right ?_)
    intro h
    apply hc
    simpa [dot,ha,hb] using h.symm

private theorem counterpart (A B : Finset Point) (u v : ℚ)
    (hline : ∀ t, lineMass (A ∪ B) (massDifference A B) u v t = 0) :
    (∀ p ∈ A, ∃ q ∈ B, dot u v q = dot u v p) ∧
    (∀ p ∈ B, ∃ q ∈ A, dot u v q = dot u v p) := by
  have counts (t : ℚ) :
      (A.filter (fun p => dot u v p = t)).card = (B.filter (fun p => dot u v p = t)).card := by
    let f (p : Point) : ℚ := if dot u v p = t then 1 else 0
    have hh := SevenDirections.CommonCubic.mass_sum_difference A B f
    simp only [f,mul_ite,mul_one,mul_zero, ← Finset.sum_filter] at hh
    change lineMass (A ∪ B) (massDifference A B) u v t = _ at hh
    rw [hline,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hh
    exact_mod_cast (sub_eq_zero.mp hh.symm)
  have get (A B : Finset Point) (p : Point) (hp : p ∈ A)
      (hc : (A.filter (fun q => dot u v q = dot u v p)).card =
        (B.filter (fun q => dot u v q = dot u v p)).card) :
      ∃ q ∈ B, dot u v q = dot u v p := by
    have h₁ : 0 < (A.filter (fun q => dot u v q = dot u v p)).card :=
      Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    rw [hc] at h₁
    obtain ⟨q,hq⟩ := Finset.card_pos.mp h₁
    exact ⟨q,(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩
  exact ⟨fun p hp => get A B p hp (counts (dot u v p)),
    fun p hp => get B A p hp (counts (dot u v p)).symm⟩

private theorem equation_when_linear (Q : Quad) (p w : Point)
    (hl : lead Q w = 0) (hp : value Q p = 0)
    (t : ℚ) (ht : t ≠ 0) (hq : value Q (advance p w t) = 0) :
    slope Q p w = 0 := by
  rw [value_along,hp,hl,zero_add,mul_zero,add_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left ht

private theorem normal_ne_zero (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) (i : Fin 7) :
    (x i : ℚ) ≠ 0 ∨ (y i : ℚ) ≠ 0 := by
  let j : Fin 7 := if i = 0 then 1 else 0
  have hn : i ≠ j := by by_cases h : i = 0 <;> simp [j,h]
  by_contra! h
  have hx : x i = 0 := by exact_mod_cast h.1
  have hy : y i = 0 := by exact_mod_cast h.2
  exact hd i j hn (by simp [hx,hy])

/-- For a disjoint small collision on a nonzero quadratic, each of the
    seven measured directions induces an affine involution exchanging
    the two images. No extra nondegeneracy hypothesis on the quadratic
    along the measured directions is needed. -/
theorem conic_projection_involutions (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (Q : Quad) (hQ : GivenNonzero Q)
    (hcurve : ∀ p ∈ A ∪ B, value Q p = 0)
    (i : Fin 7) :
    let w : Point := (-(y i : ℚ), (x i : ℚ))
    lead Q w ≠ 0 ∧ Function.Involutive (chordMap Q w) ∧
      (∀ p ∈ A, chordMap Q w p ∈ B) ∧ (∀ p ∈ B, chordMap Q w p ∈ A) := by
  dsimp only
  let u : ℚ := x i
  let v : ℚ := y i
  let w : Point := (-v,u)
  have hn : u ≠ 0 ∨ v ≠ 0 := normal_ne_zero x y hd i
  obtain ⟨hAB,hBA⟩ := counterpart A B u v (hline i)
  have hlead : lead Q w ≠ 0 := by
    intro h
    obtain ⟨p,hp⟩ := hAn
    obtain ⟨q,hq,he⟩ := hAB p hp
    obtain ⟨t,ht⟩ := same_projection_param p q u v hn he
    have htn : t ≠ 0 := by
      intro ht0
      have hqp : q = p := by simpa [advance,ht0] using ht
      exact Finset.disjoint_left.mp hdis hp (hqp ▸ hq)
    have hpc := hcurve p (Finset.mem_union_left B hp)
    have hqc : value Q (advance p w t) = 0 := by
      rw [← ht]
      exact hcurve q (Finset.mem_union_right A hq)
    obtain ⟨a,b,c,hn',hcover⟩ := line_component Q hQ p u v hn hpc h
      (equation_when_linear Q p w h hpc t htn hqc)
    have he := SevenDirections.GeometricSeparator.empty_of_two_lines x y hd A B hA hB hdis hline
      u v (dot u v p) a b c hn hn' (fun r hr => hcover r (hcurve r hr))
    have hmem : p ∈ A ∪ B := Finset.mem_union_left B hp
    rw [he] at hmem
    simp at hmem
  refine ⟨hlead,chord_involutive Q w hlead,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,he⟩ := hAB p hp
    obtain ⟨t,ht⟩ := same_projection_param p q u v hn he
    have htn : t ≠ 0 := by
      intro ht0
      have hqp : q = p := by simpa [advance,ht0] using ht
      exact Finset.disjoint_left.mp hdis hp (hqp ▸ hq)
    have hpc := hcurve p (Finset.mem_union_left B hp)
    have hqc : value Q (advance p w t) = 0 := by
      rw [← ht]
      exact hcurve q (Finset.mem_union_right A hq)
    have hc := chord_exchanges Q p w hlead t htn hpc hqc
    rw [← ht] at hc
    rwa [hc]
  · intro p hp
    obtain ⟨q,hq,he⟩ := hBA p hp
    obtain ⟨t,ht⟩ := same_projection_param p q u v hn he
    have htn : t ≠ 0 := by
      intro ht0
      have hqp : q = p := by simpa [advance,ht0] using ht
      exact Finset.disjoint_left.mp hdis (hqp ▸ hq) hp
    have hpc := hcurve p (Finset.mem_union_right A hp)
    have hqc : value Q (advance p w t) = 0 := by
      rw [← ht]
      exact hcurve q (Finset.mem_union_left B hq)
    have hc := chord_exchanges Q p w hlead t htn hpc hqc
    rw [← ht] at hc
    rwa [hc]


open scoped Matrix

/-- Matrix of the linear part of the chord involution. -/
def linearPart (Q : Quad) (w : Point) : Matrix (Fin 2) (Fin 2) ℚ :=
  let kx := cross Q (1,0) w / lead Q w
  let ky := cross Q (0,1) w / lead Q w
  !![1-kx*w.1, -ky*w.1; -kx*w.2, 1-ky*w.2]

def action (M : Matrix (Fin 2) (Fin 2) ℚ) (p : Point) : Point :=
  (M 0 0*p.1+M 0 1*p.2, M 1 0*p.1+M 1 1*p.2)

private theorem linearPart_apply (Q : Quad) (w p : Point) :
    action (linearPart Q w) p =
      (p.1 - cross Q p w / lead Q w * w.1,
       p.2 - cross Q p w / lead Q w * w.2) := by
  apply Prod.ext
  · change (1-cross Q (1,0) w / lead Q w * w.1)*p.1 +
        (-(cross Q (0,1) w / lead Q w)*w.1)*p.2 =
          p.1-cross Q p w / lead Q w*w.1
    simp only [cross,div_eq_mul_inv]
    ring
  · change (-(cross Q (1,0) w / lead Q w)*w.2)*p.1 +
        (1-cross Q (0,1) w / lead Q w * w.2)*p.2 =
          p.2-cross Q p w / lead Q w*w.2
    simp only [cross,div_eq_mul_inv]
    ring

theorem chord_difference (Q : Quad) (w p q : Point) :
    ((chordMap Q w p).1-(chordMap Q w q).1,
     (chordMap Q w p).2-(chordMap Q w q).2) =
        action (linearPart Q w) (p.1-q.1,p.2-q.2) := by
  rw [linearPart_apply]
  apply Prod.ext <;> simp only [chordMap,advance,slope,cross,div_eq_mul_inv] <;> ring

theorem linearPart_det (Q : Quad) (w : Point) (hw : lead Q w ≠ 0) :
    (linearPart Q w).det = -1 := by
  unfold linearPart
  rw [Matrix.det_fin_two_of]
  field_simp [hw]
  simp only [cross,lead]
  ring

private theorem reflects_direction (Q : Quad) (w : Point) (hw : lead Q w ≠ 0) :
    action (linearPart Q w) w = (-w.1,-w.2) := by
  rw [linearPart_apply]
  have he : cross Q w w = 2*lead Q w := by
    simp only [cross,lead]
    ring
  rw [he,mul_div_assoc,div_self hw,mul_one]
  apply Prod.ext <;> dsimp <;> ring

theorem different_linearParts (Q : Quad) (v w : Point)
    (hv : lead Q v ≠ 0) (hdet : v.1*w.2-w.1*v.2 ≠ 0) :
    linearPart Q v ≠ linearPart Q w := by
  intro he
  have hh := reflects_direction Q v hv
  rw [he,linearPart_apply] at hh
  have hx := congrArg Prod.fst hh
  have hy := congrArg Prod.snd hh
  dsimp only at hx hy
  apply hdet
  linear_combination (w.2*hx-w.1*hy)/2

/-- The seven chord maps give seven distinct determinant-one matrices
    by composing their linear parts with any fixed one of the seven. -/
theorem seven_distinct_determinant_one (Q : Quad) (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (hlead : ∀ i, lead Q (-(y i : ℚ),(x i : ℚ)) ≠ 0) :
    ∃ M : Fin 7 → Matrix (Fin 2) (Fin 2) ℚ,
      Function.Injective M ∧ ∀ i, (M i).det = 1 := by
  let L (i : Fin 7) := linearPart Q (-(y i : ℚ),(x i : ℚ))
  have hL (i : Fin 7) : (L i).det = -1 := linearPart_det _ _ (hlead i)
  have hu : IsUnit (L 0) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hL]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  refine ⟨fun i => L 0 * L i,?_,fun i => ?_⟩
  · intro i j h
    by_contra hn
    have hl : L i = L j := hu.mul_left_cancel h
    apply different_linearParts Q (-(y i : ℚ),(x i : ℚ)) (-(y j : ℚ),(x j : ℚ))
      (hlead i) _ hl
    intro he
    apply hd i j hn
    exact_mod_cast (show (x i : ℚ)*(y j : ℚ)-(x j : ℚ)*(y i : ℚ) = 0 by
      have he' : -(y i : ℚ)*(x j : ℚ) - (-(y j : ℚ))*(x i : ℚ) = 0 := he
      linear_combination he')
  · rw [Matrix.det_mul,hL,hL]
    norm_num


private theorem action_mul (M N : Matrix (Fin 2) (Fin 2) ℚ) (p : Point) :
    action (M*N) p = action M (action N p) := by
  apply Prod.ext <;> simp only [action, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def differenceSet (S : Finset Point) : Finset Point :=
  (S.product S).image (fun pq => (pq.1.1-pq.2.1,pq.1.2-pq.2.2))

private theorem action_preserves_difference (Q : Quad) (w : Point) (S : Finset Point)
    (h : ∀ p ∈ S, chordMap Q w p ∈ S) :
    ∀ p ∈ differenceSet S, action (linearPart Q w) p ∈ differenceSet S := by
  intro z hz
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hz
  have hpq' : p ∈ S ∧ q ∈ S := Finset.mem_product.mp hpq
  refine Finset.mem_image.mpr ⟨(chordMap Q w p,chordMap Q w q),?_,?_⟩
  · exact Finset.mem_product.mpr ⟨h p hpq'.1,h q hpq'.2⟩
  · exact chord_difference Q w p q

/-- A hypothetical small conic collision supplies seven distinct
    determinant-one rational matrices preserving its finite difference set. -/
theorem conic_seven_symmetries (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (Q : Quad) (hQ : GivenNonzero Q)
    (hcurve : ∀ p ∈ A ∪ B, value Q p = 0) :
    ∃ M : Fin 7 → Matrix (Fin 2) (Fin 2) ℚ, Function.Injective M ∧
      (∀ i, (M i).det = 1) ∧
      ∀ i p, p ∈ differenceSet (A ∪ B) → action (M i) p ∈ differenceSet (A ∪ B) := by
  let w (i : Fin 7) : Point := (-(y i : ℚ),(x i : ℚ))
  let L (i : Fin 7) := linearPart Q (w i)
  have hmodel (i : Fin 7) := conic_projection_involutions x y hd A B hA hB hAn hdis hline Q hQ hcurve i
  have hlead (i : Fin 7) : lead Q (w i) ≠ 0 := (hmodel i).1
  have hm (i : Fin 7) : (L i).det = -1 := linearPart_det _ _ (hlead i)
  have hu : IsUnit (L 0) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hm]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have pres (i : Fin 7) (p : Point) (hp : p ∈ A ∪ B) : chordMap Q (w i) p ∈ A ∪ B := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_union_right A ((hmodel i).2.2.1 p hp)
    · exact Finset.mem_union_left B ((hmodel i).2.2.2 p hp)
  refine ⟨fun i => L 0 * L i,?_,?_,?_⟩
  · intro i j h
    by_contra hn
    have hl : L i = L j := hu.mul_left_cancel h
    apply different_linearParts Q (w i) (w j) (hlead i) _ hl
    intro he
    apply hd i j hn
    exact_mod_cast (show (x i : ℚ)*(y j : ℚ)-(x j : ℚ)*(y i : ℚ) = 0 by
      have he' : -(y i : ℚ)*(x j : ℚ) - (-(y j : ℚ))*(x i : ℚ) = 0 := he
      linear_combination he')
  · intro i
    rw [Matrix.det_mul,hm,hm]
    norm_num
  · intro i p hp
    rw [action_mul]
    exact action_preserves_difference Q (w 0) (A ∪ B) (pres 0) _
      (action_preserves_difference Q (w i) (A ∪ B) (pres i) p hp)


private theorem matrix_eq_on_two (M N : Matrix (Fin 2) (Fin 2) ℚ) (p q : Point)
    (hdet : p.1*q.2-q.1*p.2 ≠ 0)
    (hp : action M p = action N p) (hq : action M q = action N q) :
    M = N := by
  have hx (i : Fin 2) : M i 0*p.1+M i 1*p.2 = N i 0*p.1+N i 1*p.2 := by
    fin_cases i
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  have hy (i : Fin 2) : M i 0*q.1+M i 1*q.2 = N i 0*q.1+N i 1*q.2 := by
    fin_cases i
    · exact congrArg Prod.fst hq
    · exact congrArg Prod.snd hq
  ext i j
  fin_cases j
  · have hh : (p.1*q.2-q.1*p.2)*(M i 0-N i 0) = 0 := by
      linear_combination q.2*hx i-p.2*hy i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hdet)
  · have hh : (p.1*q.2-q.1*p.2)*(M i 1-N i 1) = 0 := by
      linear_combination p.1*hy i-q.1*hx i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hdet)

def stabilizing (S : Finset Point) : Submonoid (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M.det = 1 ∧ ∀ p ∈ S, action M p ∈ S}
  one_mem' := by
    refine ⟨Matrix.det_one,?_⟩
    intro p hp
    simpa [action,Matrix.one_apply] using hp
  mul_mem' := by
    rintro M N ⟨hdM,hM⟩ ⟨hdN,hN⟩
    refine ⟨by rw [Matrix.det_mul,hdM,hdN,mul_one],?_⟩
    intro p hp
    rw [action_mul]
    exact hM _ (hN _ hp)

theorem stabilizing_finite (S : Finset Point) (p q : Point)
    (hp : p ∈ S) (hq : q ∈ S) (hd : p.1*q.2-q.1*p.2 ≠ 0) :
    (stabilizing S : Set (Matrix (Fin 2) (Fin 2) ℚ)).Finite := by
  let observe (M : Matrix (Fin 2) (Fin 2) ℚ) := (action M p,action M q)
  have hinj : Function.Injective observe := by
    intro M N h
    exact matrix_eq_on_two M N p q hd (congrArg Prod.fst h) (congrArg Prod.snd h)
  apply Set.Finite.of_finite_image (f := observe) _ hinj.injOn
  apply (S.product S).finite_toSet.subset
  rintro _ ⟨M,hM,rfl⟩
  exact Finset.mem_product.mpr ⟨hM.2 p hp,hM.2 q hq⟩

private theorem independent_differences (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0) :
    ∃ p ∈ differenceSet (A ∪ B), ∃ q ∈ differenceSet (A ∪ B),
      p.1*q.2-q.1*p.2 ≠ 0 := by
  obtain ⟨a,ha⟩ := hAn
  obtain ⟨b,hb,_⟩ := (counterpart A B (x 0 : ℚ) (y 0 : ℚ) (hline 0)).1 a ha
  have hab : a ≠ b := fun he => Finset.disjoint_left.mp hdis ha (he ▸ hb)
  let u := b.2-a.2
  let v := a.1-b.1
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! he
    apply hab
    apply Prod.ext
    · exact sub_eq_zero.mp he.2
    · exact (sub_eq_zero.mp he.1).symm
  let t := dot u v a
  obtain ⟨c,hc,hout⟩ : ∃ c ∈ A ∪ B, dot u v c ≠ t := by
    by_contra! h
    have he := SevenDirections.GeometricSeparator.empty_of_two_lines x y hd A B hA hB hdis hline
      u v t u v t huv huv (fun p hp => .inl (h p hp))
    have hh : a ∈ A ∪ B := Finset.mem_union_left B ha
    simp [he] at hh
  let p : Point := (b.1-a.1,b.2-a.2)
  let q : Point := (c.1-a.1,c.2-a.2)
  have hp : p ∈ differenceSet (A ∪ B) := Finset.mem_image.mpr
    ⟨(b,a), Finset.mem_product.mpr ⟨Finset.mem_union_right A hb,Finset.mem_union_left B ha⟩,rfl⟩
  have hq : q ∈ differenceSet (A ∪ B) := Finset.mem_image.mpr
    ⟨(c,a), Finset.mem_product.mpr ⟨hc,Finset.mem_union_left B ha⟩,rfl⟩
  refine ⟨p,hp,q,hq,?_⟩
  intro he
  apply hout
  dsimp [p,q] at he
  dsimp [t,dot,u,v]
  linear_combination -he

/-- The finite matrix monoid preserving the difference set of a putative
    conic collision would have at least seven distinct elements. -/
theorem conic_finite_symmetry_monoid (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (Q : Quad) (hQ : GivenNonzero Q)
    (hcurve : ∀ p ∈ A ∪ B, value Q p = 0) :
    Finite (stabilizing (differenceSet (A ∪ B))) ∧
    ∃ M : Fin 7 → stabilizing (differenceSet (A ∪ B)), Function.Injective M := by
  obtain ⟨p,hp,q,hq,hdet⟩ := independent_differences x y hd A B hA hB hAn hdis hline
  obtain ⟨M,hinj,hdetM,hpres⟩ := conic_seven_symmetries x y hd A B hA hB hAn hdis hline Q hQ hcurve
  refine ⟨stabilizing_finite _ p q hp hq hdet,?_⟩
  exact ⟨fun i => ⟨M i,hdetM i,hpres i⟩,fun i j h => hinj (congrArg Subtype.val h)⟩

#print axioms conic_projection_involutions
#print axioms conic_finite_symmetry_monoid

end SevenDirections.ConicReflection

/-! The order bound for determinant-one rational symmetries in dimension two. -/
namespace SevenDirections.RationalSymmetryBound

noncomputable section

open scoped BigOperators Matrix
open Polynomial
open SevenDirections.MomentRank (Point)
open SevenDirections.ConicReflection (action stabilizing)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private theorem matrix_square (M : Mat) (hd : M.det = 1) :
    M*M = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,Matrix.one_apply] <;>
    ring <;> linear_combination -hd

private theorem trace_recurrence (M : Mat) (hd : M.det = 1) (n : Nat) :
    (M^(n+2)).trace = M.trace*(M^(n+1)).trace - (M^n).trace := by
  have he : M^(n+2) = M.trace • M^(n+1) - M^n := by
    rw [pow_add, pow_two, matrix_square M hd, mul_sub, mul_smul_comm, mul_one, ← pow_succ]
  rw [he, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

private theorem dickson_degree_monic : ∀ n : Nat, 0 < n →
    (Polynomial.dickson 1 (1 : ℤ) n).Monic ∧ (Polynomial.dickson 1 (1 : ℤ) n).natDegree = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [Polynomial.dickson_one]
    · let k := n-2
      have he : n = k+2 := by dsimp [k]; omega
      have h₁ := ih (k+1) (by omega) (by omega)
      have h₂ : (Polynomial.dickson 1 (1 : ℤ) k).natDegree ≤ k := by
        by_cases h : k = 0
        · rw [h,Polynomial.dickson_zero]
          rw [show (3:ℤ[X])-(↑(1:Nat):ℤ[X]) = C 2 from by norm_num, natDegree_C]
        · exact (ih k (by omega) (by omega)).2.le
      have hM : (X * Polynomial.dickson 1 (1 : ℤ) (k+1)).Monic := monic_X.mul h₁.1
      have hdeg : (X * Polynomial.dickson 1 (1 : ℤ) (k+1)).natDegree = k+2 := by
        rw [natDegree_mul monic_X.ne_zero h₁.1.ne_zero, natDegree_X,h₁.2]
        omega
      have hlt : (Polynomial.dickson 1 (1 : ℤ) k).degree <
          (X * Polynomial.dickson 1 (1 : ℤ) (k+1)).degree := by
        rw [degree_eq_natDegree hM.ne_zero, hdeg]
        exact lt_of_le_of_lt (degree_le_natDegree) (by exact_mod_cast (show
          (Polynomial.dickson 1 (1 : ℤ) k).natDegree < k+2 by omega))
      rw [he, Polynomial.dickson_add_two, C_1, one_mul]
      exact ⟨hM.sub_of_left hlt, (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans hdeg⟩

private theorem trace_is_dickson (M : Mat) (hd : M.det = 1) :
    ∀ n : Nat, (Polynomial.dickson 1 (1 : ℚ) n).eval M.trace = (M^n).trace
  | 0 => by simp [Polynomial.dickson_zero, Matrix.trace_one, Fintype.card_fin]; norm_num
  | 1 => by simp [Polynomial.dickson_one]
  | n+2 => by
    rw [Polynomial.dickson_add_two, C_1, one_mul, eval_sub,eval_mul,eval_X,
      trace_is_dickson M hd (n+1), trace_is_dickson M hd n, trace_recurrence M hd]

theorem trace_integer_of_finite_order (M : Mat) (hd : M.det = 1)
    (n : Nat) (hn : 0 < n) (hpow : M^n = 1) : ∃ z : ℤ, (z : ℚ) = M.trace := by
  let D := Polynomial.dickson 1 (1 : ℤ) n
  have hD := dickson_degree_monic n hn
  have hm : (D - C 2).Monic := by
    apply hD.1.sub_of_left
    rw [degree_C (by decide : (2:ℤ) ≠ 0),degree_eq_natDegree hD.1.ne_zero,hD.2]
    exact_mod_cast hn
  have hI : IsIntegral ℤ M.trace := by
    refine ⟨D-C 2,hm,?_⟩
    change (D-C 2).eval₂ (Int.castRingHom ℚ) M.trace = 0
    rw [← Polynomial.eval_map]
    rw [Polynomial.map_sub, Polynomial.map_C]
    change ((Polynomial.dickson 1 (1 : ℤ) n).map _ -
      C ((Int.castRingHom ℚ) 2)).eval M.trace = 0
    rw [Polynomial.map_dickson]
    simp only [map_one, eval_sub, eval_C, trace_is_dickson M hd n, hpow,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, map_ofNat, sub_self]
    norm_num
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hI
  exact ⟨z,hz⟩

private theorem power_is_one (S : Finset Point) [Finite (stabilizing S)] (M : stabilizing S) :
    ∃ n : Nat, 0 < n ∧ (M.val : Mat)^n = 1 := by
  obtain ⟨i,j,hne,hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : Nat => M^n)
  have rhs (i j : Nat) (hlt : i < j) (he : M^i = M^j) :
      ∃ n : Nat, 0 < n ∧ (M.val : Mat)^n = 1 := by
    refine ⟨j-i,by omega,?_⟩
    have hv : (M.val : Mat)^i = (M.val : Mat)^j := congrArg Subtype.val he
    have hu : IsUnit (M.val : Mat) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [M.property.1]; exact isUnit_one)
    have he' : (M.val : Mat)^i * (M.val : Mat)^(j-i) = (M.val : Mat)^i * 1 := by
      rw [← pow_add,show i+(j-i)=j by omega,mul_one,hv]
    exact (hu.pow i).mul_left_cancel he'
  rcases lt_or_gt_of_ne hne with h | h
  · exact rhs i j h hij
  · exact rhs j i h hij.symm


private def U (S : Finset Point) : ℚ := ∑ p ∈ S, p.1^2
private def V (S : Finset Point) : ℚ := ∑ p ∈ S, p.1*p.2
private def W (S : Finset Point) : ℚ := ∑ p ∈ S, p.2^2

private theorem action_injective (M : Mat) (hd : M.det ≠ 0) : Function.Injective (action M) := by
  intro p q h
  rw [Matrix.det_fin_two] at hd
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [action] at h₁ h₂
  apply Prod.ext
  · have he : (M 0 0*M 1 1-M 0 1*M 1 0)*(p.1-q.1)=0 := by
      linear_combination M 1 1*h₁-M 0 1*h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
  · have he : (M 0 0*M 1 1-M 0 1*M 1 0)*(p.2-q.2)=0 := by
      linear_combination M 0 0*h₂-M 1 0*h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)

private theorem sums_preserved (S : Finset Point) (M : stabilizing S) (f : Point → ℚ) :
    (∑ p ∈ S, f (action M.val p)) = ∑ p ∈ S, f p := by
  have hinj := action_injective M.val (by rw [M.property.1]; exact one_ne_zero)
  have him : S.image (action M.val) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact M.property.2 q hq
    · rw [Finset.card_image_of_injective _ hinj]
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hinj h),him]

private theorem gram_positive (S : Finset Point) (p q : Point)
    (hp : p ∈ S) (hq : q ∈ S) (hd : p.1*q.2-q.1*p.2 ≠ 0) :
    0 < U S ∧ 0 < U S*W S-V S^2 := by
  have huv : 0 ≤ U S := Finset.sum_nonneg fun a _ => sq_nonneg a.1
  have hu : 0 < U S := by
    by_contra! h
    have he : U S = 0 := le_antisymm h huv
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg a.1)).mp he
    have hp' : p.1 = 0 := pow_eq_zero (hh p hp)
    have hq' : q.1 = 0 := pow_eq_zero (hh q hq)
    exact hd (by simp [hp',hq'])
  refine ⟨hu,?_⟩
  let k := V S / U S
  have hs : (∑ a ∈ S, (a.2-k*a.1)^2) = W S - 2*k*V S + k^2*U S := by
    simp only [U,V,W,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hpos : 0 < ∑ a ∈ S, (a.2-k*a.1)^2 := by
    have hn : 0 ≤ ∑ a ∈ S, (a.2-k*a.1)^2 :=
      Finset.sum_nonneg (fun a _ => sq_nonneg _)
    by_contra! h
    have he := le_antisymm h hn
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (a.2-k*a.1))).mp he
    have hp' : p.2 = k*p.1 := sub_eq_zero.mp (pow_eq_zero (hh p hp))
    have hq' : q.2 = k*q.1 := sub_eq_zero.mp (pow_eq_zero (hh q hq))
    apply hd
    rw [hp',hq']
    ring
  have he : U S*(W S - 2*k*V S + k^2*U S) = U S*W S-V S^2 := by
    dsimp only [k]
    field_simp [ne_of_gt hu]
    ring
  rw [← he, ← hs]
  exact mul_pos hu hpos

private theorem metric_equations (S : Finset Point) (m : stabilizing S) :
    U S*(m.val 0 0-m.val 1 1)+2*V S*m.val 0 1 = 0 ∧
    U S*m.val 1 0+W S*m.val 0 1 = 0 := by
  let a := m.val 0 0
  let b := m.val 0 1
  let c := m.val 1 0
  let d := m.val 1 1
  have hd := m.property.1
  rw [Matrix.det_fin_two] at hd
  change a*d-b*c=1 at hd
  have h₁ : a^2*U S+2*a*b*V S+b^2*W S = U S := by
    calc
      _ = ∑ p ∈ S, (action m.val p).1^2 := by
        simp only [U,V,W,Finset.mul_sum,← Finset.sum_add_distrib,action]
        apply Finset.sum_congr rfl
        intro p _
        dsimp [a,b]
        ring
      _ = _ := sums_preserved S m (fun p => p.1^2)
  have h₂ : a*c*U S+(a*d+b*c)*V S+b*d*W S = V S := by
    calc
      _ = ∑ p ∈ S, (action m.val p).1*(action m.val p).2 := by
        simp only [U,V,W,Finset.mul_sum,← Finset.sum_add_distrib,action]
        apply Finset.sum_congr rfl
        intro p _
        dsimp [a,b,c,d]
        ring
      _ = _ := sums_preserved S m (fun p => p.1*p.2)
  have h₃ : c^2*U S+2*c*d*V S+d^2*W S = W S := by
    calc
      _ = ∑ p ∈ S, (action m.val p).2^2 := by
        simp only [U,V,W,Finset.mul_sum,← Finset.sum_add_distrib,action]
        apply Finset.sum_congr rfl
        intro p _
        dsimp [c,d]
        ring
      _ = _ := sums_preserved S m (fun p => p.2^2)
  change U S*(a-d)+2*V S*b=0 ∧ U S*c+W S*b=0
  exact ⟨by linear_combination d*h₁-b*h₂-(a*U S+b*V S)*hd,
    by linear_combination d*h₂-b*h₃-(c*U S+d*V S)*hd⟩

private theorem metric_normal_form (S : Finset Point) (m : stabilizing S) (hu : U S ≠ 0) :
    let t := m.val.trace
    let b := m.val 0 1
    m.val 0 0 = t/2-(V S/U S)*b ∧ m.val 1 1 = t/2+(V S/U S)*b ∧
      m.val 1 0 = -(W S/U S)*b := by
  dsimp only
  rw [Matrix.trace_fin_two]
  obtain ⟨h₁,h₂⟩ := metric_equations S m
  constructor
  · field_simp [hu]
    linear_combination h₁
  · constructor
    · field_simp [hu]
      linear_combination -h₁
    · field_simp [hu]
      linear_combination h₂

private def delta (S : Finset Point) : ℚ := (U S*W S-V S^2)/(U S)^2

private theorem trace_and_entry (S : Finset Point) (m : stabilizing S) (hu : U S ≠ 0) :
    (m.val.trace/2)^2+delta S*(m.val 0 1)^2 = 1 := by
  obtain ⟨ha,hd,hc⟩ := metric_normal_form S m hu
  have h := m.property.1
  rw [Matrix.det_fin_two,ha,hd,hc] at h
  calc
    _ = (m.val.trace/2-(V S/U S)*m.val 0 1) *
          (m.val.trace/2+(V S/U S)*m.val 0 1) -
          m.val 0 1 * (-(W S/U S)*m.val 0 1) := by
      unfold delta
      field_simp [hu]
      ring
    _ = _ := h


private theorem equal_of_trace_entry (S : Finset Point) (hu : U S ≠ 0)
    (m n : stabilizing S) (ht : m.val.trace = n.val.trace) (hb : m.val 0 1 = n.val 0 1) :
    m = n := by
  apply Subtype.ext
  obtain ⟨h₁,h₂,h₃⟩ := metric_normal_form S m hu
  obtain ⟨g₁,g₂,g₃⟩ := metric_normal_form S n hu
  ext i j
  fin_cases i <;> fin_cases j
  · change m.val 0 0 = n.val 0 0
    exact h₁.trans (by rw [ht,hb,← g₁])
  · exact hb
  · change m.val 1 0 = n.val 1 0
    exact h₃.trans (by rw [hb,← g₃])
  · change m.val 1 1 = n.val 1 1
    exact h₂.trans (by rw [ht,hb,← g₂])

private theorem entry_zero_at_endpoint (S : Finset Point) (m : stabilizing S)
    (hu : U S ≠ 0) (hd : delta S ≠ 0) (ht : m.val.trace = -2 ∨ m.val.trace = 2) :
    m.val 0 1 = 0 := by
  have he := trace_and_entry S m hu
  have hz : delta S * (m.val 0 1)^2 = 0 := by
    rcases ht with ht | ht <;> rw [ht] at he <;> linarith
  exact pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hd)

private theorem mixed_trace_impossible (S : Finset Point) (m n : stabilizing S)
    (hu : U S ≠ 0) (hd : delta S ≠ 0)
    (hm : m.val.trace = 0) (hn : n.val.trace = -1 ∨ n.val.trace = 1) :
    False := by
  let b := m.val 0 1
  let c := n.val 0 1
  have hb : delta S*b^2 = 1 := by
    have hh := trace_and_entry S m hu
    rw [hm] at hh
    simpa [b] using hh
  have hc : delta S*c^2 = 3/4 := by
    have hh := trace_and_entry S n hu
    rcases hn with ht | ht <;> rw [ht] at hh <;> dsimp only [c] <;> linarith
  have hbne : b ≠ 0 := by
    intro hz
    simp [hz] at hb
  have he : 4*c^2 = 3*b^2 := by
    apply mul_left_cancel₀ hd
    linear_combination 4*hc-3*hb
  have hsq : IsSquare (3 : ℚ) := by
    refine ⟨2*c/b,?_⟩
    field_simp [hbne]
    linear_combination -he
  have h := (Rat.isSquare_natCast_iff (n := 3)).mp (by simpa using hsq)
  exact (show Nat.Prime 3 by decide).not_isSquare h

/-- A finite determinant-one symmetry monoid of a spanning rational point
    set in dimension two has at most six elements. -/
theorem stabilizing_card_le_six (S : Finset Point) (p q : Point)
    (hp : p ∈ S) (hq : q ∈ S) (hn : p.1*q.2-q.1*p.2 ≠ 0) :
    Nat.card (stabilizing S) ≤ 6 := by
  classical
  letI : Finite (stabilizing S) :=
    SevenDirections.ConicReflection.stabilizing_finite S p q hp hq hn
  letI : Fintype (stabilizing S) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨hu,hdel⟩ := gram_positive S p q hp hq hn
  have hδ : 0 < delta S := div_pos hdel (sq_pos_of_ne_zero (ne_of_gt hu))
  have hInt (m : stabilizing S) : ∃ z : ℤ, (z : ℚ) = m.val.trace := by
    obtain ⟨n,hpos,hpow⟩ := power_is_one S m
    exact trace_integer_of_finite_order _ m.property.1 n hpos hpow
  choose z hz using hInt
  let tag (m : stabilizing S) : ℤ × Bool := (z m, decide (m.val 0 1 < 0))
  have range (m : stabilizing S) : z m = -2 ∨ z m = -1 ∨ z m = 0 ∨ z m = 1 ∨ z m = 2 := by
    have he := trace_and_entry S m (ne_of_gt hu)
    have ho : 0 ≤ delta S*(m.val 0 1)^2 := mul_nonneg (le_of_lt hδ) (sq_nonneg _)
    have h₁ : -2 ≤ m.val.trace := by
      by_contra! h
      have hh : 0 < (m.val.trace+2)*(m.val.trace-2) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith only [he,ho,hh]
    have h₂ : m.val.trace ≤ 2 := by
      by_contra! h
      have hh : 0 < (m.val.trace+2)*(m.val.trace-2) :=
        mul_pos (by linarith) (by linarith)
      nlinarith only [he,ho,hh]
    rw [← hz m] at h₁ h₂
    have hi : -2 ≤ z m := by exact_mod_cast h₁
    have hj : z m ≤ 2 := by exact_mod_cast h₂
    omega
  have endpoint (m : stabilizing S) (h : z m = -2 ∨ z m = 2) :
      (tag m).2 = false := by
    have he : m.val.trace = -2 ∨ m.val.trace = 2 := by
      rw [← hz m]
      rcases h with h | h <;> simp [h]
    simp [tag,entry_zero_at_endpoint S m (ne_of_gt hu) (ne_of_gt hδ) he]
  have hinj : Function.Injective tag := by
    intro m n h
    have ht : m.val.trace = n.val.trace := by
      rw [← hz m,← hz n]
      exact_mod_cast (congrArg Prod.fst h)
    have hsign : decide (m.val 0 1 < 0) = decide (n.val 0 1 < 0) := congrArg Prod.snd h
    have h₁ := trace_and_entry S m (ne_of_gt hu)
    have h₂ := trace_and_entry S n (ne_of_gt hu)
    rw [ht] at h₁
    have hsq : (m.val 0 1)^2 = (n.val 0 1)^2 := by
      apply mul_left_cancel₀ (ne_of_gt hδ)
      linear_combination h₁-h₂
    have he : (m.val 0 1-n.val 0 1)*(m.val 0 1+n.val 0 1)=0 := by linear_combination hsq
    have hh : m.val 0 1 = n.val 0 1 := by
      rcases mul_eq_zero.mp he with h | h
      · exact sub_eq_zero.mp h
      · by_cases ha : m.val 0 1 < 0 <;> by_cases hb : n.val 0 1 < 0
        · linarith
        · simp [ha,hb] at hsign
        · simp [ha,hb] at hsign
        · linarith
    exact equal_of_trace_entry S (ne_of_gt hu) m n ht hh
  have count (T : Finset (ℤ × Bool)) (hmem : ∀ m, tag m ∈ T) :
      Fintype.card (stabilizing S) ≤ T.card := by
    have h := Fintype.card_le_of_injective (fun m => (⟨tag m,hmem m⟩ : ↥T))
      (fun m n h => hinj (congrArg Subtype.val h))
    simpa using h
  by_cases hzero : ∃ m, z m = 0
  · obtain ⟨m,hm⟩ := hzero
    have hm0 : m.val.trace = 0 := by rw [← hz m,hm]; norm_num
    have no1 (n : stabilizing S) : ¬(z n = -1 ∨ z n = 1) := by
      intro hh
      have he : n.val.trace = -1 ∨ n.val.trace = 1 := by
        rw [← hz n]
        rcases hh with h | h <;> simp [h]
      exact mixed_trace_impossible S m n (ne_of_gt hu) (ne_of_gt hδ) hm0 he
    let T : Finset (ℤ × Bool) := {(-2,false),(2,false),(0,false),(0,true)}
    refine (count T ?_).trans (by decide)
    intro n
    rcases range n with h | h | h | h | h
    · have he := endpoint n (.inl h)
      change decide (n.val 0 1 < 0) = false at he
      simp [T,tag,h,he]
    · exact (no1 n (.inl h)).elim
    · cases htag : decide (n.val 0 1 < 0) <;> simp [T,tag,h,htag]
    · exact (no1 n (.inr h)).elim
    · have he := endpoint n (.inr h)
      change decide (n.val 0 1 < 0) = false at he
      simp [T,tag,h,he]
  · let T : Finset (ℤ × Bool) := {(-2,false),(2,false),(-1,false),(-1,true),(1,false),(1,true)}
    refine (count T ?_).trans (by decide)
    intro n
    rcases range n with h | h | h | h | h
    · have he := endpoint n (.inl h)
      change decide (n.val 0 1 < 0) = false at he
      simp [T,tag,h,he]
    · cases hh : decide (n.val 0 1 < 0) <;> simp [T,tag,h,hh]
    · exact (hzero ⟨n,h⟩).elim
    · cases hh : decide (n.val 0 1 < 0) <;> simp [T,tag,h,hh]
    · have he := endpoint n (.inr h)
      change decide (n.val 0 1 < 0) = false at he
      simp [T,tag,h,he]

#print axioms stabilizing_card_le_six

end

end SevenDirections.RationalSymmetryBound

namespace SevenDirections.ConicReflection

open SevenDirections.MomentRank (Point lineMass)
open SevenDirections.CommonCubic (massDifference)

/-- Seven distinct lattice directions admit no nonempty disjoint collision
    of small binary images contained in a nonzero rational quadratic. -/
theorem no_disjoint_conic_collision (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Point) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hAn : A.Nonempty) (hdis : Disjoint A B)
    (hline : ∀ i t, lineMass (A ∪ B) (massDifference A B) (x i : ℚ) (y i : ℚ) t = 0)
    (Q : Quad) (hQ : GivenNonzero Q)
    (hcurve : ∀ p ∈ A ∪ B, value Q p = 0) : False := by
  obtain ⟨p,hp,q,hq,hdet⟩ := independent_differences x y hd A B hA hB hAn hdis hline
  obtain ⟨hf,M,hinj⟩ := conic_finite_symmetry_monoid x y hd A B hA hB hAn hdis hline Q hQ hcurve
  letI : Finite (stabilizing (differenceSet (A ∪ B))) := hf
  letI : Fintype (stabilizing (differenceSet (A ∪ B))) := Fintype.ofFinite _
  have hl := Fintype.card_le_of_injective M hinj
  rw [Fintype.card_fin] at hl
  have hu := SevenDirections.RationalSymmetryBound.stabilizing_card_le_six
    (differenceSet (A ∪ B)) p q hp hq hdet
  rw [Nat.card_eq_fintype_card] at hu
  omega

#print axioms no_disjoint_conic_collision

end SevenDirections.ConicReflection
