import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Column rank of the septimic Hankel matrix under elementary substitutions.
    Build with Mathlib v4.19.0 and Lean 4.19.0. In a Mathlib project run
    `lake env lean SevenDirections_RankTransport.lean`. -/

namespace SevenDirections.RankTransport

open Matrix

variable {K : Type*} [Field K]

def hankel (h : Fin 8 → K) : Matrix (Fin 5) (Fin 4) K :=
  fun i j => h ⟨i.val + j.val, by omega⟩

def homogeneous (h : Fin 8 → K) (u v : K) : K :=
  ∑ i : Fin 8, (Nat.choose 7 i.val : K) * h i * u ^ (7 - i.val) * v ^ i.val

def FullRank (h : Fin 8 → K) : Prop :=
  Function.Injective (hankel h).mulVec

def shear (s : K) (h : Fin 8 → K) (i : Fin 8) : K :=
  ∑ j : Fin 8,
    if j.val ≤ i.val then (Nat.choose i.val j.val : K) * s ^ (i.val - j.val) * h j
    else 0

def pascal (n : Nat) (s : K) : Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if j.val ≤ i.val then (Nat.choose i.val j.val : K) * s ^ (i.val - j.val)
    else 0

def stretch (s : K) (h : Fin 8 → K) (i : Fin 8) : K :=
  s ^ i.val * h i

def powers (n : Nat) (s : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i => s ^ i.val

def flip (h : Fin 8 → K) (i : Fin 8) : K :=
  h i.rev

def reverseRows (n : Nat) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i.rev = j then 1 else 0

private theorem injective_sandwich {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m K) (H : Matrix m n K)
    (B : Matrix n n K) (ha : IsUnit A) (hb : IsUnit B) :
    Function.Injective (A * H * B).mulVec ↔ Function.Injective H.mulVec := by
  have hinA := Matrix.mulVec_injective_iff_isUnit.mpr ha
  have hinB := Matrix.mulVec_injective_iff_isUnit.mpr hb
  have hsurB : Function.Surjective B.mulVec := by
    rw [← Matrix.coe_mulVecLin] at hinB ⊢
    exact LinearMap.surjective_of_injective hinB
  constructor
  · intro h x y hxy
    obtain ⟨u, rfl⟩ := hsurB x
    obtain ⟨v, rfl⟩ := hsurB y
    have hh : u = v := h (by simpa only [← Matrix.mulVec_mulVec] using (congrArg A.mulVec hxy))
    rw [hh]
  · intro h x y hxy
    apply hinB
    apply h
    apply hinA
    simpa only [← Matrix.mulVec_mulVec] using hxy

set_option maxHeartbeats 3000000 in
private theorem hankel_shear (s : K) (h : Fin 8 → K) :
    hankel (shear s h) = pascal 5 s * hankel h * (pascal 4 s)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hankel, shear, pascal, Matrix.mul_apply, Fin.sum_univ_succ, Nat.choose, Fin.succ] <;> ring

private theorem pascal_five_inverse (s : K) : pascal 5 (-s) * pascal 5 s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pascal, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Nat.choose, Fin.succ] <;> ring

private theorem pascal_four_inverse (s : K) : pascal 4 (-s) * pascal 4 s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pascal, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, Nat.choose, Fin.succ] <;> ring

theorem fullRank_shear (s : K) (h : Fin 8 → K) : FullRank (shear s h) ↔ FullRank h := by
  unfold FullRank
  rw [hankel_shear]
  apply injective_sandwich
  · exact Matrix.isUnit_of_left_inverse (pascal_five_inverse s)
  · rw [Matrix.isUnit_transpose]
    exact Matrix.isUnit_of_left_inverse (pascal_four_inverse s)

set_option maxHeartbeats 3000000 in
theorem homogeneous_shear (s : K) (h : Fin 8 → K) (u v : K) :
    homogeneous (shear s h) u v = homogeneous h (u + s * v) v := by
  norm_num [homogeneous, shear, Fin.sum_univ_succ, Nat.choose, Fin.succ]
  simp only [show (1 : Fin 8) ≤ ⟨2, by decide⟩ from by decide,
    show (1 : Fin 8) ≤ ⟨3, by decide⟩ from by decide,
    show (1 : Fin 8) ≤ ⟨4, by decide⟩ from by decide,
    show (1 : Fin 8) ≤ ⟨5, by decide⟩ from by decide,
    show (1 : Fin 8) ≤ ⟨6, by decide⟩ from by decide,
    show (1 : Fin 8) ≤ ⟨7, by decide⟩ from by decide, if_true]
  ring

private theorem hankel_stretch (s : K) (h : Fin 8 → K) :
    hankel (stretch s h) = powers 5 s * hankel h * powers 4 s := by
  ext i j
  simp [hankel, stretch, powers, pow_add, mul_assoc, mul_left_comm, mul_comm]

private theorem powers_inverse (n : Nat) {s : K} (hs : s ≠ 0) :
    powers n s⁻¹ * powers n s = 1 := by
  rw [powers, powers, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [← mul_pow, hs]
  · simp [hij]

theorem fullRank_stretch {s : K} (hs : s ≠ 0) (h : Fin 8 → K) :
    FullRank (stretch s h) ↔ FullRank h := by
  unfold FullRank
  rw [hankel_stretch]
  exact injective_sandwich _ _ _ (Matrix.isUnit_of_left_inverse (powers_inverse 5 hs))
    (Matrix.isUnit_of_left_inverse (powers_inverse 4 hs))

theorem homogeneous_stretch (s : K) (h : Fin 8 → K) (u v : K) :
    homogeneous (stretch s h) u v = homogeneous h u (s * v) := by
  simp [homogeneous, stretch, mul_pow, mul_assoc, mul_left_comm, mul_comm]

private theorem reverseRows_apply_mul (n m : Nat) (A : Matrix (Fin n) (Fin m) K) :
    reverseRows n * A = fun i j => A i.rev j := by
  ext i j
  change (∑ k : Fin n, (if i.rev = k then (1 : K) else 0) * A k j) = A i.rev j
  simp

private theorem mul_reverseRows_apply (n m : Nat) (A : Matrix (Fin n) (Fin m) K) :
    A * reverseRows m = fun i j => A i j.rev := by
  ext i j
  change (∑ k : Fin m, A i k * (if k.rev = j then (1 : K) else 0)) = A i j.rev
  simp [Fin.rev_eq_iff]

private theorem reverseRows_inverse (n : Nat) :
    (reverseRows n : Matrix (Fin n) (Fin n) K) * reverseRows n = 1 := by
  rw [reverseRows_apply_mul]
  ext i j
  simp [reverseRows, Matrix.one_apply]

private theorem hankel_flip (h : Fin 8 → K) :
    hankel (flip h) = reverseRows 5 * hankel h * reverseRows 4 := by
  rw [mul_reverseRows_apply, reverseRows_apply_mul]
  ext i j
  apply congrArg h
  apply Fin.ext
  simp [hankel, flip, Fin.rev]
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem fullRank_flip (h : Fin 8 → K) : FullRank (flip h) ↔ FullRank h := by
  unfold FullRank
  rw [hankel_flip]
  exact injective_sandwich _ _ _ (Matrix.isUnit_of_left_inverse (reverseRows_inverse 5))
    (Matrix.isUnit_of_left_inverse (reverseRows_inverse 4))

theorem homogeneous_flip (h : Fin 8 → K) (u v : K) :
    homogeneous (flip h) u v = homogeneous h v u := by
  norm_num [homogeneous, flip, Fin.rev, Fin.sum_univ_succ, Nat.choose, Fin.succ]
  ring

/-- Coefficient transformation for the pullback F(u,v) ↦ F(s*u+r*v,v). -/
def zoomWeights (s r : K) (h : Fin 8 → K) : Fin 8 → K :=
  flip (stretch s (flip (shear r h)))

theorem homogeneous_zoom (s r : K) (h : Fin 8 → K) (u v : K) :
    homogeneous (zoomWeights s r h) u v = homogeneous h (s * u + r * v) v := by
  simp only [zoomWeights, homogeneous_flip, homogeneous_stretch, homogeneous_shear]

theorem fullRank_zoom {s : K} (hs : s ≠ 0) (r : K) (h : Fin 8 → K) :
    FullRank (zoomWeights s r h) ↔ FullRank h := by
  simp only [zoomWeights, fullRank_flip, fullRank_stretch hs, fullRank_shear]

theorem fullRank_scale {s : K} (hs : s ≠ 0) (h : Fin 8 → K) :
    FullRank (fun i => s * h i) ↔ FullRank h := by
  have hf : hankel (fun i => s * h i) = s • hankel h := rfl
  unfold FullRank
  rw [hf]
  constructor
  · intro h' x y hxy
    apply h'
    simpa only [Matrix.smul_mulVec_assoc] using congrArg (s • ·) hxy
  · intro h' x y hxy
    apply h'
    funext i
    apply mul_left_cancel₀ hs
    have he := congrFun hxy i
    simpa only [Matrix.smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul] using he

/-- A nonzero minor of an integer matrix modulo 11 stays nonzero over Q. -/
theorem rational_minor_of_mod11 (A : Matrix (Fin 4) (Fin 4) ℤ)
    (h : (A.map (Int.castRingHom (ZMod 11))).det ≠ 0) :
    (A.map (Int.castRingHom ℚ)).det ≠ 0 := by
  change ((Int.castRingHom (ZMod 11)).mapMatrix A).det ≠ 0 at h
  change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det] at h ⊢
  intro hq
  have hz : A.det = 0 := by
    have hq' : (A.det : ℚ) = 0 := hq
    exact_mod_cast hq'
  exact h (by simp [hz])

/-- One four-row minor is enough to prove independence of all four
    columns over Q. -/
theorem rational_injective_of_mod11_minor
    (A : Matrix (Fin 5) (Fin 4) ℤ) (rows : Fin 4 → Fin 5)
    (h : ((A.submatrix rows id).map (Int.castRingHom (ZMod 11))).det ≠ 0) :
    Function.Injective (A.map (Int.castRingHom ℚ)).mulVec := by
  have hq := rational_minor_of_mod11 _ h
  have hu : IsUnit ((A.submatrix rows id).map (Int.castRingHom ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq)
  intro x y hxy
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  funext i
  simpa [Matrix.mulVec, Matrix.submatrix, Matrix.map] using congrFun hxy (rows i)

/-- Binomially divided integral coefficients after clearing denominators. -/
def clearedHankel (c : Fin 8 → ℤ) : Matrix (Fin 5) (Fin 4) ℤ :=
  fun i j =>
    let k : Fin 8 := ⟨i.val + j.val, by omega⟩
    (105 / Nat.choose 7 k.val : Nat) * c k

def rationalWeights (c : Fin 8 → ℤ) (i : Fin 8) : ℚ :=
  (c i : ℚ) / (Nat.choose 7 i.val : ℚ)

private theorem clearedHankel_over_rat (c : Fin 8 → ℤ) :
    (clearedHankel c).map (Int.castRingHom ℚ) =
      hankel (fun i => 105 * rationalWeights c i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [clearedHankel, hankel, rationalWeights, Nat.choose, Fin.succ] <;> ring

theorem fullRank_of_mod11_minor (c : Fin 8 → ℤ) (rows : Fin 4 → Fin 5)
    (h : (((clearedHankel c).submatrix rows id).map (Int.castRingHom (ZMod 11))).det ≠ 0) :
    FullRank (rationalWeights c) := by
  have hinj := rational_injective_of_mod11_minor (clearedHankel c) rows h
  rw [clearedHankel_over_rat] at hinj
  exact (fullRank_scale (s := (105 : ℚ)) (by norm_num) (rationalWeights c)).mp hinj

#print axioms fullRank_zoom
#print axioms fullRank_scale
#print axioms fullRank_stretch
#print axioms fullRank_flip
#print axioms fullRank_of_mod11_minor

end SevenDirections.RankTransport
