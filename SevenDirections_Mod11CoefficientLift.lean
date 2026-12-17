import Mathlib
import SevenDirections_Mod11Rank
import SevenDirections_RankTransport

/-!
Link the finite coefficient computation to the polynomial of integer directions.
Use Lean 4.19.0 with Mathlib v4.19.0 and make the compiled
SevenDirections_Mod11Rank and SevenDirections_RankTransport modules available.
-/

namespace SevenDirections.Mod11CoefficientLift

noncomputable section

open Polynomial
open scoped Matrix
open SevenDirections.Mod11 (multiplyFactor rootPolynomial dividedCoefficients
  normalizedRoots multiplicitiesAtMostThree hasNonzeroMinor normalized_rank_minor)
open SevenDirections.RankTransport (FullRank rationalWeights clearedHankel fullRank_of_mod11_minor)

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev F := ZMod 11
abbrev Point := ℤ × ℤ

def rawFactor (p : Point) : Polynomial ℤ :=
  C p.2 - C p.1 * X

def rawPolynomial : List Point → Polynomial ℤ
  | [] => 1
  | p :: ps => rawFactor p * rawPolynomial ps

def reducedRoot (p : Point) : Nat :=
  if (p.2 : F) = 0 then 11 else ((p.1 : F) / p.2).val

def normalFactor (r : Nat) : Polynomial F :=
  if r = 11 then X else 1 - C (r : F) * X

def normalPolynomial (roots : List Nat) : Polynomial F :=
  (roots.map normalFactor).prod

def rawCoefficients (ps : List Point) (j : Fin 8) : Int :=
  (rawPolynomial ps).coeff j.val

private theorem normal_finite_ne_infinity (p : Point) (hb : (p.2 : F) ≠ 0) :
    reducedRoot p ≠ 11 := by
  rw [reducedRoot, if_neg hb]
  exact Nat.ne_of_lt (ZMod.val_lt _)

private theorem mapped_factor (p : Point)
    (hp : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0) :
    ∃ k : F, k ≠ 0 ∧
      (rawFactor p).map (Int.castRingHom F) = C k * normalFactor (reducedRoot p) := by
  have expand : (rawFactor p).map (Int.castRingHom F) =
      C (p.2 : F) - C (p.1 : F) * X := by
    simp only [rawFactor, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X]
    rfl
  rw [expand]
  by_cases hb : (p.2 : F) = 0
  · have ha : (p.1 : F) ≠ 0 := hp.resolve_right (fun h => h hb)
    refine ⟨-(p.1 : F), neg_ne_zero.mpr ha, ?_⟩
    simp [normalFactor, reducedRoot, hb]
  · refine ⟨(p.2 : F), hb, ?_⟩
    rw [normalFactor, if_neg (normal_finite_ne_infinity p hb),
      reducedRoot, if_neg hb, ZMod.natCast_zmod_val, mul_sub, mul_one, ← mul_assoc, ← C_mul]
    have hd : (p.2 : F) * ((p.1 : F) / (p.2 : F)) = (p.1 : F) := by
      field_simp [hb]
    rw [hd]

/-- Reduction of the direction polynomial agrees with the normalized
    product up to a nonzero factor in F_11. -/
theorem mapped_polynomial (ps : List Point)
    (hp : ∀ p ∈ ps, (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0) :
    ∃ k : F, k ≠ 0 ∧ (rawPolynomial ps).map (Int.castRingHom F) =
      C k * normalPolynomial (ps.map reducedRoot) := by
  induction ps with
  | nil => exact ⟨1, one_ne_zero, by simp [rawPolynomial, normalPolynomial]⟩
  | cons p ps ih =>
    obtain ⟨k, hk, he⟩ := mapped_factor p (hp p (by simp))
    obtain ⟨l, hl, hf⟩ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    refine ⟨k*l, mul_ne_zero hk hl, ?_⟩
    simp only [rawPolynomial, Polynomial.map_mul, he, hf, List.map_cons,
      normalPolynomial, List.prod_cons, C_mul] at *
    ring

private def encode : List Nat → Polynomial F
  | [] => 0
  | a :: tail => C (a : F) + X * encode tail

private theorem encode_step (xs : List Nat) (b k : Nat) :
    encode ((xs ++ [0]).zipWith (fun a z => (a + k*z) % 11) (b :: xs)) =
      encode xs + C (k : F) * (C (b : F) + X * encode xs) := by
  induction xs generalizing b with
  | nil =>
    simp [encode, ZMod.natCast_mod, map_mul]
  | cons a xs ih =>
    simp only [List.cons_append, List.zipWith_cons_cons, encode, ih, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, map_add, map_mul]
    ring

private theorem encode_factor (xs : List Nat) (r : Nat) :
    encode (multiplyFactor xs r) = encode xs * normalFactor r := by
  by_cases hr : r = 11
  · subst r
    simp [multiplyFactor, encode, normalFactor, mul_comm]
  · have hmod : r % 11 ≤ 11 := by omega
    have hcast : ((11 - r % 11 : Nat) : F) = -(r : F) := by
      rw [Nat.cast_sub hmod, ZMod.natCast_mod]
      have hz : (11 : F) = 0 := by decide
      simp [hz]
    simp only [multiplyFactor, beq_iff_eq, if_neg hr, encode_step, Nat.cast_zero, map_zero,
      zero_add, hcast, normalFactor]
    simp only [map_neg]
    ring

private theorem encode_fold (roots xs : List Nat) :
    encode (roots.foldl multiplyFactor xs) = encode xs * normalPolynomial roots := by
  induction roots generalizing xs with
  | nil => simp [normalPolynomial]
  | cons r roots ih =>
    simp only [List.foldl_cons, ih, encode_factor, normalPolynomial, List.map_cons,
      List.prod_cons, mul_assoc]

private theorem encode_rootPolynomial (roots : List Nat) :
    encode (rootPolynomial roots) = normalPolynomial roots := by
  simpa [rootPolynomial, encode] using encode_fold roots [1]

private theorem encode_coeff (xs : List Nat) (j : Nat) :
    (encode xs).coeff j = ((xs[j]?.getD 0 : Nat) : F) := by
  induction xs generalizing j with
  | nil => simp [encode]
  | cons a xs ih =>
    cases j with
    | zero => simp [encode]
    | succ j => simp [encode, Polynomial.coeff_X_mul, ih]

/-- Coefficients indexed by powers of v, including the scalar from normalization. -/
theorem coefficient_agreement (ps : List Point) (roots : List Nat)
    (hp : ∀ p ∈ ps, (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0)
    (hr : (ps.map reducedRoot).Perm roots) :
    ∃ k : F, k ≠ 0 ∧ ∀ j : Nat,
      ((rawPolynomial ps).coeff j : F) =
        k * ((rootPolynomial roots)[j]?.getD 0 : Nat) := by
  obtain ⟨k, hk, he⟩ := mapped_polynomial ps hp
  refine ⟨k, hk, fun j => ?_⟩
  have h := congrArg (fun f : Polynomial F => f.coeff j) he
  have hperm : normalPolynomial (ps.map reducedRoot) = normalPolynomial roots :=
    (hr.map normalFactor).prod_eq
  rw [hperm, ← encode_rootPolynomial] at h
  simpa [Polynomial.coeff_map, Polynomial.coeff_C_mul, encode_coeff] using h



private def normMatrix (roots : List Nat) : Matrix (Fin 5) (Fin 4) F :=
  fun i j => (((dividedCoefficients roots)[i.val+j.val]?.getD 0 : Nat) : F)

private def rows (a b c d : Fin 5) : Fin 4 → Fin 5 := ![a,b,c,d]

private def det3At (M : Matrix (Fin 4) (Fin 4) ℤ) (j : Fin 4) : ℤ :=
  let m (a b : Fin 3) := M a.succ (j.succAbove b)
  m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
  m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
  m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)

private theorem det4_expand (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.det = M 0 0 * det3At M 0 - M 0 1 * det3At M 1 +
      M 0 2 * det3At M 2 - M 0 3 * det3At M 3 := by
  have hsub (j : Fin 4) :
      (M.submatrix Fin.succ j.succAbove).det = det3At M j := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, det3At]
    ring
  rw [Matrix.det_succ_row_zero]
  simp_rw [hsub]
  norm_num [Fin.sum_univ_succ, Fin.succ]
  rw [show (⟨2, by decide⟩ : Fin 4) = 2 from by decide,
    show (⟨3, by decide⟩ : Fin 4) = 3 from by decide]
  ring

private theorem nonzero_minor (roots : List Nat) (a b c d : Fin 5)
    (hm : SevenDirections.Mod11.minor (dividedCoefficients roots) a.val b.val c.val d.val % 11 ≠ 0) :
    ((normMatrix roots).submatrix (rows a b c d) id).det ≠ 0 := by
  let I : Matrix (Fin 4) (Fin 4) ℤ :=
    fun i j => ((dividedCoefficients roots)[(rows a b c d i).val + j.val]?.getD 0 : Nat)
  have he : I.det = SevenDirections.Mod11.minor (dividedCoefficients roots) a.val b.val c.val d.val := by
    rw [det4_expand]
    rfl
  change ((Int.castRingHom F).mapMatrix I).det ≠ 0
  rw [← RingHom.map_det, he]
  intro hz
  have hzero : ((SevenDirections.Mod11.minor (dividedCoefficients roots) a.val b.val c.val d.val : ℤ) : F) = 0 := hz
  have hmod := congrArg (fun x : F => (x.val : ℤ)) hzero
  dsimp only at hmod
  rw [ZMod.val_intCast] at hmod
  exact hm (by simpa using hmod)

private theorem exists_minor (roots : List Nat) (h : hasNonzeroMinor roots = true) :
    ∃ rr : Fin 4 → Fin 5, ((normMatrix roots).submatrix rr id).det ≠ 0 := by
  simp only [hasNonzeroMinor, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ((((h | h) | h) | h) | h)
  · exact ⟨rows 0 1 2 3, nonzero_minor roots 0 1 2 3 h⟩
  · exact ⟨rows 0 1 2 4, nonzero_minor roots 0 1 2 4 h⟩
  · exact ⟨rows 0 1 3 4, nonzero_minor roots 0 1 3 4 h⟩
  · exact ⟨rows 0 2 3 4, nonzero_minor roots 0 2 3 4 h⟩
  · exact ⟨rows 1 2 3 4, nonzero_minor roots 1 2 3 4 h⟩

private theorem divided_entry (roots : List Nat) (j : Fin 8) :
    (6 : F) * (((dividedCoefficients roots)[j.val]?.getD 0 : Nat) : F) =
    ((105 / Nat.choose 7 j.val : Nat) : F) *
      (((rootPolynomial roots)[j.val]?.getD 0 : Nat) : F) := by
  let inv : Fin 8 → Nat := ![1, 8, 10, 6, 6, 10, 8, 1]
  have hi : ([1, 8, 10, 6, 6, 10, 8, 1] : List Nat)[j.val]? = some (inv j) := by
    fin_cases j <;> rfl
  have hh : (6 : F) * (inv j : F) = ((105 / Nat.choose 7 j.val : Nat) : F) := by
    fin_cases j <;> decide
  rw [dividedCoefficients, List.getElem?_zipWith, hi]
  cases hx : (rootPolynomial roots)[j.val]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some, ZMod.natCast_mod, Nat.cast_mul]
    rw [← hh]
    ring

/-- Lift the finite rank check for an admissible normalized residue list
    to the rational matrix of the actual integer direction polynomial. -/
theorem normalized_integer_rank (ps : List Point) {a b c d : Nat}
    (hp : ∀ p ∈ ps, (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0)
    (hr : (ps.map reducedRoot).Perm (normalizedRoots a b c d))
    (ha : a < 12) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d < 12)
    (hm : multiplicitiesAtMostThree (normalizedRoots a b c d) = true) :
    FullRank (rationalWeights (rawCoefficients ps)) := by
  let roots := normalizedRoots a b c d
  obtain ⟨k, hk, hcoef⟩ := coefficient_agreement ps roots hp hr
  obtain ⟨rr, hrr⟩ := exists_minor roots (normalized_rank_minor ha hab hbc hcd hd hm)
  have he : (clearedHankel (rawCoefficients ps)).map (Int.castRingHom F) =
      (6 * k : F) • normMatrix roots := by
    ext i j
    let j' : Fin 8 := ⟨i.val+j.val, by omega⟩
    have h := hcoef j'.val
    change (((105 / Nat.choose 7 j'.val : Nat) * rawCoefficients ps j' : ℤ) : F) =
      (6 * k) * (((dividedCoefficients roots)[j'.val]?.getD 0 : Nat) : F)
    rw [Int.cast_mul, Int.cast_natCast, rawCoefficients, h]
    have hh := divided_entry roots j'
    linear_combination k * hh.symm
  apply fullRank_of_mod11_minor (rawCoefficients ps) rr
  change (((clearedHankel (rawCoefficients ps)).map (Int.castRingHom F)).submatrix rr id).det ≠ 0
  rw [he]
  change (((6 * k : F) • (normMatrix roots).submatrix rr id)).det ≠ 0
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by decide) hk)) hrr

#print axioms normalized_integer_rank

end

end SevenDirections.Mod11CoefficientLift
