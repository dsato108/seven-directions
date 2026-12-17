import Std

/-!
Seven-direction lattice tomography on the 9 × 12 box.
The ten-point pair and directions come from Alpers and Gritzmann,
"On the Reconstruction of Static and Dynamic Discrete Structures", Figure 12(b).
Run with Lean 4.19.0: lean SparseViewSeven.lean
-/
namespace SparseViewSeven

abbrev Point := Int × Int
abbrev Reading := Point × Int

def grid : List Point :=
  (List.range 9).flatMap fun x =>
    (List.range 12).map fun y => (Int.ofNat x, Int.ofNat y)

def directions : List Point :=
  [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 3)]

def label (direction point : Point) : Int :=
  direction.1 * point.2 - direction.2 * point.1

def line (reading : Reading) : List Point :=
  grid.filter fun p => label reading.1 p == reading.2

def lineSum (f : Point → Int) (reading : Reading) : Int :=
  ((line reading).map f).sum

def red : List Point :=
  [(0, 0), (1, 4), (2, 2), (3, 1), (4, 7), (4, 9), (5, 6), (6, 5), (7, 11), (8, 10)]

def blue : List Point :=
  [(0, 1), (1, 0), (2, 6), (3, 5), (4, 2), (4, 4), (5, 10), (6, 9), (7, 7), (8, 11)]

def pattern (p : Point) : Int :=
  if red.contains p then 1 else if blue.contains p then -1 else 0

def determinant (p q : Point) : Int := p.1 * q.2 - p.2 * q.1

/-- The published pair has equal line counts on every line of the seven directions. -/
theorem published_pair :
    directions.length = 7 ∧ directions.Pairwise (fun d e => determinant d e ≠ 0) ∧
    red.length = 10 ∧ blue.length = 10 ∧ red.Nodup ∧ blue.Nodup ∧
    (red ++ blue).Nodup ∧
    ∀ d ∈ directions, ∀ b : Int,
      (red.map (label d)).count b = (blue.map (label d)).count b := by
  have checked : directions.all (fun d =>
      ((red ++ blue).map (label d)).all (fun b =>
        (red.map (label d)).count b == (blue.map (label d)).count b)) = true := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro d hd b
  by_cases hb : b ∈ (red ++ blue).map (label d)
  · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp checked d hd) b hb)
  · rw [List.map_append, List.mem_append] at hb
    have hr : (red.map (label d)).count b = 0 := by
      have := mt List.count_pos_iff.mp (fun hm => hb (Or.inl hm))
      omega
    have hk : (blue.map (label d)).count b = 0 := by
      have := mt List.count_pos_iff.mp (fun hm => hb (Or.inr hm))
      omega
    rw [hr, hk]

private def learn (known : List Point) (points : List Point) : List Point :=
  match points.filter (fun p => !known.contains p) with
  | [p] => p :: known
  | _ => known

/-- If two line sums agree and at most one point is unknown, that point is determined. -/
private theorem learn_sound {f g : Point → Int} (known points : List Point)
    (hknown : ∀ p ∈ known, f p = g p)
    (hsum : (points.map f).sum = (points.map g).sum) :
    ∀ p ∈ learn known points, f p = g p := by
  have difference : (points.map f).sum - (points.map g).sum =
      (((points.filter (fun p => !known.contains p)).map f).sum -
        ((points.filter (fun p => !known.contains p)).map g).sum) := by
    clear hsum
    induction points with
    | nil => rfl
    | cons q qs ih =>
      by_cases h : q ∈ known
      · have same := hknown q h
        have hc : known.contains q = true := List.contains_iff_mem.mpr h
        simp only [List.map_cons, List.sum_cons, List.filter_cons, hc, Bool.not_true,
          Bool.false_eq_true, if_false, same]
        omega
      · have hc : known.contains q = false := by
          cases he : known.contains q
          · rfl
          · exact False.elim (h (List.contains_iff_mem.mp he))
        simp only [List.filter_cons, hc, Bool.not_false, if_true, List.map_cons, List.sum_cons]
        omega
  unfold learn
  split
  · rename_i q hq
    have same : f q = g q := by
      rw [hq] at difference
      simp at difference
      omega
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact same
    · exact hknown p hp
  · exact hknown

private def visit (known : List Point) (readings : List Reading) : List Point :=
  readings.foldl (fun seen r => learn seen (line r)) known

private theorem visit_sound {f g : Point → Int} (known : List Point)
    (readings : List Reading) (hknown : ∀ p ∈ known, f p = g p)
    (hsums : ∀ r ∈ readings, lineSum f r = lineSum g r) :
    ∀ p ∈ visit known readings, f p = g p := by
  induction readings generalizing known with
  | nil => exact hknown
  | cons head tail ih =>
    exact ih (learn known (line head))
      (learn_sound known (line head) hknown (hsums head (by simp)))
      (fun r hr => hsums r (List.mem_cons_of_mem head hr))

/- A certificate listing the lines in the order they reveal the 107 remaining cells.
   Coverage and direction membership are checked independently of its construction. -/
private def schedule : List Reading := [
  ((1, 1), 11), ((1, 1), -8), ((1, 2), 10), ((1, 2), -15), ((1, 3), 9), ((1, 3), -22), ((2, 1), 20),
  ((2, 1), 21), ((2, 1), -6), ((2, 1), -7), ((2, 3), 16), ((2, 3), 15), ((2, 3), 17), ((2, 3), -18),
  ((2, 3), -19), ((2, 3), -17), ((1, 2), 7), ((1, 2), -12), ((1, 3), 6), ((1, 3), -19), ((2, 1), 19),
  ((2, 1), -5), ((2, 3), 12), ((2, 3), 14), ((2, 3), 13), ((2, 3), -15), ((2, 3), -16), ((2, 3), -14),
  ((1, 3), 5), ((1, 3), -18), ((2, 1), 18), ((2, 1), -4), ((2, 3), 10), ((2, 3), -12), ((1, 1), 7),
  ((1, 1), -4), ((1, 2), 5), ((1, 2), -10), ((1, 3), 4), ((1, 3), -17), ((2, 1), 17), ((2, 1), -3),
  ((1, 2), 4), ((1, 2), -9), ((1, 3), 3), ((1, 3), -16), ((2, 3), 9), ((2, 3), -11), ((1, 1), 6),
  ((1, 1), -3), ((2, 1), 16), ((2, 1), -2), ((2, 3), 8), ((2, 3), -10), ((1, 0), 0), ((1, 2), 3),
  ((1, 2), -8), ((1, 3), 2), ((1, 3), -15), ((2, 1), -1), ((2, 3), 7), ((2, 3), -9), ((0, 1), 0),
  ((1, 1), -2), ((1, 3), 1), ((2, 1), 0), ((2, 3), -8), ((1, 0), 1), ((1, 2), 2), ((1, 2), -7),
  ((1, 3), 0), ((1, 3), -14), ((2, 1), 1), ((2, 3), 6), ((2, 3), -7), ((0, 1), -1), ((0, 1), -8),
  ((1, 0), 2), ((1, 0), 11), ((1, 1), 5), ((1, 1), -1), ((1, 3), -1), ((1, 3), -13), ((2, 1), 14),
  ((2, 1), 3), ((2, 3), 4), ((2, 3), 5), ((2, 3), -6), ((2, 3), -5), ((1, 0), 3), ((1, 0), 10),
  ((1, 1), 0), ((1, 1), 4), ((1, 3), -3), ((1, 3), -2), ((1, 3), -6), ((1, 3), -4), ((1, 3), -8),
  ((1, 3), -12), ((1, 3), -11), ((1, 3), -10), ((2, 1), 6), ((2, 1), 10), ((2, 1), 12), ((2, 1), 5),
  ((2, 1), 7), ((2, 1), 11)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem schedule_covers :
    grid.all (fun p => (visit [(0, 0)] schedule).contains p) = true := by decide

private theorem schedule_uses_directions :
    schedule.all (fun r => directions.contains r.1) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem zero_pattern_on_schedule :
    schedule.all (fun r => lineSum pattern r == 0) = true := by decide

private theorem sum_mul (points : List Point) (f : Point → Int) (a : Int) :
    (points.map (fun p => a * f p)).sum = a * (points.map f).sum := by
  induction points with
  | nil => simp
  | cons p ps ih => simp [ih, Int.mul_add]

/-- The zero-projection arrays on this grid for these directions are multiples of
the published signed pattern. The statement only concerns values on the grid. -/
theorem kernel_on_grid (f : Point → Int)
    (h : ∀ d ∈ directions, ∀ b : Int, lineSum f (d, b) = 0) :
    ∀ p ∈ grid, f p = f (0, 0) * pattern p := by
  let g : Point → Int := fun p => f (0, 0) * pattern p
  have hstart : ∀ p ∈ ([(0, 0)] : List Point), f p = g p := by
    intro p hp
    have hp' : p = (0, 0) := by simpa using hp
    subst p
    have horigin : pattern (0, 0) = 1 := by decide
    simp [g, horigin]
  have hline : ∀ r ∈ schedule, lineSum f r = lineSum g r := by
    intro r hr
    have hd : r.1 ∈ directions :=
      List.contains_iff_mem.mp (List.all_eq_true.mp schedule_uses_directions r hr)
    have hzero : lineSum pattern r = 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp zero_pattern_on_schedule r hr)
    calc
      lineSum f r = 0 := by simpa using h r.1 hd r.2
      _ = lineSum g r := by
        unfold lineSum g
        rw [sum_mul]
        change 0 = f (0, 0) * lineSum pattern r
        simp [hzero]
  intro p hp
  exact visit_sound [(0, 0)] schedule hstart hline p
    (List.contains_iff_mem.mp (List.all_eq_true.mp schedule_covers p hp))

/-- Every nonzero array in the bounded kernel has exactly 20 nonzero cells. -/
theorem nonzero_kernel_support (f : Point → Int)
    (h : ∀ d ∈ directions, ∀ b : Int, lineSum f (d, b) = 0)
    (hne : ∃ p ∈ grid, f p ≠ 0) :
    (grid.filter (fun p => f p != 0)).length = 20 := by
  have same := kernel_on_grid f h
  have anchorNonzero : f (0, 0) ≠ 0 := by
    intro hz
    obtain ⟨p, hp, hpz⟩ := hne
    exact hpz (by simp [same p hp, hz])
  have supportEq : grid.filter (fun p => f p != 0) =
      grid.filter (fun p => pattern p != 0) := by
    apply List.filter_congr
    intro p hp
    rw [same p hp]
    by_cases hz : pattern p = 0
    · simp [hz]
    · have hprod : f (0, 0) * pattern p ≠ 0 := fun hzero =>
        (Int.mul_eq_zero.mp hzero).elim anchorNonzero hz
      have hleft : (f (0, 0) * pattern p == 0) = false := by
        cases he : (f (0, 0) * pattern p == 0)
        · rfl
        · exact False.elim (hprod (beq_iff_eq.mp he))
      have hright : (pattern p == 0) = false := by
        cases he : (pattern p == 0)
        · rfl
        · exact False.elim (hz (beq_iff_eq.mp he))
      change (!(f (0, 0) * pattern p == 0)) = (!(pattern p == 0))
      rw [hleft, hright]
  rw [supportEq]
  decide

def occupancy (image : Point → Bool) (p : Point) : Int :=
  if image p then 1 else 0

def pointCount (image : Point → Bool) : Nat :=
  (grid.filter image).length

private theorem sum_sub (points : List Point) (f g : Point → Int) :
    (points.map (fun p => f p - g p)).sum = (points.map f).sum - (points.map g).sum := by
  induction points with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem support_le_total (points : List Point) (first second : Point → Bool) :
    (points.filter (fun p => occupancy first p - occupancy second p != 0)).length ≤
      (points.filter first).length + (points.filter second).length := by
  induction points with
  | nil => simp
  | cons p ps ih =>
    simp only [occupancy] at ih
    cases hp : first p <;> cases hq : second p <;>
      simp [List.filter_cons, occupancy, hp, hq] <;> omega

/-- With these seven directions and this box, images of at most nine points each
are uniquely determined by their line counts. -/
theorem at_most_nine_unique (first second : Point → Bool)
    (hfirst : pointCount first ≤ 9) (hsecond : pointCount second ≤ 9)
    (h : ∀ d ∈ directions, ∀ b : Int,
      lineSum (occupancy first) (d, b) = lineSum (occupancy second) (d, b)) :
    ∀ p ∈ grid, first p = second p := by
  let f : Point → Int := fun p => occupancy first p - occupancy second p
  have hzero : ∀ d ∈ directions, ∀ b : Int, lineSum f (d, b) = 0 := by
    intro d hd b
    unfold f lineSum
    rw [sum_sub]
    exact Int.sub_eq_zero.mpr (h d hd b)
  intro p hp
  by_cases heq : first p = second p
  · exact heq
  · exfalso
    have hpnonzero : f p ≠ 0 := by
      cases hf : first p <;> cases hs : second p <;> simp_all [f, occupancy]
    have hexact := nonzero_kernel_support f hzero ⟨p, hp, hpnonzero⟩
    have hbound := support_le_total grid first second
    change (grid.filter (fun q => f q != 0)).length ≤ pointCount first + pointCount second at hbound
    omega

private theorem sum_occupancy (points : List Point) (image : Point → Bool) :
    (points.map (occupancy image)).sum = Int.ofNat (points.filter image).length := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    cases hp : image p <;> simp [List.filter_cons, occupancy, hp, ih] <;> omega

private theorem lineSum_count (image : Point → Bool) (d : Point) (b : Int) :
    lineSum (occupancy image) (d, b) =
      Int.ofNat (((grid.filter image).map (label d)).count b) := by
  unfold lineSum line
  rw [sum_occupancy, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  simp only [List.filter_filter]
  rw [show (fun p => image p && (label d p == b)) =
      (fun p => (label d p == b) && image p) from
    funext fun p => Bool.and_comm _ _]
  rfl

/-- The published ten-point collision attains the bounded threshold. -/
theorem ten_point_collision_in_grid :
    pointCount red.contains = 10 ∧ pointCount blue.contains = 10 ∧
    (∃ p ∈ grid, red.contains p ≠ blue.contains p) ∧
    ∀ d ∈ directions, ∀ b : Int,
      lineSum (occupancy red.contains) (d, b) =
        lineSum (occupancy blue.contains) (d, b) := by
  have hr : grid.filter red.contains = red := by decide
  have hb : grid.filter blue.contains = blue := by decide
  refine ⟨by decide, by decide, ⟨(0, 0), by decide, by decide⟩, ?_⟩
  intro d hd b
  rw [lineSum_count, lineSum_count, hr, hb]
  exact congrArg Int.ofNat (published_pair.2.2.2.2.2.2.2 d hd b)

#print axioms published_pair
#print axioms kernel_on_grid
#print axioms nonzero_kernel_support
#print axioms at_most_nine_unique
#print axioms ten_point_collision_in_grid
end SparseViewSeven
