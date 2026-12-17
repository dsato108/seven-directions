import SevenDirections_Uniqueness
import SparseViewSeven

namespace SevenDirections.SharpThreshold

open SevenDirections.GeometricSeparator (dot)
open SevenDirections.MomentRank (Point)

private abbrev Pixel := ℤ × ℤ

def projectionCount (x y : ℤ) (A : Finset Pixel) (t : ℤ) : ℕ :=
  (A.filter fun p => x*p.1+y*p.2=t).card

private def ratPixel : Pixel ↪ Point where
  toFun p := (p.1,p.2)
  inj' := by
    intro a b h
    apply Prod.ext
    · have he : (a.1 : ℚ) = (b.1 : ℚ) := congrArg Prod.fst h
      exact_mod_cast he
    · have he : (a.2 : ℚ) = (b.2 : ℚ) := congrArg Prod.snd h
      exact_mod_cast he

private theorem dot_ratPixel (x y : ℤ) (p : Pixel) :
    dot (x : ℚ) (y : ℚ) (ratPixel p) = ((x*p.1+y*p.2 : ℤ) : ℚ) := by
  simp [dot,ratPixel,Int.cast_add,Int.cast_mul]

private theorem rational_filter_integer (A : Finset Pixel) (x y t : ℤ) :
    ((A.map ratPixel).filter (fun p => dot (x : ℚ) (y : ℚ) p = (t : ℚ))).card =
      projectionCount x y A t := by
  have he : (A.map ratPixel).filter (fun p => dot (x : ℚ) (y : ℚ) p = (t : ℚ)) =
      (A.filter fun p => x*p.1+y*p.2=t).map ratPixel := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hp⟩
      rw [dot_ratPixel] at hp
      exact ⟨q,⟨hq,by exact_mod_cast hp⟩,rfl⟩
    · rintro ⟨q,⟨hq,hp⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,by rw [dot_ratPixel,hp]⟩
  rw [he,Finset.card_map,projectionCount]

private theorem rational_filter_empty (A : Finset Pixel) (x y : ℤ) (t : ℚ)
    (ht : ¬ ∃ z : ℤ, (z : ℚ) = t) :
    (A.map ratPixel).filter (fun p => dot (x : ℚ) (y : ℚ) p = t) = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨⟨q,_,rfl⟩,hq⟩ := Finset.mem_filter.mp hp |>.imp_left Finset.mem_map.mp
  exact ht ⟨x*q.1+y*q.2,(dot_ratPixel x y q).symm.trans hq⟩

/-- The grid-independent uniqueness theorem in integer pixel coordinates. -/
theorem integer_unique (x y : Fin 7 → ℤ)
    (hd : ∀ i j, i ≠ j → x i*y j-x j*y i ≠ 0)
    (A B : Finset Pixel) (hA : A.card ≤ 9) (hB : B.card ≤ 9)
    (hcounts : ∀ i t, projectionCount (x i) (y i) A t = projectionCount (x i) (y i) B t) :
    A = B := by
  apply Finset.map_injective ratPixel
  apply SevenDirections.Uniqueness.at_most_nine_unique_of_counts x y hd
  · simpa using hA
  · simpa using hB
  · intro i t
    by_cases ht : ∃ z : ℤ, (z : ℚ) = t
    · obtain ⟨z,rfl⟩ := ht
      rw [rational_filter_integer,rational_filter_integer]
      exact hcounts i z
    · rw [rational_filter_empty A (x i) (y i) t ht,rational_filter_empty B (x i) (y i) t ht]

private def direction (i : Fin 7) : Pixel :=
  SparseViewSeven.directions[i.val]'(by simpa only [SparseViewSeven.published_pair.1] using i.isLt)

def normalX (i : Fin 7) : ℤ := -(direction i).2
def normalY (i : Fin 7) : ℤ := (direction i).1

private theorem distinct_normals :
    ∀ i j, i ≠ j → normalX i * normalY j - normalX j * normalY i ≠ 0 := by decide

private theorem projectionCount_list (l : List Pixel) (hl : l.Nodup) (i : Fin 7) (t : ℤ) :
    projectionCount (normalX i) (normalY i) l.toFinset t =
      (l.map (SparseViewSeven.label (direction i))).count t := by
  let p (q : Pixel) := SparseViewSeven.label (direction i) q == t
  have h : (l.toFinset.filter (fun q => normalX i*q.1+normalY i*q.2=t)) = (l.filter p).toFinset := by
    rw [List.toFinset_filter]
    ext q
    have he : normalX i*q.1+normalY i*q.2 = SparseViewSeven.label (direction i) q := by
      simp [normalX,normalY,SparseViewSeven.label]
      ring
    simp [p,he]
  rw [projectionCount,h,List.toFinset_card_of_nodup (hl.filter p),List.count_eq_countP,
    List.countP_map,List.countP_eq_length_filter]
  rfl

abbrev Box := SparseViewSeven.grid.toFinset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 600000 in
/-- The published directions and the 9 by 12 grid attain the universal lower bound. -/
theorem ten_point_collision :
    ∃ A B : Finset Pixel, A ⊆ Box ∧ B ⊆ Box ∧ A.card = 10 ∧ B.card = 10 ∧ A ≠ B ∧
      ∀ i t, projectionCount (normalX i) (normalY i) A t = projectionCount (normalX i) (normalY i) B t := by
  refine ⟨SparseViewSeven.red.toFinset,SparseViewSeven.blue.toFinset,by decide,by decide,
    by decide,by decide,by decide,?_⟩
  intro i t
  rw [projectionCount_list _ SparseViewSeven.published_pair.2.2.2.2.1,
    projectionCount_list _ SparseViewSeven.published_pair.2.2.2.2.2.1]
  exact SparseViewSeven.published_pair.2.2.2.2.2.2.2 _ (List.getElem_mem _) t

/-- Ten is the least common size of two distinct binary images with equal
    projections in the published seven directions on the 9 by 12 grid. -/
theorem minimum_competing_size : IsLeast
    {n : ℕ | ∃ A B : Finset Pixel, A ⊆ Box ∧ B ⊆ Box ∧ A.card = n ∧ B.card = n ∧ A ≠ B ∧
      ∀ i t, projectionCount (normalX i) (normalY i) A t = projectionCount (normalX i) (normalY i) B t}
    10 := by
  refine ⟨ten_point_collision,?_⟩
  rintro n ⟨A,B,_,_,hA,hB,hne,hcounts⟩
  by_contra hn
  exact hne (integer_unique normalX normalY distinct_normals A B (by omega) (by omega) hcounts)

/-- The minimum over all seven lattice directions and all finite subsets
    of the integer plane. This is the invariant n(2,7) in the manuscript. -/
theorem minimum_competing_size_in_plane : IsLeast
    {n : ℕ | ∃ x y : Fin 7 → ℤ,
      (∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) ∧
      ∃ A B : Finset (ℤ × ℤ), A.card = n ∧ B.card = n ∧ A ≠ B ∧
        ∀ i t, projectionCount (x i) (y i) A t = projectionCount (x i) (y i) B t}
    10 := by
  constructor
  · obtain ⟨A, B, _, _, hA, hB, hne, hcounts⟩ := ten_point_collision
    exact ⟨normalX, normalY, distinct_normals, A, B, hA, hB, hne, hcounts⟩
  · rintro n ⟨x, y, hd, A, B, hA, hB, hne, hcounts⟩
    by_contra hn
    exact hne (integer_unique x y hd A B (by omega) (by omega) hcounts)

#print axioms integer_unique
#print axioms ten_point_collision
#print axioms minimum_competing_size
#print axioms minimum_competing_size_in_plane

end SevenDirections.SharpThreshold
