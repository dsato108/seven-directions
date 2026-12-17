import Std

/-! Integer projective coordinates and the reduction step at 11. -/
namespace SevenDirections.Mod11

structure Direction where
  x : Int
  y : Int
  primitive : x % 11 ≠ 0 ∨ y % 11 ≠ 0

def det (p q : Direction) : Int := p.x * q.y - q.x * p.y

def swap (p : Direction) : Direction :=
  ⟨p.y, p.x, p.primitive.symm⟩

@[simp] theorem swap_det (p q : Direction) :
    det (swap p) (swap q) = -det p q := by
  simp only [det, swap]
  rw [Int.mul_comm p.y q.x, Int.mul_comm q.y p.x]
  omega

def centered (r : Int) (p : Direction) : Int :=
  p.x - r * p.y

def inFiniteClass (r : Int) (p : Direction) : Bool :=
  centered r p % 11 == 0

def inInfinityClass (p : Direction) : Bool :=
  p.y % 11 == 0

theorem finite_implies_y_unit (r : Int) (p : Direction)
    (h : centered r p % 11 = 0) : p.y % 11 ≠ 0 := by
  intro hy
  have hm : (r * p.y) % 11 = 0 := by
    rw [Int.mul_emod, hy]
    simp
  have hx : p.x % 11 = 0 := by
    simpa [centered, Int.sub_emod, hm] using h
  exact p.primitive.elim (fun hz => hz hx) (fun hz => hz hy)

/-- Apply x/y ↦ ((x/y)-r)/11, dividing both coordinates by 11
    precisely on the class that reduces to r. -/
def zoom (r : Int) (p : Direction) : Direction :=
  if h : centered r p % 11 = 0 then
    ⟨centered r p / 11, p.y, Or.inr (finite_implies_y_unit r p h)⟩
  else
    ⟨centered r p, 11 * p.y, Or.inl h⟩

def zoomScale (r : Int) (p : Direction) : Int :=
  if centered r p % 11 = 0 then 11 else 1

theorem zoom_infinity (r : Int) (p : Direction) :
    inInfinityClass (zoom r p) = !(inFiniteClass r p) := by
  by_cases h : centered r p % 11 = 0
  · simp [zoom, inInfinityClass, inFiniteClass, h, finite_implies_y_unit r p h]
  · simp [zoom, inInfinityClass, inFiniteClass, h]

theorem swap_finite_zero (p : Direction) :
    inFiniteClass 0 (swap p) = inInfinityClass p := by
  simp [inFiniteClass, inInfinityClass, centered, swap]

private theorem scale_x (r : Int) (p : Direction) :
    zoomScale r p * (zoom r p).x = centered r p := by
  by_cases h : centered r p % 11 = 0
  · simp only [zoomScale, zoom, h, if_true, dite_true]
    have hh := Int.emod_add_ediv (centered r p) 11
    omega
  · simp [zoomScale, zoom, h]

private theorem scale_y (r : Int) (p : Direction) :
    zoomScale r p * (zoom r p).y = 11 * p.y := by
  by_cases h : centered r p % 11 = 0 <;> simp [zoomScale, zoom, h]

theorem scaled_zoom_det (r : Int) (p q : Direction) :
    zoomScale r p * zoomScale r q * det (zoom r p) (zoom r q) = 11 * det p q := by
  calc
    _ = (zoomScale r p * (zoom r p).x) * (zoomScale r q * (zoom r q).y) -
        (zoomScale r q * (zoom r q).x) * (zoomScale r p * (zoom r p).y) := by
          simp only [det, Int.mul_sub]
          ac_rfl
    _ = _ := by
      rw [scale_x, scale_x, scale_y, scale_y]
      simp only [centered, det, Int.sub_mul, Int.mul_sub]
      have h₁ : p.x * (11 * q.y) = 11 * (p.x * q.y) := by ac_rfl
      have h₂ : q.x * (11 * p.y) = 11 * (q.x * p.y) := by ac_rfl
      have h₃ : r * p.y * (11 * q.y) = r * q.y * (11 * p.y) := by ac_rfl
      omega

theorem zoom_preserves_distinct (r : Int) (p q : Direction)
    (hne : det p q ≠ 0) : det (zoom r p) (zoom r q) ≠ 0 := by
  intro h
  have hh := scaled_zoom_det r p q
  rw [h, Int.mul_zero] at hh
  omega

theorem zoom_same_class_det (r : Int) (p q : Direction)
    (hp : inFiniteClass r p = true) (hq : inFiniteClass r q = true) :
    11 * det (zoom r p) (zoom r q) = det p q := by
  have he₁ : centered r p % 11 = 0 := by simpa [inFiniteClass] using hp
  have he₂ : centered r q % 11 = 0 := by simpa [inFiniteClass] using hq
  have hh := scaled_zoom_det r p q
  simp only [zoomScale, he₁, he₂, if_true] at hh
  omega

theorem zoom_same_class_decreases (r : Int) (p q : Direction)
    (hp : inFiniteClass r p = true) (hq : inFiniteClass r q = true)
    (hne : det p q ≠ 0) :
    (det (zoom r p) (zoom r q)).natAbs < (det p q).natAbs := by
  have h := zoom_same_class_det r p q hp hq
  have ha := congrArg Int.natAbs h
  rw [Int.natAbs_mul] at ha
  omega


abbrev Configuration := Fin 7 → Direction

def Distinct (p : Configuration) : Prop :=
  ∀ i j, i ≠ j → det (p i) (p j) ≠ 0

def classSize (p : Configuration) (test : Direction → Bool) : Nat :=
  ((List.finRange 7).filter fun i => test (p i)).length

def Balanced (p : Configuration) : Prop :=
  classSize p inInfinityClass ≤ 3 ∧ ∀ r : Int, classSize p (inFiniteClass r) ≤ 3

/-- A common projective change is a composition of inversions and zooms. -/
inductive Reaches : Configuration → Configuration → Prop
  | refl (p : Configuration) : Reaches p p
  | swapThen {p q : Configuration} : Reaches (swap ∘ p) q → Reaches p q
  | zoomThen {p q : Configuration} (r : Int) : Reaches (zoom r ∘ p) q → Reaches p q

private theorem length_filter_complement {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter fun a => !(f a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp only [List.filter_cons, h, Bool.not_true, Bool.not_false,
      if_true, if_false, Bool.false_eq_true, List.length_cons] <;> omega

private theorem classSize_complement (p : Configuration) (f : Direction → Bool) :
    classSize p f + classSize p (fun d => !(f d)) = 7 := by
  simpa [classSize] using length_filter_complement (List.finRange 7) (fun i => f (p i))

private theorem filter_length_mono {α : Type} (l : List α) (f g : α → Bool)
    (hfg : ∀ x, f x = true → g x = true) :
    (l.filter f).length ≤ (l.filter g).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hf : f x with
    | false =>
      cases hg : g x <;> simp [hf, hg] <;> omega
    | true =>
      simpa [hf, hfg x hf] using ih

private theorem zoom_infinity_count (p : Configuration) (r : Int)
    (hc : 4 ≤ classSize p (inFiniteClass r)) :
    classSize (zoom r ∘ p) inInfinityClass ≤ 3 := by
  have h := classSize_complement p (inFiniteClass r)
  have he : classSize (zoom r ∘ p) inInfinityClass =
      classSize p (fun d => !(inFiniteClass r d)) := by
    simp [classSize, Function.comp_def, zoom_infinity]
  omega

private theorem zoom_finite_from_old (r s : Int) (p : Direction)
    (h : inFiniteClass s (zoom r p) = true) : inFiniteClass r p = true := by
  have hy := finite_implies_y_unit s (zoom r p) (by simpa [inFiniteClass] using h)
  have hn : inInfinityClass (zoom r p) = false := by
    simp [inInfinityClass, hy]
  rw [zoom_infinity] at hn
  simpa using hn

private theorem swapped_infinity_count (p : Configuration)
    (hc : 4 ≤ classSize p inInfinityClass) :
    classSize (swap ∘ p) inInfinityClass ≤ 3 := by
  have h := classSize_complement p inInfinityClass
  have hm : classSize (swap ∘ p) inInfinityClass ≤
      classSize p (fun d => !(inInfinityClass d)) := by
    apply filter_length_mono
    intro i hi
    have hx : (p i).x % 11 = 0 := by simpa [inInfinityClass, swap] using hi
    have hy : (p i).y % 11 ≠ 0 :=
      (p i).primitive.elim (fun hz => False.elim (hz hx)) id
    simp [inInfinityClass, hy]
  omega

private theorem two_indices (p : Configuration) (test : Direction → Bool)
    (h : 4 ≤ classSize p test) :
    ∃ i j, i ≠ j ∧ test (p i) = true ∧ test (p j) = true := by
  let l := (List.finRange 7).filter fun i => test (p i)
  have hlen : 4 ≤ l.length := h
  have hn : l.Nodup := List.Nodup.sublist (List.filter_sublist)
    (by decide : (List.finRange 7).Nodup)
  have hex : ∃ i j tail, l = i :: j :: tail := by
    generalize he : l = xs at hlen ⊢
    cases xs with
    | nil => simp at hlen
    | cons i rest =>
      cases rest with
      | nil => simp at hlen
      | cons j tail => exact ⟨i, j, tail, rfl⟩
  obtain ⟨i, j, tail, he⟩ := hex
  have hij : i ≠ j := by
    rw [he, List.nodup_cons] at hn
    intro hij
    apply hn.1
    simp [hij]
  have get (k : Fin 7) (hk : k ∈ l) : test (p k) = true :=
    (List.mem_filter.mp hk).2
  exact ⟨i, j, hij, get i (by simp [he]), get j (by simp [he])⟩

private def CrowdedBound (n : Nat) (p : Configuration) : Prop :=
  ∀ r, 4 ≤ classSize p (inFiniteClass r) →
    ∀ i j, i ≠ j → inFiniteClass r (p i) = true → inFiniteClass r (p j) = true →
      (det (p i) (p j)).natAbs ≤ n

private theorem mem_finRange_seven (i : Fin 7) : i ∈ List.finRange 7 := by
  obtain ⟨v, hv⟩ := i
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  rcases h with h | h | h | h | h | h | h <;> subst v
  · exact (by decide : (0 : Fin 7) ∈ List.finRange 7)
  · exact (by decide : (1 : Fin 7) ∈ List.finRange 7)
  · exact (by decide : (2 : Fin 7) ∈ List.finRange 7)
  · exact (by decide : (3 : Fin 7) ∈ List.finRange 7)
  · exact (by decide : (4 : Fin 7) ∈ List.finRange 7)
  · exact (by decide : (5 : Fin 7) ∈ List.finRange 7)
  · exact (by decide : (6 : Fin 7) ∈ List.finRange 7)

private theorem nat_le_sum_of_mem {k : Nat} {l : List Nat} (h : k ∈ l) :
    k ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with he | ht
    · simp [he]
    · have := ih ht
      simp only [List.sum_cons]
      omega

private theorem finite_bound_exists (p : Configuration) : ∃ n, CrowdedBound n p := by
  let bound := ((List.finRange 7).flatMap fun i =>
    (List.finRange 7).map fun j => (det (p i) (p j)).natAbs).sum
  refine ⟨bound, ?_⟩
  intro _ _ i j _ _ _
  have member : (det (p i) (p j)).natAbs ∈
      (List.finRange 7).flatMap (fun i =>
        (List.finRange 7).map fun j => (det (p i) (p j)).natAbs) := by
    apply List.mem_flatMap.mpr
    refine ⟨i, mem_finRange_seven i, ?_⟩
    exact List.mem_map.mpr ⟨j, mem_finRange_seven j, rfl⟩
  exact nat_le_sum_of_mem member

private theorem balance_from_bound (n : Nat) (p : Configuration)
    (hb : CrowdedBound n p) (hd : Distinct p)
    (hi : classSize p inInfinityClass ≤ 3) :
    ∃ q, Reaches p q ∧ Balanced q ∧ Distinct q := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases hf : ∀ r : Int, classSize p (inFiniteClass r) ≤ 3
    · exact ⟨p, .refl p, ⟨hi, hf⟩, hd⟩
    · have hx : ∃ r : Int, 4 ≤ classSize p (inFiniteClass r) := by
        apply Classical.byContradiction
        intro hn
        apply hf
        intro r
        have hnr : ¬ 4 ≤ classSize p (inFiniteClass r) := fun h => hn ⟨r, h⟩
        omega
      obtain ⟨r, hc⟩ := hx
      obtain ⟨i, j, hij, hpi, hpj⟩ := two_indices p (inFiniteClass r) hc
      have hn : 0 < n := by
        have hne := hd i j hij
        have hbound := hb r hc i j hij hpi hpj
        have hpos : 0 < (det (p i) (p j)).natAbs := by omega
        omega
      let p' : Configuration := zoom r ∘ p
      have hb' : CrowdedBound (n - 1) p' := by
        intro s _ i j hij hpi hpj
        have hoi := zoom_finite_from_old r s (p i) hpi
        have hoj := zoom_finite_from_old r s (p j) hpj
        have hdec := zoom_same_class_decreases r (p i) (p j) hoi hoj (hd i j hij)
        have hbound := hb r hc i j hij hoi hoj
        change (det (zoom r (p i)) (zoom r (p j))).natAbs ≤ n - 1
        omega
      have hd' : Distinct p' := fun i j h => zoom_preserves_distinct r (p i) (p j) (hd i j h)
      obtain ⟨q, hr, hq, hqd⟩ := ih (n - 1) (by omega) p' hb' hd' (zoom_infinity_count p r hc)
      exact ⟨q, .zoomThen r hr, hq, hqd⟩

/-- Seven distinct directions can be made to have no residue class larger than three. -/
theorem balanced_representatives (p : Configuration) (hd : Distinct p) :
    ∃ q, Reaches p q ∧ Balanced q ∧ Distinct q := by
  by_cases hi : classSize p inInfinityClass ≤ 3
  · obtain ⟨n, hn⟩ := finite_bound_exists p
    exact balance_from_bound n p hn hd hi
  · let p' : Configuration := swap ∘ p
    have hd' : Distinct p' := by
      intro i j h
      change det (swap (p i)) (swap (p j)) ≠ 0
      rw [swap_det]
      have := hd i j h
      omega
    obtain ⟨n, hn⟩ := finite_bound_exists p'
    obtain ⟨q, hr, hq, hqd⟩ := balance_from_bound n p' hn hd' (swapped_infinity_count p (by omega))
    exact ⟨q, .swapThen hr, hq, hqd⟩


/-- Remove common factors of 11 from a nonzero integer pair. -/
theorem primitive_representative (x y : Int) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ p : Direction, ∃ k : Int, k ≠ 0 ∧ x = k * p.x ∧ y = k * p.y := by
  classical
  have find (n : Nat) (x y : Int) (hsize : x.natAbs + y.natAbs = n)
      (hne : x ≠ 0 ∨ y ≠ 0) :
      ∃ p : Direction, ∃ k : Int, k ≠ 0 ∧ x = k * p.x ∧ y = k * p.y := by
    induction n using Nat.strongRecOn generalizing x y with
    | ind n ih =>
      by_cases h : x % 11 ≠ 0 ∨ y % 11 ≠ 0
      · exact ⟨⟨x, y, h⟩, 1, by decide, by simp, by simp⟩
      · have hx : x % 11 = 0 := by
          by_cases hx : x % 11 = 0
          · exact hx
          · exact False.elim (h (.inl hx))
        have hy : y % 11 = 0 := by
          by_cases hy : y % 11 = 0
          · exact hy
          · exact False.elim (h (.inr hy))
        have xdiv : 11 * (x / 11) = x := by
          have := Int.emod_add_ediv x 11
          omega
        have ydiv : 11 * (y / 11) = y := by
          have := Int.emod_add_ediv y 11
          omega
        have hd : x / 11 ≠ 0 ∨ y / 11 ≠ 0 := by
          rcases hne with hx' | hy'
          · exact .inl (by omega)
          · exact .inr (by omega)
        have hxabs := congrArg Int.natAbs xdiv
        have hyabs := congrArg Int.natAbs ydiv
        rw [Int.natAbs_mul] at hxabs hyabs
        have hlt : (x / 11).natAbs + (y / 11).natAbs < n := by
          have hp : 0 < (x / 11).natAbs + (y / 11).natAbs := by
            rcases hd with hx' | hy' <;> omega
          omega
        obtain ⟨p, k, hk, hpx, hpy⟩ := ih _ hlt (x / 11) (y / 11) rfl hd
        exact ⟨p, 11 * k, by omega, by rw [Int.mul_assoc, ← hpx, xdiv],
          by rw [Int.mul_assoc, ← hpy, ydiv]⟩
  exact find _ x y rfl hne

/-- Any seven pairwise distinct directions given by integer homogeneous
    coordinates admit a common change of coordinates with balanced reductions. -/
theorem balance_integer_coordinates (x y : Fin 7 → Int)
    (hd : ∀ i j, i ≠ j → x i * y j - x j * y i ≠ 0) :
    ∃ p q : Configuration,
      (∀ i, ∃ k : Int, k ≠ 0 ∧ x i = k * (p i).x ∧ y i = k * (p i).y) ∧
      Reaches p q ∧ Balanced q ∧ Distinct q := by
  classical
  have raw (i : Fin 7) : x i ≠ 0 ∨ y i ≠ 0 := by
    let j : Fin 7 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases h : i = 0 <;> simp [j, h]
    by_cases hx : x i = 0
    · right
      intro hy
      apply hd i j hij
      simp [hx, hy]
    · exact .inl hx
  let p (i : Fin 7) := Classical.choose (primitive_representative (x i) (y i) (raw i))
  have hp (i : Fin 7) : ∃ k : Int, k ≠ 0 ∧ x i = k * (p i).x ∧ y i = k * (p i).y :=
    Classical.choose_spec (primitive_representative (x i) (y i) (raw i))
  have hpd : Distinct p := by
    intro i j hij hv
    obtain ⟨ki, _, hxi, hyi⟩ := hp i
    obtain ⟨kj, _, hxj, hyj⟩ := hp j
    apply hd i j hij
    rw [hxi, hyi, hxj, hyj]
    calc
      _ = ki * kj * det (p i) (p j) := by
        simp only [det, Int.mul_sub]
        ac_rfl
      _ = 0 := by simp [hv]
  obtain ⟨q, hr, hb, hqd⟩ := balanced_representatives p hpd
  exact ⟨p, q, hp, hr, hb, hqd⟩

#print axioms balanced_representatives
#print axioms balance_integer_coordinates

end SevenDirections.Mod11
