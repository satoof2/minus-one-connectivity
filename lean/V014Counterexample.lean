import V015Spec

namespace MinusOne.V014
open V015 MatrixRounding

def PositiveMargins (x : Table I J K) : Prop :=
  (∀ j k, 0 < axisSum I (fun i => x i j k)) ∧
  (∀ i k, 0 < axisSum J (fun j => x i j k)) ∧
  (∀ i j, 0 < axisSum K (fun k => x i j k))

/-- The target proposition for the fixed rectangular example. -/
def CounterexampleAt12 : Prop :=
  ∃ x y : Table 96 96 144, Prefix.Nonnegative x ∧ Prefix.Nonnegative y ∧
    Prefix.SameMargins x y ∧ PositiveMargins x ∧ PositiveMargins y ∧
    ∀ ms, replay x ms = some y → ¬ PeakLE x ms 1

private theorem sum_mono {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    axisSum n f ≤ axisSum n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last n))

private theorem entry_le_sum {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ axisSum n f := by
  rw [← axisSum_ite_eq j (f j)]
  apply sum_mono
  intro i
  split <;> rename_i e
  · subst i; exact Int.le_refl _
  · exact h i

private theorem sum_nonneg {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ axisSum n f := by
  simpa only [axisSum_zero] using sum_mono (f := fun _ => 0) h

theorem safe_of_deficit_le_one {x : Table I J K} (hd : deficit x ≤ 1) : Safe x := by
  let d := fun i j k => max 0 (-(x i j k))
  have hk (i j k) := entry_le_sum (f := d i j) (fun _ => Int.le_max_left ..) k
  have hj (i j) := entry_le_sum (f := fun j => axisSum K (d i j))
    (fun _ => sum_nonneg (fun _ => Int.le_max_left ..)) j
  have hi (i) := entry_le_sum (f := fun i => axisSum J (fun j => axisSum K (d i j)))
    (fun _ => sum_nonneg (fun _ => sum_nonneg (fun _ => Int.le_max_left ..))) i
  intro i j k
  have bound := Int.le_trans (hk i j k) (Int.le_trans (hj i j) (hi i))
  change (axisSum I (fun i => axisSum J (fun j => axisSum K (d i j)))).toNat ≤ 1 at hd
  have neg : -(x i j k) ≤ d i j k := Int.le_max_right ..
  omega

theorem replay_of_peak_le_one {x : Table I J K} {ms} (h : PeakLE x ms 1) :
    replay x ms = some (stateAt x ms ms.length) := by
  induction ms generalizing x with
  | nil => simp [replay, stateAt, safe_of_deficit_le_one (by simpa [stateAt] using h 0 (by simp))]
  | cons m ms ih =>
    have hs : Safe x := safe_of_deficit_le_one (by simpa [stateAt] using h 0 (by simp))
    have ht : PeakLE (m.apply x) ms 1 := by
      intro t hlen
      simpa [stateAt] using h (t+1) (by simpa using hlen)
    simpa [replay, hs, stateAt] using ih ht

/-- The first crossing can overshoot the threshold by at most stepSize - 1. -/
theorem first_crossing (v : Nat → Nat) {last threshold stepSize : Nat}
    (start : v 0 < threshold) (finish : threshold ≤ v last)
    (step : ∀ t, t < last → v (t+1) ≤ v t + stepSize) :
    ∃ t, t ≤ last ∧ (∀ s, s < t → v s < threshold) ∧
      threshold ≤ v t ∧ v t < threshold + stepSize := by
  induction last using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ threshold ≤ v j
    · obtain ⟨j, hj, high⟩ := earlier
      obtain ⟨t, ht, rest⟩ := ih j hj high (fun i hi => step i (by omega))
      exact ⟨t, by omega, rest⟩
    · have low : ∀ j, j < n → v j < threshold := by
        intro j hj
        by_cases high : threshold ≤ v j
        · exact False.elim (earlier ⟨j, hj, high⟩)
        · omega
      cases n with
      | zero => omega
      | succ n =>
        have := low n (by omega)
        have := step n (by omega)
        exact ⟨n+1, Nat.le_refl _, low, finish, by omega⟩

def cellSum (x : Table I J K) : Int :=
  axisSum I fun i => axisSum J fun j => axisSum K (x i j)

private theorem swap_axes (f : Fin n → Fin m → Int) :
    (axisSum n fun i => axisSum m (f i)) = axisSum m (fun j => axisSum n fun i => f i j) := by
  induction n with
  | zero => simp [axisSum, axisSum_zero]
  | succ n ih =>
    simp only [axisSum, axisSum_add]
    rw [ih]

private theorem expand_weight (x : Table I J K) (f : Fin I → Fin J → Int)
    (p : Fin I → Fin K → Int) (q : Fin J → Fin K → Int) :
    cellSum (fun i j k => (f i j - p i k + q j k) * x i j k) =
      (axisSum I fun i => axisSum J fun j => f i j * axisSum K (x i j)) -
      (axisSum I fun i => axisSum K fun k => p i k * axisSum J fun j => x i j k) +
      (axisSum J fun j => axisSum K fun k => q j k * axisSum I fun i => x i j k) := by
  have row (i : Fin I) :
      (axisSum J fun j => axisSum K fun k => p i k * x i j k) =
        axisSum K (fun k => p i k * axisSum J fun j => x i j k) := by
    rw [swap_axes (fun j k => p i k * x i j k)]
    simp only [axisSum_mul_left]
  have col :
      (axisSum I fun i => axisSum J fun j => axisSum K fun k => q j k * x i j k) =
      axisSum J (fun j => axisSum K fun k => q j k * axisSum I fun i => x i j k) := by
    rw [swap_axes (fun i j => axisSum K fun k => q j k * x i j k)]
    apply congrArg (axisSum J)
    funext j
    rw [swap_axes (fun i k => q j k * x i j k)]
    simp only [axisSum_mul_left]
  simp only [cellSum, Int.add_mul, Int.sub_mul, axisSum_add, axisSum_sub,
    axisSum_mul_left, row, col]

theorem weighted_sum_of_sameMargins {x y : Table I J K} (h : Prefix.SameMargins x y)
    (f : Fin I → Fin J → Int) (p : Fin I → Fin K → Int) (q : Fin J → Fin K → Int) :
    cellSum (fun i j k => (f i j - p i k + q j k) * x i j k) =
    cellSum (fun i j k => (f i j - p i k + q j k) * y i j k) := by
  simp only [expand_weight, h.1, h.2.1, h.2.2]

private theorem cellSum_mono {x y : Table I J K} (h : ∀ i j k, x i j k ≤ y i j k) :
    cellSum x ≤ cellSum y :=
  sum_mono fun i => sum_mono fun j => sum_mono (h i j)

theorem leakage_bound (x w : Table I J K) (hw : ∀ i j k, 0 ≤ w i j k ∧ w i j k ≤ 4)
    (balance : cellSum (fun i j k => w i j k * x i j k) = 0) :
    cellSum (fun i j k => if 0 < w i j k then max (x i j k) (-x i j k) else 0)
      ≤ 5 * (deficit x : Int) := by
  have bound := cellSum_mono (x := fun i j k =>
      if 0 < w i j k then max (x i j k) (-x i j k) else 0)
    (y := fun i j k => w i j k * x i j k + 5 * max 0 (-x i j k)) (by
      intro i j k
      have range := hw i j k
      have cases : w i j k = 0 ∨ w i j k = 1 ∨ w i j k = 2 ∨ w i j k = 3 ∨ w i j k = 4 := by omega
      rcases cases with h | h | h | h | h <;> simp [h] <;> omega)
  unfold cellSum at balance bound
  simp only [axisSum_add, axisSum_mul_left, balance, Int.zero_add] at bound
  exact Int.le_trans bound (by unfold deficit; omega)

def magnitude (v : Int) : Int := max v (-v)

private theorem magnitude_sum (f : Fin n → Int) :
    magnitude (axisSum n f) ≤ axisSum n (fun i => magnitude (f i)) := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have h := ih (fun i => f i.castSucc)
    simp only [axisSum, magnitude] at *
    omega

private theorem magnitude_mul (a b : Int) :
    magnitude (a*b) = magnitude a * magnitude b := by
  have eq (v : Int) : magnitude v = (v.natAbs : Int) := by unfold magnitude; omega
  simp only [eq, Int.natAbs_mul, Int.natCast_mul]

/-- Sum of absolute edge residuals, for an arbitrary finite family of edges. -/
theorem residual_bound (x w : Table I J K) (r : Fin E → Table I J K)
    (hw : ∀ i j k, 0 ≤ w i j k ∧ w i j k ≤ 4)
    (balance : cellSum (fun i j k => w i j k * x i j k) = 0)
    (load : ∀ i j k, (axisSum E fun e => magnitude (r e i j k)) ≤
      (if 0 < w i j k then 2 else 0)) :
    (axisSum E fun e => magnitude (cellSum fun i j k => r e i j k * x i j k))
      ≤ 10 * (deficit x : Int) := by
  have triangle (v : Table I J K) : magnitude (cellSum v) ≤
      cellSum (fun i j k => magnitude (v i j k)) := by
    apply Int.le_trans (magnitude_sum _)
    apply sum_mono
    intro i
    apply Int.le_trans (magnitude_sum _)
    exact sum_mono fun j => magnitude_sum (v i j)
  have reorder (v : Fin E → Table I J K) :
      (axisSum E fun e => cellSum (v e)) = cellSum (fun i j k => axisSum E fun e => v e i j k) := by
    unfold cellSum
    rw [swap_axes]
    apply congrArg (axisSum I)
    funext i
    rw [swap_axes]
    apply congrArg (axisSum J)
    funext j
    exact swap_axes _
  have h := sum_mono fun e => triangle (fun i j k => r e i j k * x i j k)
  rw [reorder] at h
  simp only [magnitude_mul, axisSum_mul_right] at h
  have entry (i j k) := Int.mul_le_mul_of_nonneg_right (load i j k)
    (show 0 ≤ magnitude (x i j k) by unfold magnitude; omega)
  have bound := cellSum_mono (x := fun i j k =>
      (axisSum E fun e => magnitude (r e i j k)) * magnitude (x i j k))
    (y := fun i j k => 2 * (if 0 < w i j k then magnitude (x i j k) else 0)) (by
      intro i j k
      by_cases pos : 0 < w i j k <;> simpa [pos] using entry i j k)
  have combined := Int.le_trans h bound
  have leak := leakage_bound x w hw balance
  simp only [cellSum, axisSum_mul_left, magnitude] at combined
  simp only [cellSum, magnitude] at leak ⊢
  omega

abbrev Cell (I J K : Nat) := Fin I × Fin J × Fin K

def atCell (x : Table I J K) (c : Cell I J K) : Int := x c.1 c.2.1 c.2.2

def faceCoeff (c : Cell I J K) (i : Fin I) (j : Fin J) (k : Fin K) : Int :=
  if i = c.1 ∧ j = c.2.1 ∧ k = c.2.2 then 1 else 0

def pairing (a x : Table I J K) : Int := cellSum fun i j k => a i j k * x i j k

private theorem pairing_face (x : Table I J K) (c : Cell I J K) :
    pairing (faceCoeff c) x = atCell x c := by
  have entry (i j k) : faceCoeff c i j k * x i j k =
      (if i = c.1 then if j = c.2.1 then if k = c.2.2 then atCell x c else 0 else 0 else 0) := by
    by_cases hi : i = c.1 <;> by_cases hj : j = c.2.1 <;> by_cases hk : k = c.2.2 <;>
      simp [faceCoeff, atCell, hi, hj, hk]
  simp only [pairing, cellSum, entry]
  have inner (i j) : (axisSum K fun k => if i = c.1 then if j = c.2.1 then
      if k = c.2.2 then atCell x c else 0 else 0 else 0) =
      if i = c.1 then if j = c.2.1 then atCell x c else 0 else 0 := by
    by_cases hi : i = c.1 <;> by_cases hj : j = c.2.1 <;>
      simp [hi, hj, axisSum_zero, axisSum_ite_eq]
  have middle (i) : (axisSum J fun j => if i = c.1 then if j = c.2.1 then atCell x c else 0 else 0) =
      if i = c.1 then atCell x c else 0 := by
    by_cases hi : i = c.1 <;> simp [hi, axisSum_zero, axisSum_ite_eq]
  simp only [inner, middle, axisSum_ite_eq]

def edgeResidual (ell : Fin E → Table I J K) (u l : Fin E → Cell I J K)
    (e : Fin E) (i : Fin I) (j : Fin J) (k : Fin K) : Int :=
  ell e i j k - faceCoeff (u e) i j k - faceCoeff (l e) i j k

theorem pairing_edgeResidual (x : Table I J K) (ell : Fin E → Table I J K)
    (u l : Fin E → Cell I J K) (e : Fin E) :
    pairing (edgeResidual ell u l e) x =
      pairing (ell e) x - atCell x (u e) - atCell x (l e) := by
  simp only [← pairing_face, pairing, cellSum, edgeResidual, Int.sub_mul, axisSum_sub]

/-- U belongs at value ≤ 0, L at value ≥ scale. Count the edge if the labels differ. -/
def cutEdge (scale upper lower : Int) : Int :=
  if upper ≤ 0 then (if scale ≤ lower then 0 else 1)
  else (if scale ≤ lower then 1 else 0)

theorem boundary_bound (x w : Table I J K) (ell : Fin E → Table I J K)
    (u l : Fin E → Cell I J K) (scale : Int)
    (hw : ∀ i j k, 0 ≤ w i j k ∧ w i j k ≤ 4)
    (balance : pairing w x = 0) (edgeSum : ∀ e, pairing (ell e) x = scale)
    (load : ∀ i j k, (axisSum E fun e => magnitude (edgeResidual ell u l e i j k)) ≤
      (if 0 < w i j k then 2 else 0)) :
    (axisSum E fun e => cutEdge scale (atCell x (u e)) (atCell x (l e))) ≤
      10 * (deficit x : Int) := by
  apply Int.le_trans _ (residual_bound x w (edgeResidual ell u l) hw balance load)
  apply sum_mono
  intro e
  change _ ≤ magnitude (pairing (edgeResidual ell u l e) x)
  rw [pairing_edgeResidual, edgeSum]
  unfold cutEdge magnitude
  split <;> split <;> omega

/-- Apply both boundary estimates at the very same prefix selected by first crossing. -/
theorem peak_not_le_one_of_boundary (x : Table I J K) (ms : List (Move I J K))
    (size : Table I J K → Nat) (boundary : Table I J K → Int)
    (start : size (stateAt x ms 0) < 144)
    (finish : 144 ≤ size (stateAt x ms ms.length))
    (step : ∀ t, t < ms.length →
      size (stateAt x ms (t+1)) ≤ size (stateAt x ms t) + 8)
    (lower : ∀ z, 144 ≤ size z → size z ≤ 151 → 12 ≤ boundary z)
    (upper : ∀ t, t ≤ ms.length →
      boundary (stateAt x ms t) ≤ 10 * (deficit (stateAt x ms t) : Int)) :
    ¬ PeakLE x ms 1 := by
  obtain ⟨t, ht, _, hlo, hhi⟩ :=
    first_crossing (fun t => size (stateAt x ms t)) start finish step
  have bl := lower _ hlo (by omega)
  have bu := upper t ht
  intro peak
  have hd := peak t ht
  omega

#print axioms peak_not_le_one_of_boundary
#print axioms pairing_edgeResidual
#print axioms boundary_bound

#print axioms residual_bound

#print axioms weighted_sum_of_sameMargins
#print axioms leakage_bound

#print axioms safe_of_deficit_le_one
#print axioms replay_of_peak_le_one
#print axioms first_crossing

namespace Torus12

abbrev Vertex := Fin 12 × Fin 12
abbrev FaceCell := Cell 96 96 144

private def color (v : Vertex) := (v.1.val + v.2.val) % 3
/-- Within a color, scanning by x then y gives four vertices per x. -/
private def rank (v : Vertex) : Fin 48 := ⟨4*v.1.val + v.2.val/3, by omega⟩

def faceCell (upper : Bool) (s : Fin 144) : FaceCell :=
  let x : Fin 12 := ⟨s.val / 12, by omega⟩
  let y : Fin 12 := ⟨s.val % 12, by omega⟩
  let v : Vertex := (x,y)
  let next : Vertex := if upper then (x+1,y) else (x,y+1)
  let diag : Vertex := (x+1,y+1)
  let vertex := fun c => if color v = c then v else if color next = c then next else diag
  (⟨(rank (vertex 0)).val, by omega⟩,
   ⟨48 + (rank (vertex 1)).val, by omega⟩, ⟨(rank (vertex 2)).val, by omega⟩)

def faceList (upper : Bool) := (List.finRange 144).map (faceCell upper)
def faces := faceList true ++ faceList false

def endpoint (upper : Bool) : Table 96 96 144 := fun i j k =>
  if i = j ∨ k.val = 48 + i.val ∨ (i,j,k) ∈ faceList upper then 1 else 0

def flipped (x : Table 96 96 144) (c : FaceCell) : Bool :=
  if c ∈ faceList true then decide (atCell x c ≤ 0) else decide (1 ≤ atCell x c)

def size (x : Table 96 96 144) := faces.countP (flipped x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem faces_nodup : faces.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_sizes : size (endpoint true) = 0 ∧ size (endpoint false) = 288 := by decide +kernel

private theorem count_change {α : Type} [DecidableEq α] (p q : α → Bool)
    (xs support : List α) (unique : xs.Nodup) (agree : ∀ a ∈ xs, a ∉ support → p a = q a) :
    xs.countP p ≤ xs.countP q + support.length := by
  induction xs generalizing support with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    by_cases h : a ∈ support
    · have reduced := ih (support.erase a) tail (by
        intro t ht absent
        have ne : t ≠ a := fun he => fresh (he ▸ ht)
        exact agree t (List.mem_cons_of_mem _ ht) (by
          simpa [List.mem_erase_of_ne ne] using absent))
      have len := List.length_erase_of_mem h
      have pos := List.length_pos_of_mem h
      simp only [List.countP_cons]
      split <;> split <;> omega
    · have rest := ih support tail (fun t ht => agree t (List.mem_cons_of_mem _ ht))
      simp only [List.countP_cons, agree a (by simp) h]
      split <;> omega

private def moveCells (m : Move 96 96 144) : List FaceCell :=
  [(m.row.pos, m.col.pos, m.layer.pos),
   (m.row.pos, m.col.pos, m.layer.neg),
   (m.row.pos, m.col.neg, m.layer.pos),
   (m.row.pos, m.col.neg, m.layer.neg),
   (m.row.neg, m.col.pos, m.layer.pos),
   (m.row.neg, m.col.pos, m.layer.neg),
   (m.row.neg, m.col.neg, m.layer.pos),
   (m.row.neg, m.col.neg, m.layer.neg)]

theorem size_step (x : Table 96 96 144) (m : Move 96 96 144) :
    size (m.apply x) ≤ size x + 8 := by
  apply count_change _ _ _ (moveCells m) faces_nodup
  rintro ⟨i,j,k⟩ _ outside
  have entry : atCell (m.apply x) (i,j,k) = atCell x (i,j,k) := by
    simp [moveCells] at outside
    simp only [atCell, Move.apply, pulse]
    split <;> split <;> split <;> split <;> split <;> split <;>
      simp_all [Fin.ext_iff]
  simp only [flipped, entry]

theorem endpoint_nonnegative (b : Bool) : Prefix.Nonnegative (endpoint b) := by
  intro i j k
  unfold endpoint
  split <;> decide

theorem endpoint_positive (b : Bool) : PositiveMargins (endpoint b) := by
  have hn := endpoint_nonnegative b
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    have h := entry_le_sum (fun i => hn i j k) j
    exact Int.lt_of_lt_of_le (by simp [endpoint]) h
  · intro i k
    have h := entry_le_sum (fun j => hn i j k) i
    exact Int.lt_of_lt_of_le (by simp [endpoint]) h
  · intro i j
    let aux : Fin 144 := ⟨48+i.val, by omega⟩
    have h := entry_le_sum (fun k => hn i j k) aux
    exact Int.lt_of_lt_of_le (by simp [endpoint, aux]) h

theorem crossing_of_replay {ms} (reach : replay (endpoint true) ms = some (endpoint false)) :
    ∃ t, t ≤ ms.length ∧ 144 ≤ size (stateAt (endpoint true) ms t) ∧
      size (stateAt (endpoint true) ms t) ≤ 151 := by
  have step (t) (ht : t < ms.length) :
      size (stateAt (endpoint true) ms (t+1)) ≤ size (stateAt (endpoint true) ms t) + 8 := by
    simpa only [stateAt, List.take_succ_eq_append_getElem ht, List.foldl_append,
      List.foldl_cons, List.foldl_nil] using size_step (stateAt (endpoint true) ms t) ms[t]
  have same := replay_prefix reach ms.length
  rw [List.take_length, reach] at same
  have last := Option.some.inj same
  obtain ⟨t, ht, _, hlo, hhi⟩ :=
    first_crossing (fun t => size (stateAt (endpoint true) ms t))
      (threshold := 144) (by simp [stateAt, endpoint_sizes.1])
      (by change 144 ≤ size (stateAt _ _ ms.length); rw [← last, endpoint_sizes.2]; decide) step
  exact ⟨t, ht, hlo, by omega⟩

#print axioms endpoint_positive
#print axioms endpoint_sizes
#print axioms size_step
#print axioms crossing_of_replay

private def shared (i j : Fin 96) (k : Fin 144) : Int :=
  if i = j ∨ k.val = 48 + i.val then 1 else 0

private theorem endpoint_split (b : Bool) (i j k) :
    endpoint b i j k = shared i j k + (if (i,j,k) ∈ faceList b then 1 else 0) := by
  have disjoint : ∀ c ∈ faceList b, c.1 ≠ c.2.1 ∧ c.2.2.val < 48 := by
    intro c hc
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
    simp only [faceCell, ne_eq, Fin.ext_iff]
    constructor <;> omega
  by_cases mem : (i,j,k) ∈ faceList b
  · obtain ⟨ne, small⟩ := disjoint _ mem
    change k.val < 48 at small
    change i ≠ j at ne
    have aux : k.val ≠ 48+i.val := by omega
    simp [endpoint, shared, mem, ne, aux]
  · simp [endpoint, shared, mem]

/-- On a coordinate line the sum of a set indicator counts the projected list
    entries at that line. Uniqueness is needed before adding the indicators. -/
private theorem line_sum {β : Type} [DecidableEq β]
    (xs : List FaceCell) (unique : xs.Nodup) (line : Fin n → FaceCell) (project : FaceCell → β)
    (key : β) (coord : FaceCell → Fin n)
    (matchCell : ∀ i a, line i = a ↔ project a = key ∧ i = coord a) :
    (axisSum n fun i => if line i ∈ xs then 1 else 0) =
      ((xs.map project).countP (fun v => decide (v = key)) : Int) := by
  induction xs with
  | nil => simp [axisSum_zero]
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have splitCell (i) : (if line i ∈ a :: xs then (1:Int) else 0) =
        (if line i = a then 1 else 0) + (if line i ∈ xs then 1 else 0) := by
      by_cases h : line i = a <;> simp [h, fresh]
    simp only [splitCell, axisSum_add, ih tail, List.map_cons, List.countP_cons]
    by_cases h : project a = key <;>
      simp [matchCell, h, axisSum_ite_eq, axisSum_zero, Int.add_comm]

private def projJK (c : FaceCell) := (c.2.1, c.2.2)
private def projIK (c : FaceCell) := (c.1, c.2.2)
private def projIJ (c : FaceCell) := (c.1, c.2.1)

private def projectedPerm {α : Type} (p : FaceCell → α) :=
  ((faceList true).map p).Perm ((faceList false).map p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem projected_edges :
    projectedPerm projJK ∧ projectedPerm projIK ∧ projectedPerm projIJ := by
  unfold projectedPerm
  decide +kernel

private theorem unique_faces (b : Bool) : (faceList b).Nodup := by
  have h := List.pairwise_append.mp faces_nodup
  cases b
  · exact h.2.1
  · exact h.1

theorem endpoint_sameMargins : Prefix.SameMargins (endpoint true) (endpoint false) := by
  have jk (b : Bool) (j k) := line_sum (faceList b) (unique_faces b)
    (fun i => (i,j,k)) projJK (j,k) Prod.fst (by intro i a; rcases a with ⟨r,c,t⟩; simp only [projJK, Prod.mk.injEq, Fin.ext_iff]; omega)
  have ik (b : Bool) (i k) := line_sum (faceList b) (unique_faces b)
    (fun j => (i,j,k)) projIK (i,k) (fun c => c.2.1) (by
      intro j a; rcases a with ⟨r,c,t⟩; simp only [projIK, Prod.mk.injEq, Fin.ext_iff]; omega)
  have ij (b : Bool) (i j) := line_sum (faceList b) (unique_faces b)
    (fun k => (i,j,k)) projIJ (i,j) (fun c => c.2.2) (by
      intro k a; rcases a with ⟨r,c,t⟩; simp only [projIJ, Prod.mk.injEq, Fin.ext_iff]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    simp only [endpoint_split, axisSum_add]
    refine congrArg (fun v : Int => (axisSum _ fun i => shared i j k) + v) ?_
    exact (jk true j k).trans ((congrArg Int.ofNat (projected_edges.1.countP_eq (fun v => decide (v = (j,k))))).trans (jk false j k).symm)
  · intro i k
    simp only [endpoint_split, axisSum_add]
    refine congrArg (fun v : Int => (axisSum _ fun j => shared i j k) + v) ?_
    exact (ik true i k).trans ((congrArg Int.ofNat (projected_edges.2.1.countP_eq (fun v => decide (v = (i,k))))).trans (ik false i k).symm)
  · intro i j
    change (axisSum _ fun k => endpoint true i j k) = axisSum _ (fun k => endpoint false i j k)
    simp only [endpoint_split, axisSum_add]
    refine congrArg (fun v : Int => (axisSum _ fun k => shared i j k) + v) ?_
    exact (ij true i j).trans ((congrArg Int.ofNat (projected_edges.2.2.countP_eq (fun v => decide (v = (i,j))))).trans (ij false i j).symm)

theorem endpoint_reachable : ∃ ms, replay (endpoint true) ms = some (endpoint false) :=
  ⟨_, Connectivity.generate_replay (endpoint_nonnegative true) (endpoint_nonnegative false)
    endpoint_sameMargins⟩

#print axioms endpoint_reachable
#print axioms endpoint_sameMargins

/-- Directed cost on the common row/column vertex set. -/
def cost (i j : Fin 96) : Int :=
  if i = j then 0 else if (i,j) ∈ (faceList true).map projIJ then 1 else 2

def potential (i : Fin 96) (k : Fin 144) : Int :=
  if original : k.val < 48 then
    if i.val < 48 then
      if (i,k) ∈ (faceList true).map projIK then 1 else 0
    else if (i,k) ∈ (faceList true).map projJK then 0 else 1
  else -cost ⟨k.val - 48, by omega⟩ i

def weight (i j : Fin 96) (k : Fin 144) := cost i j - potential i k + potential j k

private theorem weight_diag (i k) : weight i i k = 0 := by simp [weight, cost]; omega

private theorem weight_aux_row (i j : Fin 96) (k : Fin 144) (hk : k.val = 48+i.val) :
    weight i j k = 0 := by
  have late : ¬ k.val < 48 := by omega
  have eq : (⟨k.val - 48, by omega⟩ : Fin 96) = i := Fin.ext (by change k.val - 48 = i.val; omega)
  simp only [weight, potential, dif_neg late, eq]
  have zero : cost i i = 0 := by simp [cost]
  rw [zero]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem weight_faces : faces.all (fun c => decide (atCell weight c = 0)) = true := by
  decide +kernel

theorem endpoint_balance (b : Bool) : pairing weight (endpoint b) = 0 := by
  have entries (i j k) : weight i j k * endpoint b i j k = 0 := by
    unfold endpoint
    split
    · rename_i occupied
      rcases occupied with diag | aux | face
      · subst j; simp [weight_diag]
      · simp [weight_aux_row i j k aux]
      · have mem : (i,j,k) ∈ faces := by
          cases b <;> simp_all [faces]
        have h := List.all_eq_true.mp weight_faces _ mem
        simpa [atCell] using h
    · simp
  simp only [pairing, cellSum, entries, axisSum_zero]

theorem prefix_balance {z : Table 96 96 144} (b : Bool)
    (hm : Prefix.SameMargins z (endpoint b)) : pairing weight z = 0 :=
  (weighted_sum_of_sameMargins hm cost potential potential).trans (endpoint_balance b)

#print axioms endpoint_balance
#print axioms prefix_balance

private theorem cost_range (i j) : 0 ≤ cost i j ∧ cost i j ≤ 2 := by
  unfold cost
  split
  · decide
  · split <;> decide

private theorem cost_pos (i j) (h : i ≠ j) : 1 ≤ cost i j := by
  simp only [cost, if_neg h]
  split <;> decide

private theorem original_range (i : Fin 96) (k : Fin 144) (h : k.val < 48) :
    0 ≤ potential i k ∧ potential i k ≤ 1 := by
  simp only [potential, dif_pos h]
  split <;> split <;> decide

theorem weight_range (i j k) : 0 ≤ weight i j k ∧ weight i j k ≤ 4 := by
  by_cases diag : i = j
  · subst j; simp [weight_diag]
  have cij := cost_range i j
  have pos := cost_pos i j diag
  by_cases original : k.val < 48
  · have := original_range i k original
    have := original_range j k original
    unfold weight
    omega
  · let d : Fin 96 := ⟨k.val - 48, by omega⟩
    by_cases source : d = i
    · have eq := congrArg Fin.val source
      change k.val - 48 = i.val at eq
      rw [weight_aux_row i j k (by omega)]
      decide
    · have := cost_range d i
      have := cost_range d j
      have := cost_pos d i source
      simp only [weight, potential, dif_neg original]
      change 0 ≤ cost i j - (-cost d i) + (-cost d j) ∧
        cost i j - (-cost d i) + (-cost d j) ≤ 4
      omega

theorem concrete_leakage {z : Table 96 96 144} (hm : Prefix.SameMargins z (endpoint true)) :
    cellSum (fun i j k => if 0 < weight i j k then magnitude (z i j k) else 0) ≤
      5 * (deficit z : Int) :=
  leakage_bound z weight weight_range (prefix_balance true hm)

#print axioms weight_range
#print axioms concrete_leakage

private theorem stateAt_margins (x : Table I J K) (ms : List (Move I J K)) (t : Nat) :
    Prefix.SameMargins (stateAt x ms t) x := by
  induction ms generalizing x t with
  | nil => simp [stateAt, Prefix.SameMargins]
  | cons m ms ih =>
    cases t with
    | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ t =>
      have a := ih (m.apply x) t
      have b := margins m x
      exact ⟨fun j k => (a.1 j k).trans (b.1 j k),
        fun i k => (a.2.1 i k).trans (b.2.1 i k),
        fun i j => (a.2.2 i j).trans (b.2.2 i j)⟩

theorem leakage_at_prefix (ms : List (Move 96 96 144)) (t : Nat) :
    let z := stateAt (endpoint true) ms t
    cellSum (fun i j k => if 0 < weight i j k then magnitude (z i j k) else 0) ≤
      5 * (deficit z : Int) :=
  concrete_leakage (stateAt_margins _ ms t)

#print axioms leakage_at_prefix

abbrev Edge := Fin 432

private def square (e : Edge) : Fin 144 := ⟨e.val / 3, by omega⟩

def upperCell (e : Edge) := faceCell true (square e)

/-- L in the same square, one square east, or one square south (modulo 12). -/
def lowerCell (e : Edge) : FaceCell :=
  let s := (square e).val
  let x := s / 12
  let y := s % 12
  let next := if e.val % 3 = 0 then s else if e.val % 3 = 1 then
    ((x+1) % 12)*12 + y else x*12 + (y+11) % 12
  faceCell false ⟨next, by have bound := (square e).isLt; dsimp [next, x, y, s]; split <;> (try split) <;> omega⟩

inductive TorusEdge where
  | ab (a b : Fin 96)
  | ac (a : Fin 96) (c : Fin 144)
  | bc (b : Fin 96) (c : Fin 144)
  deriving DecidableEq

private def incidentKeys (c : FaceCell) : List TorusEdge :=
  [.ab c.1 c.2.1, .ac c.1 c.2.2, .bc c.2.1 c.2.2]

def edgeKey (e : Edge) : TorusEdge :=
  let u := upperCell e
  let l := lowerCell e
  if u.2.2 ≠ l.2.2 then .ab u.1 u.2.1
  else if u.2.1 ≠ l.2.1 then .ac u.1 u.2.2 else .bc u.2.1 u.2.2

/-- Keep kernel reductions bounded by checking one lattice row at a time. -/
private def checkedRow (p : Edge → Bool) (row : Fin 12) : Bool :=
  (List.finRange 36).all fun r => p ⟨36 * row.val + r.val, by omega⟩

private theorem from_rows {p : Edge → Bool} (h : ∀ row, checkedRow p row = true) (e : Edge) :
    p e = true := by
  let row : Fin 12 := ⟨e.val / 36, by omega⟩
  let r : Fin 36 := ⟨e.val % 36, by omega⟩
  have mem : r ∈ List.finRange 36 := by
    have idx : r.val < (List.finRange 36).length := by simpa using r.isLt
    simpa using List.getElem_mem (l := List.finRange 36) idx
  have res := List.all_eq_true.mp (h row) r mem
  have eq : (⟨36 * row.val + r.val, by omega⟩ : Edge) = e := Fin.ext (by dsimp [row,r]; omega)
  simpa only [eq] using res

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_incidence :
    ((List.finRange 432).map edgeKey).Nodup ∧
    ∀ e, edgeKey e ∈ incidentKeys (upperCell e) ∧ edgeKey e ∈ incidentKeys (lowerCell e) := by
  constructor
  · decide +kernel
  · intro e
    apply of_decide_eq_true
    apply from_rows (p := fun t => decide (edgeKey t ∈ incidentKeys (upperCell t) ∧
      edgeKey t ∈ incidentKeys (lowerCell t))) _ e
    simp only [Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals decide +kernel

/-- Evaluate the edge form from its three marginal tables. -/
private def edgeForm (ij : Fin 96 → Fin 96 → Int)
    (ik jk : Fin 96 → Fin 144 → Int) : TorusEdge → Int
  | .ab a b =>
    let aux : Fin 144 := ⟨48+a.val, by omega⟩
    ij a b - jk b aux + ik b aux
  | .ac a k => ik a k - jk a k
  | .bc b k => jk b k - ik b k

def edgeValue (z : Table 96 96 144) (e : Edge) : Int :=
  edgeForm (fun i j => axisSum 144 (z i j))
    (fun i k => axisSum 96 fun j => z i j k)
    (fun j k => axisSum 96 fun i => z i j k) (edgeKey e)

theorem edgeValue_eq {x y : Table 96 96 144} (h : Prefix.SameMargins x y) (e : Edge) :
    edgeValue x e = edgeValue y e := by
  unfold edgeValue
  cases edgeKey e <;> simp only [edgeForm, h.1, h.2.1, h.2.2]

private def startIJ (i j : Fin 96) : Int :=
  axisSum 144 (shared i j) + ((faceList true).map projIJ).countP (fun v => decide (v = (i,j)))
private def startIK (i : Fin 96) (k : Fin 144) : Int :=
  (axisSum 96 fun j => shared i j k) + ((faceList true).map projIK).countP (fun v => decide (v = (i,k)))
private def startJK (j : Fin 96) (k : Fin 144) : Int :=
  (axisSum 96 fun i => shared i j k) + ((faceList true).map projJK).countP (fun v => decide (v = (j,k)))

private theorem start_margins :
    (∀ i j, axisSum 144 (endpoint true i j) = startIJ i j) ∧
    (∀ i k, (axisSum 96 fun j => endpoint true i j k) = startIK i k) ∧
    (∀ j k, (axisSum 96 fun i => endpoint true i j k) = startJK j k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change (axisSum 144 fun k => endpoint true i j k) = _
    simp only [startIJ, endpoint_split, axisSum_add]
    apply congrArg (axisSum 144 (shared i j) + ·)
    exact line_sum _ (unique_faces true) (fun k => (i,j,k)) projIJ (i,j) (fun c => c.2.2) (by
      rintro k ⟨r,c,t⟩; simp only [projIJ, Prod.mk.injEq, Fin.ext_iff]; omega)
  · intro i k
    simp only [startIK, endpoint_split, axisSum_add]
    apply congrArg ((axisSum 96 fun j => shared i j k) + ·)
    exact line_sum _ (unique_faces true) (fun j => (i,j,k)) projIK (i,k) (fun c => c.2.1) (by
      rintro j ⟨r,c,t⟩; simp only [projIK, Prod.mk.injEq, Fin.ext_iff]; omega)
  · intro j k
    simp only [startJK, endpoint_split, axisSum_add]
    apply congrArg ((axisSum 96 fun i => shared i j k) + ·)
    exact line_sum _ (unique_faces true) (fun i => (i,j,k)) projJK (j,k) Prod.fst (by
      rintro i ⟨r,c,t⟩; simp only [projJK, Prod.mk.injEq, Fin.ext_iff]; omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem start_edge_values : ∀ e, edgeForm startIJ startIK startJK (edgeKey e) = 1 := by
  intro e
  apply of_decide_eq_true
  apply from_rows (p := fun t => decide (edgeForm startIJ startIK startJK (edgeKey t) = 1)) _ e
  simp only [Fin.forall_fin_succ]
  repeat' apply And.intro
  all_goals decide +kernel

theorem edgeValue_start (e : Edge) : edgeValue (endpoint true) e = 1 := by
  unfold edgeValue
  simp only [start_margins.1, start_margins.2.1, start_margins.2.2]
  exact start_edge_values e

theorem edgeValue_at_prefix (ms : List (Move 96 96 144)) (t : Nat) (e : Edge) :
    edgeValue (stateAt (endpoint true) ms t) e = 1 :=
  (edgeValue_eq (stateAt_margins _ ms t) e).trans (edgeValue_start e)

#print axioms edge_incidence
#print axioms edgeValue_at_prefix

private def deltaPair (a : Fin n) (b : Fin m) (i : Fin n) (j : Fin m) : Int :=
  if i = a then (if j = b then 1 else 0) else 0

private theorem select_pair (a : Fin n) (b : Fin m) (v : Fin n → Fin m → Int) :
    (axisSum n fun i => axisSum m fun j => deltaPair a b i j * v i j) = v a b := by
  have inside (i) : (axisSum m fun j => deltaPair a b i j * v i j) =
      if i = a then v a b else 0 := by
    by_cases hi : i = a
    · subst i
      have entry (j) : deltaPair a b a j * v a j = if j = b then v a b else 0 := by
        by_cases hj : j = b <;> simp [deltaPair, hj]
      simp [entry, axisSum_ite_eq]
    · simp [deltaPair, hi, axisSum_zero]
  simp only [inside, axisSum_ite_eq]

/-- Pair-indexed coefficients f,p,q, with signs chosen for the pairing f-p+q. -/
private def edgeTerms (e : TorusEdge) :
    (Fin 96 → Fin 96 → Int) × (Fin 96 → Fin 144 → Int) × (Fin 96 → Fin 144 → Int) :=
  match e with
  | .ab a b =>
    let aux : Fin 144 := ⟨48+a.val, by omega⟩
    (deltaPair a b, fun i k => -deltaPair b aux i k, fun j k => -deltaPair b aux j k)
  | .ac a k => (fun _ _ => 0, fun i t => -deltaPair a k i t, fun j t => -deltaPair a k j t)
  | .bc b k => (fun _ _ => 0, deltaPair b k, deltaPair b k)

def edgeCoeff (e : Edge) (i j : Fin 96) (k : Fin 144) : Int :=
  let terms := edgeTerms (edgeKey e)
  terms.1 i j - terms.2.1 i k + terms.2.2 j k

private theorem select_neg_pair (a : Fin n) (b : Fin m) (v : Fin n → Fin m → Int) :
    (axisSum n fun i => axisSum m fun j => -deltaPair a b i j * v i j) = -v a b := by
  have h := select_pair a b v
  have entry (i j) : -deltaPair a b i j * v i j =
      (-1) * (deltaPair a b i j * v i j) := by simp [Int.neg_mul]
  simp only [entry, axisSum_mul_left, h]
  simp

theorem pairing_edgeCoeff (z : Table 96 96 144) (e : Edge) :
    pairing (edgeCoeff e) z = edgeValue z e := by
  unfold pairing edgeCoeff edgeValue
  rw [expand_weight]
  cases edgeKey e <;>
    simp only [edgeTerms, edgeForm, select_pair, select_neg_pair, Int.zero_mul, axisSum_zero] <;>
    omega

def boundarySize (z : Table 96 96 144) : Int :=
  axisSum 432 fun e => cutEdge 1 (atCell z (upperCell e)) (atCell z (lowerCell e))

def ResidualLoadBound : Prop :=
  ∀ i j k, (axisSum 432 fun e => magnitude (edgeResidual edgeCoeff upperCell lowerCell e i j k)) ≤
    if 0 < weight i j k then 2 else 0

theorem boundary_at_prefix (load : ResidualLoadBound) (ms : List (Move 96 96 144)) (t : Nat) :
    boundarySize (stateAt (endpoint true) ms t) ≤ 10 * (deficit (stateAt (endpoint true) ms t) : Int) := by
  apply boundary_bound _ weight edgeCoeff upperCell lowerCell 1 weight_range
    (prefix_balance true (stateAt_margins _ ms t)) _ load
  intro e
  rw [pairing_edgeCoeff, edgeValue_at_prefix]

theorem counterexample_of_bounds (load : ResidualLoadBound)
    (cut : ∀ z, 144 ≤ size z → size z ≤ 151 → 12 ≤ boundarySize z) : CounterexampleAt12 := by
  refine ⟨endpoint true, endpoint false, endpoint_nonnegative true, endpoint_nonnegative false,
    endpoint_sameMargins, endpoint_positive true, endpoint_positive false, ?_⟩
  intro ms reach peak
  obtain ⟨t, ht, lo, hi⟩ := crossing_of_replay reach
  have lower := cut _ lo hi
  have upper := boundary_at_prefix load ms t
  have small := peak t ht
  omega

#print axioms counterexample_of_bounds
#print axioms pairing_edgeCoeff
#print axioms boundary_at_prefix

end Torus12

end MinusOne.V014
