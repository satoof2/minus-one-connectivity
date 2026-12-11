import Connectivity

namespace MinusOne.V015

def deficit (x : Table I J K) : Nat :=
  (axisSum I fun i => axisSum J fun j => axisSum K fun k =>
    max 0 (-(x i j k))).toNat

def stateAt (x : Table I J K) (ms : List (Move I J K)) (t : Nat) : Table I J K :=
  (ms.take t).foldl (fun z m => m.apply z) x

theorem replay_prefix (h : replay x ms = some y) (t : Nat) :
    replay x (ms.take t) = some (stateAt x ms t) := by
  have valid := (replay_spec _ _ _).mp h
  clear h
  induction valid generalizing t with
  | stop hs => simp [replay, hs, stateAt]
  | @step z m tail last hs ht ih =>
    cases t with
    | zero => simp [stateAt, replay, hs]
    | succ t => simpa [stateAt, replay, hs] using ih t

def PeakLE (x : Table I J K) (ms : List (Move I J K)) (bound : Nat) : Prop :=
  ∀ t, t ≤ ms.length → deficit (stateAt x ms t) ≤ bound

def UpperAt (n bound : Nat) : Prop :=
  ∀ x y : Table n n n, Prefix.Nonnegative x → Prefix.Nonnegative y →
    Prefix.SameMargins x y →
    ∃ ms, replay x ms = some y ∧ PeakLE x ms bound

def LowerAt (n bound : Nat) : Prop :=
  ∃ x y : Table n n n, Prefix.Nonnegative x ∧ Prefix.Nonnegative y ∧
    Prefix.SameMargins x y ∧ ∀ ms, replay x ms = some y →
      ∃ t, t ≤ ms.length ∧ bound ≤ deficit (stateAt x ms t)

private theorem axisSum_zero (n : Nat) : axisSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [axisSum, ih]

theorem deficit_of_nonnegative {x : Table I J K} (hx : Prefix.Nonnegative x) :
    deficit x = 0 := by
  have hz (i j k) : max 0 (-(x i j k)) = 0 := by have := hx i j k; omega
  simp [deficit, hz, axisSum_zero]

theorem upper_one : UpperAt 1 0 := by
  intro x y hx _ margins
  have eq : x = y := by
    funext i j k
    have h := margins.2.2 i j
    have hk : k = Fin.last 0 := Fin.ext (by simp)
    simpa [hk, axisSum] using h
  subst y
  have safe : Safe x := fun i j k => by have := hx i j k; omega
  exact ⟨[], by simp [replay, safe], fun t _ => by simp [stateAt, deficit_of_nonnegative hx]⟩

private theorem axisSum_le (n : Nat) (f : Fin n → Int) (a : Int)
    (h : ∀ i, f i ≤ a) : axisSum n f ≤ n * a := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    have h₁ := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h₂ := h (Fin.last n)
    simpa [axisSum, Int.add_mul] using Int.add_le_add h₁ h₂

theorem deficit_of_safe {x : Table I J K} (h : Safe x) : deficit x ≤ I * J * K := by
  have hk (i j) := axisSum_le K (fun k => max 0 (-(x i j k))) 1
    (fun k => by dsimp; have := h i j k; omega)
  have hj (i) := axisSum_le J _ (K : Int) (fun j => by simpa using hk i j)
  have hi := axisSum_le I _ ((J : Int) * K) hj
  have hn : (I : Int) * (J * K) = ((I * J * K : Nat) : Int) := by simp [Int.mul_assoc]
  rw [hn] at hi
  exact Int.toNat_le_toNat hi

theorem upper_cubic (n : Nat) : UpperAt n (n * n * n) := by
  intro x y hx hy hm
  have reaches := Connectivity.generate_replay hx hy hm
  refine ⟨_, reaches, fun t _ => ?_⟩
  have valid := (replay_spec _ _ _).mp (replay_prefix reaches t)
  apply deficit_of_safe
  exact valid_end_safe valid
  where
    valid_end_safe {x y : Table n n n} {ms} (h : Valid x ms y) : Safe y := by
      induction h with
      | stop hs => exact hs
      | step _ _ ih => exact ih

theorem bounds_ordered (upper : UpperAt n hi) (lower : LowerAt n lo) : lo ≤ hi := by
  obtain ⟨x, y, hx, hy, hxy, every⟩ := lower
  obtain ⟨ms, reaches, peak⟩ := upper x y hx hy hxy
  obtain ⟨t, ht, high⟩ := every ms reaches
  exact Nat.le_trans high (peak t ht)

/-- At integral thresholds the two quantifier orders are exact complements. -/
theorem lower_succ_iff (n b : Nat) : LowerAt n (b + 1) ↔ ¬ UpperAt n b := by
  constructor
  · intro hl hu
    have := bounds_ordered hu hl
    omega
  · classical
    intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    intro x y hx hy hxy
    apply Classical.byContradiction
    intro noPath
    apply h
    refine ⟨x, y, hx, hy, hxy, ?_⟩
    intro ms reaches
    apply Classical.byContradiction
    intro low
    apply noPath
    refine ⟨ms, reaches, ?_⟩
    intro t ht
    apply Classical.byContradiction
    intro high
    exact low ⟨t, ht, by omega⟩

end MinusOne.V015
