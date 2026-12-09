import Std

namespace MinusOne

abbrev Table (I J K : Nat) := Fin I → Fin J → Fin K → Int

structure Pair (n : Nat) where
  pos : Fin n
  neg : Fin n
  distinct : pos ≠ neg

structure Move (I J K : Nat) where
  row : Pair I
  col : Pair J
  layer : Pair K

-- Swapping the two row indices gives the opposite orientation.
def pulse (p : Pair n) (i : Nat) : Int :=
  (if i = p.pos.val then 1 else 0) - (if i = p.neg.val then 1 else 0)

def Move.apply (m : Move I J K) (x : Table I J K) : Table I J K :=
  fun i j k => x i j k + pulse m.row i * pulse m.col j * pulse m.layer k

def Safe (x : Table I J K) := ∀ i j k, -1 ≤ x i j k

instance (x : Table I J K) : Decidable (Safe x) := by unfold Safe; infer_instance

def replay (x : Table I J K) : List (Move I J K) → Option (Table I J K)
  | [] => if Safe x then some x else none
  | m :: ms => if Safe x then replay (m.apply x) ms else none

inductive Valid : Table I J K → List (Move I J K) → Table I J K → Prop
  | stop (h : Safe x) : Valid x [] x
  | step (h : Safe x) (tail : Valid (m.apply x) ms y) : Valid x (m :: ms) y

theorem replay_spec (ms : List (Move I J K)) (x y : Table I J K) :
    replay x ms = some y ↔ Valid x ms y := by
  induction ms generalizing x with
  | nil =>
    constructor
    · intro h
      unfold replay at h
      split at h
      · cases h
        exact .stop ‹_›
      · contradiction
    · intro h
      cases h with
      | stop hs => simp [replay, hs]
  | cons m ms ih =>
    constructor
    · intro h
      unfold replay at h
      split at h
      · exact .step ‹_› ((ih _).mp h)
      · contradiction
    · intro h
      cases h with
      | step hs ht => simpa [replay, hs] using (ih _).mpr ht

-- Finite sum over the actual axis, including the empty prefix.
def axisSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => axisSum n (fun i => f i.castSucc) + f (Fin.last n)

private theorem sumSpike (n a : Nat) (w : Int) :
    axisSum n (fun i => if i.val = a then w else 0) = if a < n then w else 0 := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, Fin.coe_castSucc, Fin.val_last, ih]
    split <;> split <;> split <;> omega

private theorem sumUpdate (n : Nat) (f : Fin n → Int) (a b : Nat) (w : Int) :
    axisSum n (fun i => f i + ((if i.val = a then w else 0) -
      (if i.val = b then w else 0))) =
    axisSum n f + (axisSum n (fun i => if i.val = a then w else 0) -
      axisSum n (fun i => if i.val = b then w else 0)) := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, Fin.coe_castSucc, ih]
    omega

theorem sumPulse (p : Pair n) (f : Fin n → Int) (w : Int) :
    axisSum n (fun i => f i + pulse p i * w) = axisSum n f := by
  have point (i : Fin n) : pulse p i * w =
      (if i.val = p.pos.val then w else 0) - (if i.val = p.neg.val then w else 0) := by
    unfold pulse
    split <;> split <;> simp_all
  simp only [point, sumUpdate, sumSpike, p.pos.isLt, p.neg.isLt, if_true, Int.sub_self, Int.add_zero]

theorem margins (m : Move I J K) (x : Table I J K) :
    (∀ j k, axisSum I (fun i => m.apply x i j k) = axisSum I (fun i => x i j k)) ∧
    (∀ i k, axisSum J (fun j => m.apply x i j k) = axisSum J (fun j => x i j k)) ∧
    (∀ i j, axisSum K (fun k => m.apply x i j k) = axisSum K (fun k => x i j k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    simpa only [Move.apply, Int.mul_assoc] using
      sumPulse m.row (fun i => x i j k) (pulse m.col j * pulse m.layer k)
  · intro i k
    simpa only [Move.apply, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using
      sumPulse m.col (fun j => x i j k) (pulse m.row i * pulse m.layer k)
  · intro i j
    simpa only [Move.apply, Int.mul_comm] using
      sumPulse m.layer (fun k => x i j k) (pulse m.row i * pulse m.col j)

-- At a chord, the two possible orders transfer one unit in opposite directions.
theorem safeChordOrder (a b : Int) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hab : -1 ≤ a + b) :
    (-1 ≤ a - 1 ∧ -1 ≤ b + 1) ∨ (-1 ≤ a + 1 ∧ -1 ≤ b - 1) := by
  omega

end MinusOne
