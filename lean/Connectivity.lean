import GridStates
import BoundaryPath

namespace MinusOne.Connectivity
open Prefix Cycle MatrixRounding

abbrev Path (x y : Table I J K) := {ms : List (Move I J K) // Valid x ms y}

private def chain (z : Nat → Table I J K) (hz : Safe (z 0)) (n : Nat)
    (step : ∀ t, t < n → Path (z t) (z (t+1))) : Path (z 0) (z n) :=
  match n with
  | 0 => ⟨[], .stop hz⟩
  | n+1 =>
    let p := chain z hz n (fun t ht => step t (by omega))
    let q := step n (by omega)
    ⟨p.val ++ q.val, BoundaryPath.valid_append p.property q.property⟩

private def sweep {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y)
    {n d : Int} (hn : 0 ≤ n) (hnd : n ≤ d) (hd : 0 < d)
    (L R : State I J K) (lb : InBox n d (cumulative x y) L)
    (rb : InBox n d (cumulative x y) R)
    (bl : ∀ b, Balanced (L b)) (br : ∀ b, Balanced (R b))
    (first : L 0 = R 0) (last : L (Fin.last K) = R (Fin.last K)) :
    Path (restore x L) (restore x R) := by
  let mix (t : Nat) : State I J K := fun b => if b.val < t then R b else L b
  have box (t : Nat) : InBox n d (cumulative x y) (mix t) := by
    intro b
    dsimp only [mix]
    split <;> first | exact rb b | exact lb b
  have safe (t : Nat) := restore_safe hx hy hn hnd hd (box t)
  let path := chain (fun t => restore x (mix t)) (safe 0) (K+1) (fun t ht => by
    let b : Fin (K+1) := ⟨t,ht⟩
    have eq : replaceAt (mix t) b (R b) = mix (t+1) := by
      funext j
      by_cases h : j = b
      · subst j; simp [replaceAt,mix,b]
      · have ne : j.val ≠ t := fun e => h (Fin.ext e)
        by_cases lt : j.val < t
        · simp [replaceAt,mix,h,lt,show j.val < t+1 by omega]
        · simp [replaceAt,mix,h,lt,show ¬j.val < t+1 by omega]
    by_cases internal : 0 < t ∧ t < K
    · have atB : mix t b = L b := by simp [mix,b]
      have balance : Balanced (mix t b) := atB ▸ bl b
      let p := BoundaryPath.transition x (mix t) b internal.1 internal.2 (R b)
        balance.1 balance.2 (br b).1 (br b).2 (box t) (eq ▸ box (t+1))
        (fun _ h => restore_safe hx hy hn hnd hd h)
        (fun _ h => restore_pairSafe hx hy hn hnd hd h _ (by
          change t = t-1+1; omega))
      exact ⟨p.val, by change Valid _ _ (restore x (mix (t+1))); rw [← eq]; exact p.property⟩
    · have same : L b = R b := by
        by_cases h : t = 0
        · exact (show b = 0 from Fin.ext h) ▸ first
        · exact (show b = Fin.last K from Fin.ext (by change t = K; omega)) ▸ last
      have fixed : replaceAt (mix t) b (R b) = mix t := by
        funext j
        by_cases h : j = b
        · subst j; simp [replaceAt,mix,b] at same ⊢; exact same.symm
        · simp [replaceAt,h]
      exact ⟨[], by change Valid _ _ (restore x (mix (t+1))); rw [← eq,fixed]; exact .stop (safe t)⟩)
  have start : mix 0 = L := by funext b; simp [mix]
  have finish : mix (K+1) = R := by funext b; simp [mix,b.isLt]
  exact ⟨path.val, by rw [← start,← finish]; exact path.property⟩

-- Materialize the rounded matrices once per interval endpoint. Looking up a
-- component of a function-valued grid state can otherwise rerun rounding.
private def storeState (q : State I J K) :=
  Vector.ofFn fun b => Vector.ofFn fun i => Vector.ofFn fun j => q b i j

private def readState (v : Vector (Vector (Vector Int J) I) (K+1)) : State I J K :=
  fun b i j => v[b.val][i.val][j.val]

private theorem read_store (q : State I J K) : readState (storeState q) = q := by
  funext b i j
  simp [readState,storeState]

def generate {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y)
    (hm : SameMargins x y) : Path x y := by
  let p := cumulative x y
  let m := gridSize p
  let s (t : Nat) : Fin (m+1) := ⟨min t m, by omega⟩
  let z (t : Nat) := restore x (gridState p (s t))
  have start : z 0 = x := by
    change restore x (gridState p _) = x
    have e : s 0 = 0 := Fin.ext (Nat.zero_min m)
    rw [e]; exact grid_start x y
  have finish : z m = y := by
    have e : s m = Fin.last m := Fin.ext (Nat.min_self m)
    change restore x (gridState p (s m)) = y
    rw [e]; exact grid_finish x y
  have bal := cumulative_balanced hm
  let path := chain z (by rw [start]; intro i j k; have := hx i j k; omega) m (fun t ht => by
    let h : Fin m := ⟨t,ht⟩
    obtain ⟨left,right⟩ := grid_midpoint p bal h
    have lo := grid_boundaries hm h.castSucc
    have hi := grid_boundaries hm h.succ
    have bound : (t : Int) < (m : Int) := Int.ofNat_lt.mpr ht
    let leftValues := storeState (gridState p h.castSucc)
    let rightValues := storeState (gridState p h.succ)
    let q := sweep hx hy (by change 0 ≤ 2*(t:Int)+1; omega)
      (by change 2*(t:Int)+1 ≤ 2*(m:Int); omega) (by change 0 < 2*(m:Int); omega)
      (readState leftValues) (readState rightValues)
      (by simpa only [leftValues,rightValues,read_store] using left) (by simpa only [leftValues,rightValues,read_store] using right)
      (by simp only [leftValues,rightValues,read_store]; exact grid_balanced p bal _)
      (by simp only [leftValues,rightValues,read_store]; exact grid_balanced p bal _)
      (by simp only [leftValues,rightValues,read_store]; exact lo.1.trans hi.1.symm)
      (by simp only [leftValues,rightValues,read_store]; exact lo.2.trans hi.2.symm)
    have a : s t = h.castSucc := Fin.ext (Nat.min_eq_left (by omega))
    have b : s (t+1) = h.succ := Fin.ext (Nat.min_eq_left (by omega))
    exact ⟨q.val, by dsimp only [z]; rw [a,b]; simpa only [leftValues,rightValues,read_store] using q.property⟩)
  exact ⟨path.val, by rw [← start,← finish]; exact path.property⟩

theorem generate_replay {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y)
    (hm : SameMargins x y) : replay x (generate hx hy hm).val = some y :=
  (replay_spec _ _ _).mpr (generate hx hy hm).property

theorem conjecture14 (_hi : 3 < I) (_hj : 3 < J) (_hk : 3 < K)
    {x y : Table I J K} (hx : Nonnegative x) (hy : Nonnegative y) (hm : SameMargins x y) :
    ∃ ms, replay x ms = some y := ⟨_, generate_replay hx hy hm⟩

end MinusOne.Connectivity
