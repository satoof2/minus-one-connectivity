import PrefixModel

namespace MinusOne.Prefix
open Cycle

def prefixSum (x : Table I J K) (b : Fin (K+1)) (i : Fin I) (j : Fin J) : Int :=
  axisSum b.val (fun t => x i j ⟨t.val, by omega⟩)

def intervalSum (x : Table I J K) (u v : Fin (K+1)) (i : Fin I) (j : Fin J) :=
  prefixSum x v i j - prefixSum x u i j

theorem prefixSum_succ (x : Table I J K) (k : Fin K) (i : Fin I) (j : Fin J) :
    prefixSum x k.succ i j = prefixSum x k.castSucc i j + x i j k := rfl

theorem cumulative_succ (x y : Table I J K) (k : Fin K) (i : Fin I) (j : Fin J) :
    cumulative x y k.succ i j = cumulative x y k.castSucc i j + (y i j k - x i j k) := rfl

private theorem prefix_induction (P : Fin (K+1) → Prop) (base : P 0)
    (step : ∀ k : Fin K, P k.castSucc → P k.succ) (b : Fin (K+1)) : P b :=
  Fin.induction base step b

theorem cumulative_eq (x y : Table I J K) (b : Fin (K+1)) (i : Fin I) (j : Fin J) :
    cumulative x y b i j = prefixSum y b i j - prefixSum x b i j := by
  induction b using prefix_induction with
  | base => rfl
  | step k ih => rw [cumulative_succ, prefixSum_succ, prefixSum_succ, ih]; omega

theorem restore_prefixSum (x : Table I J K) (q : State I J K)
    (b : Fin (K+1)) (i : Fin I) (j : Fin J) :
    prefixSum (restore x q) b i j = prefixSum x b i j + q b i j - q 0 i j := by
  induction b using prefix_induction with
  | base => change 0 = 0 + _ - _; omega
  | step k ih => rw [prefixSum_succ, prefixSum_succ, ih]; unfold restore; omega

theorem interval_nonneg {x : Table I J K} (hx : Nonnegative x) (u v : Fin (K+1)) (huv : u ≤ v)
    (i : Fin I) (j : Fin J) : 0 ≤ intervalSum (K := K) x u v i j := by
  unfold intervalSum
  induction v using prefix_induction with
  | base =>
    have eq : u = 0 := Fin.ext (by change u.val ≤ 0 at huv; change u.val = 0; omega)
    subst u; omega
  | step k ih =>
    by_cases h : u ≤ k.castSucc
    · have := ih h
      have := hx i j k
      rw [prefixSum_succ]; omega
    · have eq : u = k.succ := Fin.ext (by change u.val ≤ k.val+1 at huv; change ¬u.val ≤ k.val at h; change u.val = k.val+1; omega)
      subst u; omega

theorem restore_interval (x : Table I J K) (q : State I J K)
    (u v : Fin (K+1)) (i : Fin I) (j : Fin J) :
    intervalSum (restore x q) u v i j = intervalSum x u v i j + q v i j - q u i j := by
  simp only [intervalSum,restore_prefixSum]; omega

theorem interval_safe {x y : Table I J K} {q : State I J K} {n d : Int}
    (hx : Nonnegative x) (hy : Nonnegative y) (hn : 0 ≤ n) (hnd : n ≤ d) (hd : 0 < d)
    (box : InBox n d (cumulative x y) q) (u v : Fin (K+1)) (huv : u ≤ v)
    (i : Fin I) (j : Fin J) : -1 ≤ intervalSum (restore x q) u v i j := by
  let X := intervalSum x u v i j
  let Y := intervalSum y u v i j
  have mix := Int.mul_nonneg (show 0 ≤ d-n by omega) (interval_nonneg hx u v huv i j)
  have mix' := Int.mul_nonneg hn (interval_nonneg hy u v huv i j)
  change 0 ≤ (d-n)*X at mix
  change 0 ≤ n*Y at mix'
  rw [Int.sub_mul] at mix
  have diff : cumulative x y v i j - cumulative x y u i j = Y-X := by
    simp only [X,Y,intervalSum,cumulative_eq]; omega
  have scaled := congrArg (fun a : Int => n*a) diff
  simp only [Int.mul_sub] at scaled
  have lo := (box v i j).1
  have hi := (box u i j).2
  rw [restore_interval]
  change -1 ≤ X + q v i j - q u i j
  apply Classical.byContradiction
  intro bad
  have cap := Int.mul_le_mul_of_nonneg_left (show X + q v i j - q u i j ≤ -2 by omega)
    (show 0 ≤ d by omega)
  simp only [Int.mul_sub,Int.mul_add,Int.mul_neg] at cap
  omega

theorem restore_safe {x y : Table I J K} {q : State I J K} {n d : Int}
    (hx : Nonnegative x) (hy : Nonnegative y) (hn : 0 ≤ n) (hnd : n ≤ d) (hd : 0 < d)
    (box : InBox n d (cumulative x y) q) : Safe (restore x q) := by
  intro i j k
  have := interval_safe hx hy hn hnd hd box k.castSucc k.succ (by change k.val ≤ k.val+1; omega) i j
  simp only [intervalSum,prefixSum_succ] at this; omega

theorem restore_pairSafe {x y : Table I J K} {q : State I J K} {n d : Int}
    (hx : Nonnegative x) (hy : Nonnegative y) (hn : 0 ≤ n) (hnd : n ≤ d) (hd : 0 < d)
    (box : InBox n d (cumulative x y) q) (l : Pair K)
    (adj : l.neg.val = l.pos.val + 1) : PairSafe l (restore x q) := by
  intro i j
  have join : l.neg.castSucc = l.pos.succ := Fin.ext adj
  have h := interval_safe hx hy hn hnd hd box l.pos.castSucc l.neg.succ
    (by change l.pos.val ≤ l.neg.val+1; omega) i j
  unfold intervalSum at h
  rw [prefixSum_succ,join,prefixSum_succ] at h
  omega

end MinusOne.Prefix
