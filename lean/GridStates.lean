import PrefixSafety
import TimeGrid

namespace MinusOne.Prefix
open Cycle MatrixRounding

def entries (p : State I J K) : List Int :=
  (List.finRange (K+1)).flatMap fun b =>
    (List.finRange I).flatMap fun i => List.ofFn (p b i)

private theorem inRange (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]

theorem mem_entries (p : State I J K) (b : Fin (K+1)) (i : Fin I) (j : Fin J) :
    p b i j ∈ entries p := by
  apply List.mem_flatMap.mpr
  refine ⟨b, inRange b, List.mem_flatMap.mpr ⟨i, inRange i, List.mem_ofFn.mpr ⟨j,rfl⟩⟩⟩

theorem cumulative_balanced {x y : Table I J K} (hm : SameMargins x y) (b : Fin (K+1)) :
    Balanced (cumulative x y b) := by
  induction b using Fin.induction with
  | zero => exact ⟨fun _ => axisSum_zero _, fun _ => axisSum_zero _⟩
  | succ k ih =>
    constructor
    · intro i
      change axisSum J (fun j => cumulative x y k.succ i j) = 0
      simp only [cumulative_succ,axisSum_add,axisSum_sub,ih.1 i,hm.2.1 i k,Int.sub_self,Int.add_zero]
    · intro j
      change axisSum I (fun i => cumulative x y k.succ i j) = 0
      simp only [cumulative_succ,axisSum_add,axisSum_sub,ih.2 j,hm.1 j k,Int.sub_self,Int.add_zero]

theorem cumulative_last {x y : Table I J K} (hm : SameMargins x y) :
    cumulative x y (Fin.last K) = fun _ _ => 0 := by
  funext i j
  rw [cumulative_eq]
  change axisSum K (y i j) - axisSum K (x i j) = 0
  rw [hm.2.2 i j,Int.sub_self]

def gridSize (p : State I J K) := TimeGrid.size (entries p)

theorem grid_pos (p : State I J K) : 0 < (gridSize p : Int) :=
  Int.ofNat_pos.mpr (TimeGrid.positive _)

def gridState (p : State I J K) (s : Fin (gridSize p + 1)) : State I J K :=
  fun b => roundMatrix s.val (gridSize p) (p b)

theorem grid_balanced (p : State I J K) (hp : ∀ b, Balanced (p b))
    (s : Fin (gridSize p + 1)) (b : Fin (K+1)) : Balanced (gridState p s b) :=
  roundMatrix_balanced _ _ _ (grid_pos p) (hp b)

theorem grid_box (p : State I J K) (hp : ∀ b, Balanced (p b))
    (s : Fin (gridSize p + 1)) : InBox s.val (gridSize p) p (gridState p s) :=
  fun b => roundMatrix_rounded _ _ _ (grid_pos p) (hp b).1 (hp b).2

theorem grid_boundaries {x y : Table I J K} (hm : SameMargins x y)
    (s : Fin (gridSize (cumulative x y)+1)) :
    gridState (cumulative x y) s 0 = (fun _ _ => 0) ∧
    gridState (cumulative x y) s (Fin.last K) = (fun _ _ => 0) := by
  constructor
  · exact roundMatrix_zero_matrix _ _
  · unfold gridState
    simp only [cumulative_last hm,roundMatrix_zero_matrix]

theorem grid_start (x y : Table I J K) :
    restore x (gridState (cumulative x y) 0) = x := by
  funext i j k
  simp [restore,gridState,roundMatrix_zero_num]

theorem grid_finish (x y : Table I J K) :
    restore x (gridState (cumulative x y) (Fin.last _)) = y := by
  funext i j k
  simp only [restore,gridState,Fin.val_last,roundMatrix_self_den _ _ (grid_pos _),cumulative_succ]
  omega

theorem grid_midpoint (p : State I J K) (hp : ∀ b, Balanced (p b)) (h : Fin (gridSize p)) :
    InBox (2*(h.val : Int)+1) (2*(gridSize p : Int)) p (gridState p h.castSucc) ∧
    InBox (2*(h.val : Int)+1) (2*(gridSize p : Int)) p (gridState p h.succ) := by
  constructor
  · intro b i j
    apply TimeGrid.midpoint (entries p) _ (mem_entries p b i j) h
    exact Or.inl (grid_box p hp h.castSucc b i j)
  · intro b i j
    apply TimeGrid.midpoint (entries p) _ (mem_entries p b i j) h
    exact Or.inr (grid_box p hp h.succ b i j)

end MinusOne.Prefix
