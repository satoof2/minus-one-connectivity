import MatrixRounding

namespace MinusOne.Prefix
open Cycle

abbrev State (I J K : Nat) := Fin (K + 1) → Matrix I J

def Nonnegative (x : Table I J K) := ∀ i j k, 0 ≤ x i j k

def SameMargins (x y : Table I J K) :=
  (∀ j k, axisSum I (fun i => x i j k) = axisSum I (fun i => y i j k)) ∧
  (∀ i k, axisSum J (fun j => x i j k) = axisSum J (fun j => y i j k)) ∧
  (∀ i j, axisSum K (x i j) = axisSum K (y i j))

def cumulative (x y : Table I J K) : State I J K :=
  fun b i j => axisSum b.val (fun t =>
    let k : Fin K := ⟨t.val, by omega⟩
    y i j k - x i j k)

def restore (x : Table I J K) (q : State I J K) : Table I J K :=
  fun i j k => x i j k + q k.succ i j - q k.castSucc i j

def InBox (n d : Int) (p q : State I J K) :=
  ∀ b, MatrixRounding.MatrixRounded n d (p b) (q b)

def replaceAt (q : State I J K) (b : Fin (K+1)) (v : Matrix I J) : State I J K :=
  fun k => if k = b then v else q k

end MinusOne.Prefix
