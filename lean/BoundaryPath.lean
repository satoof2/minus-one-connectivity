import PrefixModel
import SignedCycles

namespace MinusOne.BoundaryPath
open Cycle Prefix SignedCycles

/-- Entrywise matrix addition. -/
abbrev matAdd {I J : Nat} (A B : Matrix I J) : Matrix I J :=
  fun i j => A i j + B i j

/-- Entrywise matrix subtraction. -/
abbrev matSub {I J : Nat} (A B : Matrix I J) : Matrix I J :=
  fun i j => A i j - B i j

/-- Adjacent layer pair `(b - 1, b)` straddling internal boundary `b` (`0 < b < K`).
    Adding `+1` to boundary `b` adds `+1` to layer `b - 1` (`pos`) and `-1` to layer `b` (`neg`). -/
def adjLayers {K : Nat} (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K) : Pair K where
  pos := ⟨b.val - 1, by omega⟩
  neg := ⟨b.val, hbK⟩
  distinct := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega

theorem adjLayers_adj {K : Nat} (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K) :
    (adjLayers b hb0 hbK).neg.val = (adjLayers b hb0 hbK).pos.val + 1 := by
  dsimp [adjLayers]
  omega

/-- Intermediate state obtained after applying the partial circuit prefix `pre` at boundary `b`. -/
abbrev prefixState {I J K : Nat} (Q : State I J K) (b : Fin (K + 1))
    (pre : List (Circuit I J)) : State I J K :=
  replaceAt Q b (matAdd (Q b) (total pre))

/-! ## Endpoint-box preservation along circuit prefixes -/

/-- Convexity of the 1D rounding interval: if `q₀` and `t` are valid roundings of `(n/d) * p`
    and `s` lies between `0` and `t - q₀`, then `q₀ + s` is also a valid rounding. -/
theorem rounded_of_between {n d p q₀ t s : Int}
    (hq : MatrixRounding.Rounded n d p q₀)
    (ht : MatrixRounding.Rounded n d p t)
    (hbet : between 0 s (t - q₀)) :
    MatrixRounding.Rounded n d p (q₀ + s) := by
  unfold MatrixRounding.Rounded at hq ht ⊢
  unfold between at hbet
  have hd_nonneg : 0 ≤ d := by omega
  by_cases hdir : 0 ≤ t - q₀
  · have hs_lo : q₀ ≤ q₀ + s := by omega
    have hs_hi : q₀ + s ≤ t := by omega
    have hmul_lo : d * q₀ ≤ d * (q₀ + s) :=
      Int.mul_le_mul_of_nonneg_left hs_lo hd_nonneg
    have hmul_hi : d * (q₀ + s) ≤ d * t :=
      Int.mul_le_mul_of_nonneg_left hs_hi hd_nonneg
    omega
  · have hs_lo : t ≤ q₀ + s := by omega
    have hs_hi : q₀ + s ≤ q₀ := by omega
    have hmul_lo : d * t ≤ d * (q₀ + s) :=
      Int.mul_le_mul_of_nonneg_left hs_lo hd_nonneg
    have hmul_hi : d * (q₀ + s) ≤ d * q₀ :=
      Int.mul_le_mul_of_nonneg_left hs_hi hd_nonneg
    omega

/-- If both `Q` and `replaceAt Q b T` belong to `InBox n d P`, then every prefix state
    `replaceAt Q b (Q b + total pre)` from a decomposition certificate of `T - Q b`
    also belongs to `InBox n d P`. -/
theorem prefixState_inBox {I J K : Nat} {n d : Int}
    {P Q : State I J K} {b : Fin (K + 1)} {T : Matrix I J}
    (hQ : InBox n d P Q)
    (hT : InBox n d P (replaceAt Q b T))
    (cert : Certificate (matSub T (Q b)))
    (pre post : List (Circuit I J))
    (hsplit : cert.cycles = pre ++ post) :
    InBox n d P (prefixState Q b pre) := by
  intro m i j
  unfold prefixState replaceAt
  by_cases hmb : m = b
  · subst hmb
    simp only [↓reduceIte]
    have hQm : MatrixRounding.Rounded n d (P m i j) (Q m i j) := hQ m i j
    have hTm : MatrixRounding.Rounded n d (P m i j) (T i j) := by
      have h := hT m i j
      simpa [replaceAt] using h
    have hbet : between 0 (total pre i j) (T i j - Q m i j) :=
      cert.prefixes pre post hsplit i j
    exact rounded_of_between hQm hTm hbet
  · simp only [hmb, ↓reduceIte]
    exact hQ m i j

/-- Replacing boundary `b` of an `InBox` state `Q` with a matrix `T` that is rounded for `P b`
    preserves `InBox`. -/
theorem replaceAt_inBox {I J K : Nat} {n d : Int}
    {P Q : State I J K} {b : Fin (K + 1)} {T : Matrix I J}
    (hQ : InBox n d P Q)
    (hT : MatrixRounding.MatrixRounded n d (P b) T) :
    InBox n d P (replaceAt Q b T) := by
  intro m i j
  unfold replaceAt
  by_cases h : m = b
  · subst h; simpa using hT i j
  · simpa [h] using hQ m i j

/-! ## Relation between `restore` updates at an internal boundary and `Cycle.shift` -/

theorem replaceAt_self {I J K : Nat} (Q : State I J K) (b : Fin (K + 1)) :
    replaceAt Q b (Q b) = Q := by
  funext m
  unfold replaceAt
  by_cases h : m = b
  · subst h; simp
  · simp [h]

theorem prefixState_nil {I J K : Nat} (Q : State I J K) (b : Fin (K + 1)) :
    prefixState Q b [] = Q := by
  have hzero : matAdd (Q b) (total ([] : List (Circuit I J))) = Q b := by
    funext i j
    simp [matAdd, total]
  unfold prefixState
  rw [hzero, replaceAt_self]

theorem prefixState_all {I J K : Nat} (Q : State I J K) (b : Fin (K + 1)) (T : Matrix I J)
    (cert : Certificate (matSub T (Q b))) :
    prefixState Q b cert.cycles = replaceAt Q b T := by
  have hexact : matAdd (Q b) (total cert.cycles) = T := by
    rw [cert.exactSum]
    funext i j
    dsimp [matAdd, matSub]
    omega
  unfold prefixState
  rw [hexact]

theorem total_append {I J : Nat} (xs ys : List (Circuit I J)) :
    total (xs ++ ys) = matAdd (total xs) (total ys) := by
  induction xs with
  | nil =>
    funext i j
    simp [total, matAdd]
  | cons c xs ih =>
    funext i j
    simp only [List.cons_append, total, ih, matAdd]
    omega

theorem total_singleton {I J : Nat} (c : Circuit I J) :
    total [c] = c.value := by
  funext i j
  simp [total]

/-- Adding a matrix increment `C` at internal boundary `b` changes `restore X` by
    `Cycle.shift (adjLayers b hb0 hbK) C`. -/
theorem restore_replaceAt_add {I J K : Nat}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (V C : Matrix I J) :
    restore X (replaceAt Q b (matAdd V C)) =
      Cycle.shift (adjLayers b hb0 hbK) C (restore X (replaceAt Q b V)) := by
  funext i j k
  unfold restore replaceAt Cycle.shift pulse adjLayers matAdd
  dsimp only
  have hsucc_iff : (k.succ = b) ↔ (k.val = b.val - 1) := by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ] at hv
      omega
    · intro h
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
  have hcast_iff : (k.castSucc = b) ↔ (k.val = b.val) := by
    constructor
    · intro h
      exact congrArg Fin.val h
    · intro h
      exact Fin.ext h
  by_cases hpos : k.val = b.val - 1
  · have hs : k.succ = b := hsucc_iff.mpr hpos
    have hc : k.castSucc ≠ b := fun h => by have := hcast_iff.mp h; omega
    have hneg : k.val ≠ b.val := by omega
    rw [if_pos hs, if_neg hc, if_pos hs, if_neg hc, if_pos hpos, if_neg hneg]
    omega
  · by_cases hneg : k.val = b.val
    · have hs : k.succ ≠ b := fun h => hpos (hsucc_iff.mp h)
      have hc : k.castSucc = b := hcast_iff.mpr hneg
      rw [if_neg hs, if_pos hc, if_neg hs, if_pos hc, if_neg hpos, if_pos hneg]
      omega
    · have hs : k.succ ≠ b := fun h => hpos (hsucc_iff.mp h)
      have hc : k.castSucc ≠ b := fun h => hneg (hcast_iff.mp h)
      rw [if_neg hs, if_neg hc, if_neg hs, if_neg hc, if_neg hpos, if_neg hneg]
      omega

/-- Appending one circuit `c` to `pre` shifts `restore X (prefixState Q b pre)` by `c.value`
    (equivalently `Cycle.delta c.row c.col c.rest`) across `adjLayers b hb0 hbK`. -/
theorem restore_prefixState_step {I J K : Nat}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (pre : List (Circuit I J)) (c : Circuit I J) :
    restore X (prefixState Q b (pre ++ [c])) =
      Cycle.shift (adjLayers b hb0 hbK) c.value (restore X (prefixState Q b pre)) := by
  have hmat : matAdd (Q b) (total (pre ++ [c])) = matAdd (matAdd (Q b) (total pre)) c.value := by
    rw [total_append, total_singleton]
    funext i j
    dsimp [matAdd]
    omega
  unfold prefixState
  rw [hmat]
  exact restore_replaceAt_add X Q b hb0 hbK (matAdd (Q b) (total pre)) c.value

/-! ## Concatenating basic move sequences across all circuits at a single boundary -/

theorem valid_append {I J K : Nat} {x y z : Table I J K}
    {ms ns : List (Move I J K)}
    (p : Valid x ms y) (q : Valid y ns z) :
    Valid x (ms ++ ns) z := by
  induction p with
  | stop => exact q
  | step h _ ih => exact .step h (ih q)

private def generateAlong {I J K : Nat}
    {n d : Int} {P : State I J K}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Matrix I J)
    (hQ : InBox n d P Q)
    (hT : InBox n d P (replaceAt Q b T))
    (hsafe : ∀ q : State I J K, InBox n d P q → Safe (restore X q))
    (hpair : ∀ q : State I J K, InBox n d P q → PairSafe (adjLayers b hb0 hbK) (restore X q))
    (cert : Certificate (matSub T (Q b))) :
    ∀ (pre post : List (Circuit I J)),
      cert.cycles = pre ++ post →
      { ms : List (Move I J K) //
        Valid (restore X (prefixState Q b pre)) ms (restore X (prefixState Q b cert.cycles)) }
  | pre, [], hsplit =>
    let hbox_pre : InBox n d P (prefixState Q b pre) :=
      prefixState_inBox hQ hT cert pre [] hsplit
    let hx : Safe (restore X (prefixState Q b pre)) := hsafe _ hbox_pre
    have heq : cert.cycles = pre := by simpa using hsplit
    ⟨[], by rw [heq]; exact Valid.stop hx⟩
  | pre, c :: post, hsplit =>
    let l := adjLayers b hb0 hbK
    let hbox_pre : InBox n d P (prefixState Q b pre) :=
      prefixState_inBox hQ hT cert pre (c :: post) hsplit
    let hsplit_next : cert.cycles = (pre ++ [c]) ++ post := by
      simpa [List.append_assoc] using hsplit
    let hbox_next : InBox n d P (prefixState Q b (pre ++ [c])) :=
      prefixState_inBox hQ hT cert (pre ++ [c]) post hsplit_next
    let hx : Safe (restore X (prefixState Q b pre)) := hsafe _ hbox_pre
    let hp : PairSafe l (restore X (prefixState Q b pre)) := hpair _ hbox_pre
    have hshift_eq :
        Cycle.shift l (delta c.row c.col c.rest) (restore X (prefixState Q b pre)) =
          restore X (prefixState Q b (pre ++ [c])) := by
      rw [delta_boundary]
      change Cycle.shift l c.value (restore X (prefixState Q b pre)) =
        restore X (prefixState Q b (pre ++ [c]))
      exact (restore_prefixState_step X Q b hb0 hbK pre c).symm
    let hy : Safe (Cycle.shift l (delta c.row c.col c.rest) (restore X (prefixState Q b pre))) := by
      rw [hshift_eq]
      exact hsafe _ hbox_next
    let stepMoves := Cycle.generate l c.row c.col c.rest c.rows c.cols
      (restore X (prefixState Q b pre)) hx hp hy
    have hvalid_step :
        Valid (restore X (prefixState Q b pre)) stepMoves.val
          (restore X (prefixState Q b (pre ++ [c]))) := by
      simpa [hshift_eq] using stepMoves.property
    let tailMoves := generateAlong X Q b hb0 hbK T hQ hT hsafe hpair cert
      (pre ++ [c]) post hsplit_next
    ⟨stepMoves.val ++ tailMoves.val, valid_append hvalid_step tailMoves.property⟩

/-- Computable basic-move sequence moving internal boundary `b` from `Q b` to `T`,
    given zero-margin proofs directly on `H = T - Q b` and safety callbacks from `D`. -/
def transitionOfDiffMargins {I J K : Nat}
    {n d : Int} {P : State I J K}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Matrix I J)
    (hH_rows : ∀ i : Fin I, axisSum J (fun j => T i j - Q b i j) = 0)
    (hH_cols : ∀ j : Fin J, axisSum I (fun i => T i j - Q b i j) = 0)
    (hQ : InBox n d P Q)
    (hT : InBox n d P (replaceAt Q b T))
    (hsafe : ∀ q : State I J K, InBox n d P q → Safe (restore X q))
    (hpair : ∀ q : State I J K, InBox n d P q → PairSafe (adjLayers b hb0 hbK) (restore X q)) :
    { ms : List (Move I J K) //
      Valid (restore X Q) ms (restore X (replaceAt Q b T)) } :=
  let cert := certifiedDecomposition (matSub T (Q b)) hH_rows hH_cols
  let res := generateAlong X Q b hb0 hbK T hQ hT hsafe hpair cert [] cert.cycles (by simp)
  let ms : List (Move I J K) := res.val
  have hv : Valid (restore X (prefixState Q b [])) ms (restore X (prefixState Q b cert.cycles)) :=
    res.property
  ⟨ms, by
    rw [prefixState_nil Q b, prefixState_all Q b T cert] at hv
    exact hv⟩

/-- Computable basic-move sequence moving internal boundary `b` from `Q b` to `T`,
    given zero-margin proofs on `Q b` and `T` individually. -/
def transition {I J K : Nat}
    {n d : Int} {P : State I J K}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Matrix I J)
    (hQ_rows : MatrixRounding.RowSumZero (Q b))
    (hQ_cols : MatrixRounding.ColSumZero (Q b))
    (hT_rows : MatrixRounding.RowSumZero T)
    (hT_cols : MatrixRounding.ColSumZero T)
    (hQ : InBox n d P Q)
    (hT : InBox n d P (replaceAt Q b T))
    (hsafe : ∀ q : State I J K, InBox n d P q → Safe (restore X q))
    (hpair : ∀ q : State I J K, InBox n d P q → PairSafe (adjLayers b hb0 hbK) (restore X q)) :
    { ms : List (Move I J K) //
      Valid (restore X Q) ms (restore X (replaceAt Q b T)) } :=
  transitionOfDiffMargins X Q b hb0 hbK T
    (MatrixRounding.sub_rowSum hT_rows hQ_rows)
    (MatrixRounding.sub_colSum hT_cols hQ_cols)
    hQ hT hsafe hpair

theorem transitionOfDiffMargins_replay {I J K : Nat}
    {n d : Int} {P : State I J K}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Matrix I J)
    (hH_rows : ∀ i : Fin I, axisSum J (fun j => T i j - Q b i j) = 0)
    (hH_cols : ∀ j : Fin J, axisSum I (fun i => T i j - Q b i j) = 0)
    (hQ : InBox n d P Q)
    (hT : InBox n d P (replaceAt Q b T))
    (hsafe : ∀ q : State I J K, InBox n d P q → Safe (restore X q))
    (hpair : ∀ q : State I J K, InBox n d P q → PairSafe (adjLayers b hb0 hbK) (restore X q)) :
    replay (restore X Q)
      (transitionOfDiffMargins X Q b hb0 hbK T hH_rows hH_cols hQ hT hsafe hpair).val =
      some (restore X (replaceAt Q b T)) :=
  (replay_spec _ _ _).mpr
    (transitionOfDiffMargins X Q b hb0 hbK T hH_rows hH_cols hQ hT hsafe hpair).property

theorem transition_replay {I J K : Nat}
    {n d : Int} {P : State I J K}
    (X : Table I J K) (Q : State I J K)
    (b : Fin (K + 1)) (hb0 : 0 < b.val) (hbK : b.val < K)
    (T : Matrix I J)
    (hQ_rows : MatrixRounding.RowSumZero (Q b))
    (hQ_cols : MatrixRounding.ColSumZero (Q b))
    (hT_rows : MatrixRounding.RowSumZero T)
    (hT_cols : MatrixRounding.ColSumZero T)
    (hQ : InBox n d P Q)
    (hT : InBox n d P (replaceAt Q b T))
    (hsafe : ∀ q : State I J K, InBox n d P q → Safe (restore X q))
    (hpair : ∀ q : State I J K, InBox n d P q → PairSafe (adjLayers b hb0 hbK) (restore X q)) :
    replay (restore X Q)
      (transition X Q b hb0 hbK T hQ_rows hQ_cols hT_rows hT_cols hQ hT hsafe hpair).val =
      some (restore X (replaceAt Q b T)) :=
  (replay_spec _ _ _).mpr
    (transition X Q b hb0 hbK T hQ_rows hQ_cols hT_rows hT_cols hQ hT hsafe hpair).property

end MinusOne.BoundaryPath
