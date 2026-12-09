import Cycle

namespace MinusOne.MatrixRounding
open Cycle

/-- Entrywise rounding predicate: `q` is a valid rounding of `(n / d) * p`. -/
abbrev Rounded (n d p q : Int) : Prop :=
  -d < d * q - n * p ∧ d * q - n * p < d

/-- Matrix-level rounding predicate applied entrywise. -/
abbrev MatrixRounded {I J : Nat} (n d : Int) (P Q : Matrix I J) : Prop :=
  ∀ i j, -d < d * Q i j - n * P i j ∧ d * Q i j - n * P i j < d

/-- Every row of `M` sums to zero. -/
abbrev RowSumZero {I J : Nat} (M : Matrix I J) : Prop :=
  ∀ i : Fin I, axisSum J (fun j => M i j) = 0

/-- Every column of `M` sums to zero. -/
abbrev ColSumZero {I J : Nat} (M : Matrix I J) : Prop :=
  ∀ j : Fin J, axisSum I (fun i => M i j) = 0

/-- Both row sums and column sums of `M` vanish. -/
abbrev Balanced {I J : Nat} (M : Matrix I J) : Prop :=
  RowSumZero M ∧ ColSumZero M

/-! ## Finite-sum and modular-degree lemmas -/

theorem axisSum_zero (n : Nat) : axisSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [axisSum, ih]

theorem axisSum_add (n : Nat) (f g : Fin n → Int) :
    axisSum n (fun i => f i + g i) = axisSum n f + axisSum n g := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, ih]
    omega

theorem axisSum_sub (n : Nat) (f g : Fin n → Int) :
    axisSum n (fun i => f i - g i) = axisSum n f - axisSum n g := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, ih]
    omega

theorem axisSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    axisSum n (fun i => c * f i) = c * axisSum n f := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, ih, Int.mul_add]

theorem axisSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    axisSum n (fun i => f i * c) = axisSum n f * c := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, ih, Int.add_mul]

private theorem axisSum_ite_val (n a : Nat) (w : Int) :
    axisSum n (fun i => if i.val = a then w else 0) = if a < n then w else 0 := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum, Fin.coe_castSucc, Fin.val_last, ih]
    split <;> split <;> split <;> omega

theorem axisSum_ite_eq {n : Nat} (k : Fin n) (w : Int) :
    axisSum n (fun i => if i = k then w else 0) = w := by
  have h : (fun i : Fin n => if i = k then w else 0) =
      (fun i : Fin n => if i.val = k.val then w else 0) := by
    funext i
    by_cases h1 : i = k
    · subst h1; simp
    · have h2 : i.val ≠ k.val := fun hv => h1 (Fin.ext hv)
      simp [h1, h2]
  rw [h, axisSum_ite_val, if_pos k.isLt]

theorem axisSum_spike {n : Nat} (a : Fin n) :
    axisSum n (fun i => spike a i) = 1 :=
  axisSum_ite_eq a 1

theorem axisSum_mod_zero (n : Nat) (d : Int) (f : Fin n → Int)
    (h : ∀ i : Fin n, f i % d = 0) :
    (axisSum n f) % d = 0 := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    simp only [axisSum]
    rw [Int.add_emod, ih (fun i => f i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]
    simp

private def findOtherFrac {n : Nat} (d : Int) (f : Fin n → Int) (k : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (i ≠ k ∧ f i % d ≠ 0))

private theorem mem_finRange {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  unfold List.finRange
  exact List.mem_ofFn.mpr ⟨x, rfl⟩

private theorem findOtherFrac_some {n : Nat} (d : Int) (f : Fin n → Int) (k : Fin n)
    (hsum : (axisSum n f) % d = 0) (hk : f k % d ≠ 0) :
    ∃ k' : Fin n, findOtherFrac d f k = some k' ∧ k' ≠ k ∧ f k' % d ≠ 0 := by
  unfold findOtherFrac
  cases hfind : (List.finRange n).find? (fun i => decide (i ≠ k ∧ f i % d ≠ 0)) with
  | some k' =>
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    exact ⟨k', rfl, hp.1, hp.2⟩
  | none =>
    have hother : ∀ i : Fin n, i ≠ k → f i % d = 0 := by
      intro i hi
      apply Decidable.byContradiction
      intro hfi
      have hnone := (List.find?_eq_none.mp hfind) i (mem_finRange i)
      simp only [decide_eq_true_eq, not_and] at hnone
      exact hnone hi hfi
    let g : Fin n → Int := fun i => f i - (if i = k then f k else 0)
    have hg_mod : ∀ i : Fin n, g i % d = 0 := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [g]
      · simpa [g, hik] using hother i hik
    have hsum_g : (axisSum n g) % d = 0 := axisSum_mod_zero n d g hg_mod
    have hsum_eq : axisSum n g = axisSum n f - f k := by
      dsimp [g]
      rw [axisSum_sub, axisSum_ite_eq]
    rw [hsum_eq] at hsum_g
    have hfk : f k = axisSum n f - (axisSum n f - f k) := by omega
    rw [hfk, Int.sub_emod, hsum, hsum_g] at hk
    simp at hk

/-- Degree-1 elimination: if a finite sum is a multiple of `d` and entry `k` is not,
    there must be another index `k' ≠ k` whose entry is also not a multiple of `d`. -/
theorem exists_other_frac {n : Nat} (d : Int) (f : Fin n → Int) (k : Fin n)
    (hsum : (axisSum n f) % d = 0) (hk : f k % d ≠ 0) :
    ∃ k' : Fin n, k' ≠ k ∧ f k' % d ≠ 0 := by
  obtain ⟨k', _, hne, hmod⟩ := findOtherFrac_some d f k hsum hk
  exact ⟨k', hne, hmod⟩

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_ys : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun heq => hx_not_mem (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem x hz))
    have hle := nodup_length_le hnd_xs hsub'
    have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx_ys
    have hpos : 0 < ys.length := List.length_pos_of_mem hx_ys
    simp only [List.length_cons]
    omega

private theorem nodup_fin_length_le {n : Nat} {xs : List (Fin n)} (hnd : xs.Nodup) :
    xs.length ≤ n := by
  have hle := nodup_length_le hnd (ys := List.finRange n) (fun x _ => mem_finRange x)
  simpa [List.length_finRange] using hle

/-! ## Even cycle extraction in the bipartite graph of non-multiples of `d` -/

/-- Simple alternating even cycle represented in `Cycle.boundary` format. -/
structure EvenCycle (I J : Nat) where
  row : Fin I
  col : Fin J
  rest : List (Edge I J)

def EvenCycle.delta {I J : Nat} (c : EvenCycle I J) : Matrix I J :=
  boundary c.row c.col c.rest

/-- Every visited row `(b, t)` along the chain from column `s` uses two fractional edges
    `(b, s)` and `(b, t)`. -/
def ChainFrac {I J : Nat} (d : Int) (V : Matrix I J) (s : Fin J) : List (Edge I J) → Prop
  | [] => True
  | (b, t) :: es => V b s % d ≠ 0 ∧ V b t % d ≠ 0 ∧ ChainFrac d V t es

/-- Validity of an extracted even cycle in the fractional graph of `V` modulo `d`. -/
structure EvenCycle.Valid {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J) : Prop where
  nonempty : c.rest ≠ []
  rows_nodup : (c.row :: c.rest.map Prod.fst).Nodup
  cols_nodup : (c.col :: c.rest.map Prod.snd).Nodup
  start_frac : V c.row c.col % d ≠ 0
  finish_frac : V c.row (finish c.col c.rest) % d ≠ 0
  chain_frac : ChainFrac d V c.col c.rest

private theorem chainFrac_append {I J : Nat} (d : Int) (V : Matrix I J)
    (s : Fin J) (xs ys : List (Edge I J)) :
    ChainFrac d V s (xs ++ ys) ↔ ChainFrac d V s xs ∧ ChainFrac d V (finish s xs) ys := by
  induction xs generalizing s with
  | nil => simp [ChainFrac, finish]
  | cons e xs ih =>
    obtain ⟨b, t⟩ := e
    simp only [List.cons_append, ChainFrac, finish, ih t]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
           fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

private theorem finish_append_singleton {I J : Nat} (s : Fin J) (xs : List (Edge I J)) (e : Edge I J) :
    finish s (xs ++ [e]) = e.2 := by
  induction xs generalizing s with
  | nil => simp [finish]
  | cons x xs ih =>
    obtain ⟨b, t⟩ := x
    simpa [finish] using ih t

private theorem finish_mem_snd {I J : Nat} :
    ∀ (s : Fin J) (es : List (Edge I J)), es ≠ [] → finish s es ∈ es.map Prod.snd
  | _, [], hne => False.elim (hne rfl)
  | _, [(_, t)], _ => by simp [finish]
  | _, (_, t) :: e₂ :: rest, _ => by
    have hrec := finish_mem_snd t (e₂ :: rest) (by simp)
    simpa [finish] using Or.inr hrec

private def splitBefore {α : Type} (p : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | x :: xs =>
    if p x then some ([], x, xs)
    else match splitBefore p xs with
      | none => none
      | some (pre, hit, suf) => some (x :: pre, hit, suf)

private theorem splitBefore_spec {α : Type} (p : α → Bool) :
    ∀ {xs pre : List α} {hit : α} {suf : List α},
      splitBefore p xs = some (pre, hit, suf) → xs = pre ++ hit :: suf ∧ p hit = true
  | [], _, _, _, h => by simp [splitBefore] at h
  | x :: xs, pre, hit, suf, h => by
    unfold splitBefore at h
    split at h
    · rename_i hpx
      cases h
      exact ⟨rfl, hpx⟩
    · cases hrec : splitBefore p xs with
      | none => simp [hrec] at h
      | some triple =>
        obtain ⟨pre', hit', suf'⟩ := triple
        simp only [hrec] at h
        cases h
        obtain ⟨heq, hphit⟩ := splitBefore_spec p hrec
        exact ⟨by simp [heq], hphit⟩

private theorem splitBefore_of_mem {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {w : α}, w ∈ xs → p w = true →
      ∃ pre hit suf, splitBefore p xs = some (pre, hit, suf)
  | [], _, hw, _ => by cases hw
  | x :: xs, w, hw, hpw => by
    unfold splitBefore
    by_cases hpx : p x = true
    · simp [hpx]
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      cases List.mem_cons.mp hw with
      | inl hwx => subst hwx; exact False.elim (hpx hpw)
      | inr hw_xs =>
        obtain ⟨pre, hit, suf, hrec⟩ := splitBefore_of_mem p hw_xs hpw
        exact ⟨x :: pre, hit, suf, by simp [hrec]⟩

private theorem nodup_prefix {α : Type} :
    ∀ {xs ys : List α}, (xs ++ ys).Nodup → xs.Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, ys, h => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    exact List.nodup_cons.mpr ⟨h.1.1, nodup_prefix h.2⟩

private theorem nodup_disjoint {α : Type} :
    ∀ {xs ys : List α}, (xs ++ ys).Nodup → ∀ x ∈ xs, x ∉ ys
  | [], _, _, _, hx => by cases hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at h
    cases List.mem_cons.mp hx with
    | inl hxa => subst hxa; exact h.1.2
    | inr hxxs => exact nodup_disjoint h.2 x hxxs

private def walkCycle {I J : Nat} (d : Int) (V : Matrix I J) :
    Nat → Fin I → Fin J → List (Edge I J) → Option (EvenCycle I J)
  | 0, _, _, _ => none
  | fuel + 1, a, s, es => do
    let t ← findOtherFrac d (fun j => V a j) s
    match splitBefore (fun e => decide (e.2 = t)) es with
    | some (pre, hit, _) =>
      some ⟨a, s, pre ++ [hit]⟩
    | none =>
      let b ← findOtherFrac d (fun i => V i t) a
      let path := (a, s) :: es
      match splitBefore (fun e => decide (e.1 = b)) path with
      | some (pre, _, _) =>
        some ⟨b, t, pre⟩
      | none =>
        walkCycle d V fuel b t path

private theorem walkCycle_some {I J : Nat} (d : Int) (V : Matrix I J)
    (hrow : ∀ i : Fin I, (axisSum J (fun j => V i j)) % d = 0)
    (hcol : ∀ j : Fin J, (axisSum I (fun i => V i j)) % d = 0) :
    ∀ (fuel : Nat) (a : Fin I) (s : Fin J) (es : List (Edge I J)),
      es.length + fuel = I →
      V a s % d ≠ 0 →
      ChainFrac d V s es →
      (a :: es.map Prod.fst).Nodup →
      (s :: es.map Prod.snd).Nodup →
      ∃ c : EvenCycle I J, walkCycle d V fuel a s es = some c ∧ c.Valid d V
  | 0, a, _, es, hlen, _, _, hr, _ => by
    have hle := nodup_fin_length_le hr
    simp only [List.length_cons, List.length_map] at hle
    omega
  | fuel + 1, a, s, es, hlen, hvas, hchain, hr, hc => by
    obtain ⟨t, ht_eq, ht_ne, hvat⟩ := findOtherFrac_some d (fun j => V a j) s (hrow a) hvas
    unfold walkCycle
    simp only [bind, Option.bind, ht_eq]
    cases hsplitCol : splitBefore (fun e : Edge I J => decide (e.2 = t)) es with
    | some triple =>
      obtain ⟨pre, hit, suf⟩ := triple
      obtain ⟨hes_eq, hhit_t⟩ := splitBefore_spec _ hsplitCol
      simp only [decide_eq_true_eq] at hhit_t
      refine ⟨⟨a, s, pre ++ [hit]⟩, rfl, ?_⟩
      have hes_assoc : es = (pre ++ [hit]) ++ suf := by simp [hes_eq]
      have hr' : (a :: (pre ++ [hit]).map Prod.fst).Nodup := by
        have : a :: es.map Prod.fst = (a :: (pre ++ [hit]).map Prod.fst) ++ suf.map Prod.fst := by
          simp [hes_assoc]
        rw [this] at hr
        exact nodup_prefix hr
      have hc' : (s :: (pre ++ [hit]).map Prod.snd).Nodup := by
        have : s :: es.map Prod.snd = (s :: (pre ++ [hit]).map Prod.snd) ++ suf.map Prod.snd := by
          simp [hes_assoc]
        rw [this] at hc
        exact nodup_prefix hc
      have hch' : ChainFrac d V s (pre ++ [hit]) := by
        rw [hes_assoc] at hchain
        exact ((chainFrac_append d V s (pre ++ [hit]) suf).mp hchain).1
      have hfin : finish s (pre ++ [hit]) = t := by
        rw [finish_append_singleton, hhit_t]
      exact {
        nonempty := by simp
        rows_nodup := hr'
        cols_nodup := hc'
        start_frac := hvas
        finish_frac := by simpa [hfin] using hvat
        chain_frac := hch'
      }
    | none =>
      have ht_not_mem_es : t ∉ es.map Prod.snd := by
        intro hmem
        obtain ⟨e, he_es, he_t⟩ := List.mem_map.mp hmem
        obtain ⟨pre, hit, suf, hsome⟩ :=
          splitBefore_of_mem (fun e : Edge I J => decide (e.2 = t)) he_es (decide_eq_true he_t)
        simp [hsplitCol] at hsome
      obtain ⟨b, hb_eq, hb_ne, hvbt⟩ := findOtherFrac_some d (fun i => V i t) a (hcol t) hvat
      simp only [hb_eq]
      let path : List (Edge I J) := (a, s) :: es
      have hchain_path : ChainFrac d V t path := ⟨hvat, hvas, hchain⟩
      have hc_path : (t :: path.map Prod.snd).Nodup := by
        apply List.nodup_cons.mpr
        refine ⟨?_, hc⟩
        simp only [path, List.map_cons, List.mem_cons, not_or]
        exact ⟨ht_ne, ht_not_mem_es⟩
      cases hsplitRow : splitBefore (fun e : Edge I J => decide (e.1 = b)) path with
      | some triple =>
        obtain ⟨pre, hit, suf⟩ := triple
        obtain ⟨hpath_eq, hhit_b⟩ := splitBefore_spec _ hsplitRow
        simp only [decide_eq_true_eq] at hhit_b
        refine ⟨⟨b, t, pre⟩, rfl, ?_⟩
        have hpre_ne : pre ≠ [] := by
          intro hnil
          rw [hnil, List.nil_append] at hpath_eq
          have ha_eq : (a, s) = hit := (List.cons.inj hpath_eq).1
          exact hb_ne (by simpa [← ha_eq] using hhit_b.symm)
        have hr_pre : (b :: pre.map Prod.fst).Nodup := by
          have hr_path : (path.map Prod.fst).Nodup := by simpa [path] using hr
          rw [hpath_eq, List.map_append, List.map_cons, hhit_b] at hr_path
          have hpre_nd : (pre.map Prod.fst).Nodup := nodup_prefix hr_path
          have hb_not_pre : b ∉ pre.map Prod.fst := fun hmem =>
            nodup_disjoint hr_path b hmem (List.mem_cons_self ..)
          exact List.nodup_cons.mpr ⟨hb_not_pre, hpre_nd⟩
        have hc_pre : (t :: pre.map Prod.snd).Nodup := by
          have : t :: path.map Prod.snd =
              (t :: pre.map Prod.snd) ++ (hit :: suf).map Prod.snd := by
            simp [hpath_eq]
          rw [this] at hc_path
          exact nodup_prefix hc_path
        rw [hpath_eq] at hchain_path
        obtain ⟨hch_pre, hch_tail⟩ := (chainFrac_append d V t pre (hit :: suf)).mp hchain_path
        obtain ⟨hit_r, hit_c⟩ := hit
        simp only at hhit_b
        subst hit_r
        have hvbfin : V b (finish t pre) % d ≠ 0 := hch_tail.1
        exact {
          nonempty := hpre_ne
          rows_nodup := hr_pre
          cols_nodup := hc_pre
          start_frac := hvbt
          finish_frac := hvbfin
          chain_frac := hch_pre
        }
      | none =>
        have hb_not_mem_path : b ∉ path.map Prod.fst := by
          intro hmem
          obtain ⟨e, he_path, he_b⟩ := List.mem_map.mp hmem
          obtain ⟨pre, hit, suf, hsome⟩ :=
            splitBefore_of_mem (fun e : Edge I J => decide (e.1 = b)) he_path (decide_eq_true he_b)
          simp [hsplitRow] at hsome
        have hr_next : (b :: path.map Prod.fst).Nodup :=
          List.nodup_cons.mpr ⟨hb_not_mem_path, by simpa [path] using hr⟩
        have hlen_next : path.length + fuel = I := by
          simp only [path, List.length_cons]
          omega
        exact walkCycle_some d V hrow hcol fuel b t path hlen_next hvbt hchain_path hr_next hc_path

/-- Enumeration of all matrix coordinates `(i, j)`. -/
def allCells (I J : Nat) : List (Edge I J) :=
  (List.finRange I).flatMap (fun i => (List.finRange J).map (fun j => (i, j)))

private theorem mem_allCells {I J : Nat} (i : Fin I) (j : Fin J) : (i, j) ∈ allCells I J := by
  unfold allCells
  apply List.mem_flatMap.mpr
  exact ⟨i, mem_finRange i, List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩⟩

private theorem length_allCells (I J : Nat) : (allCells I J).length = I * J := by
  unfold allCells
  have hconst : ∀ xs : List (Fin I),
      (xs.flatMap (fun i => (List.finRange J).map (fun j => (i, j)))).length = xs.length * J := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map,
                 List.length_finRange, ih, List.length_cons, Nat.succ_mul]
      omega
  simpa [List.length_finRange] using hconst (List.finRange I)

/-- Count of matrix entries that are not multiples of `d`. -/
def fracCount {I J : Nat} (d : Int) (V : Matrix I J) : Nat :=
  ((allCells I J).filter (fun e => decide (V e.1 e.2 % d ≠ 0))).length

theorem fracCount_le {I J : Nat} (d : Int) (V : Matrix I J) : fracCount d V ≤ I * J := by
  unfold fracCount
  calc
    ((allCells I J).filter (fun e => decide (V e.1 e.2 % d ≠ 0))).length
        ≤ (allCells I J).length := List.length_filter_le _ _
    _ = I * J := length_allCells I J

/-- Pick a fractional starting edge and extract an even cycle in the fractional graph. -/
def findCycle {I J : Nat} (d : Int) (V : Matrix I J) : Option (EvenCycle I J) := do
  let start ← (allCells I J).find? (fun e => decide (V e.1 e.2 % d ≠ 0))
  walkCycle d V I start.1 start.2 []

theorem findCycle_none_iff {I J : Nat} (d : Int) (V : Matrix I J)
    (hAll : ∀ i j, V i j % d = 0) :
    findCycle d V = none := by
  unfold findCycle
  have hnone : (allCells I J).find? (fun e => decide (V e.1 e.2 % d ≠ 0)) = none := by
    apply List.find?_eq_none.mpr
    intro e _
    simp [hAll e.1 e.2]
  rw [hnone]
  rfl

theorem findCycle_some {I J : Nat} (d : Int) (V : Matrix I J)
    (hrow : ∀ i : Fin I, (axisSum J (fun j => V i j)) % d = 0)
    (hcol : ∀ j : Fin J, (axisSum I (fun i => V i j)) % d = 0)
    (hfrac : ∃ i j, V i j % d ≠ 0) :
    ∃ c : EvenCycle I J, findCycle d V = some c ∧ c.Valid d V := by
  unfold findCycle
  cases hstart : (allCells I J).find? (fun e => decide (V e.1 e.2 % d ≠ 0)) with
  | none =>
    obtain ⟨i, j, hij⟩ := hfrac
    have hnone := (List.find?_eq_none.mp hstart) (i, j) (mem_allCells i j)
    simp [hij] at hnone
  | some start =>
    have hp := List.find?_some hstart
    simp only [decide_eq_true_eq] at hp
    simp only [bind, Option.bind]
    exact walkCycle_some d V hrow hcol I start.1 start.2 [] (by simp) hp trivial
      (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)
      (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩)

/-! ## Boundary properties of extracted even cycles -/

private theorem delta_rowSum {I J : Nat} (a : Fin I) (s : Fin J) (es : List (Edge I J)) (i : Fin I) :
    axisSum J (fun j => delta a s es i j) = 0 := by
  induction es generalizing s with
  | nil => exact axisSum_zero J
  | cons e rest ih =>
    obtain ⟨b, t⟩ := e
    simp only [delta]
    rw [axisSum_add, ih t, axisSum_mul_left, axisSum_sub, axisSum_spike, axisSum_spike]
    omega

private theorem delta_colSum {I J : Nat} (a : Fin I) (s : Fin J) (es : List (Edge I J)) (j : Fin J) :
    axisSum I (fun i => delta a s es i j) = 0 := by
  induction es generalizing s with
  | nil => exact axisSum_zero I
  | cons e rest ih =>
    obtain ⟨b, t⟩ := e
    simp only [delta]
    rw [axisSum_add, ih t, axisSum_mul_right, axisSum_sub, axisSum_spike, axisSum_spike]
    omega

theorem boundary_rowSum {I J : Nat} (a : Fin I) (s : Fin J) (es : List (Edge I J)) (i : Fin I) :
    axisSum J (fun j => boundary a s es i j) = 0 := by
  rw [← delta_boundary]
  exact delta_rowSum a s es i

theorem boundary_colSum {I J : Nat} (a : Fin I) (s : Fin J) (es : List (Edge I J)) (j : Fin J) :
    axisSum I (fun i => boundary a s es i j) = 0 := by
  rw [← delta_boundary]
  exact delta_colSum a s es j

private theorem visited_absent_row {I J : Nat} (i : Fin I) :
    ∀ (s : Fin J) (es : List (Edge I J)), i ∉ es.map Prod.fst → ∀ j : Fin J, visited s es i j = 0
  | _, [], _, _ => rfl
  | s, (b, t) :: rest, hnot, j => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp [visited, spike, hnot.1, visited_absent_row i t rest hnot.2 j]

private theorem visited_entry_spec {I J : Nat} (d : Int) (V : Matrix I J) :
    ∀ (s : Fin J) (es : List (Edge I J)),
      (es.map Prod.fst).Nodup →
      (s :: es.map Prod.snd).Nodup →
      ChainFrac d V s es →
      ∀ (i : Fin I) (j : Fin J),
        (visited s es i j = 1 ∨ visited s es i j = -1 ∨ visited s es i j = 0) ∧
        (visited s es i j ≠ 0 → V i j % d ≠ 0)
  | _, [], _, _, _, _, _ => ⟨Or.inr (Or.inr rfl), fun h => False.elim (h rfl)⟩
  | s, (b, t) :: rest, hr, hc, hch, i, j => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hr hc
    obtain ⟨hvbs, hvbt, hch_rest⟩ := hch
    by_cases hib : i = b
    · subst hib
      have habs : visited t rest i j = 0 := visited_absent_row i t rest hr.1 j
      simp only [visited, habs, Int.add_zero, spike, if_pos rfl, Int.one_mul]
      by_cases hjt : j = t
      · subst hjt
        have hne : j ≠ s := Ne.symm hc.1.1
        simp [hne, hvbt]
      · by_cases hjs : j = s
        · subst hjs
          simp [hjt, hvbs]
        · simp [hjt, hjs]
    · have hspike : spike b i = 0 := by simp [spike, hib]
      simpa [visited, hspike] using
        visited_entry_spec d V t rest hr.2 (List.nodup_cons.mpr hc.2) hch_rest i j

theorem EvenCycle.Valid.delta_spec {I J : Nat} {d : Int} {V : Matrix I J} {c : EvenCycle I J}
    (hv : c.Valid d V) (i : Fin I) (j : Fin J) :
    (c.delta i j = 1 ∨ c.delta i j = -1 ∨ c.delta i j = 0) ∧
    (c.delta i j ≠ 0 → V i j % d ≠ 0) := by
  unfold EvenCycle.delta boundary
  have hr := List.nodup_cons.mp hv.rows_nodup
  have hc := List.nodup_cons.mp hv.cols_nodup
  have hfin_mem : finish c.col c.rest ∈ c.rest.map Prod.snd :=
    finish_mem_snd c.col c.rest hv.nonempty
  have hcol_ne_fin : c.col ≠ finish c.col c.rest := fun heq => hc.1 (heq ▸ hfin_mem)
  by_cases hia : i = c.row
  · subst hia
    have habs : visited c.col c.rest c.row j = 0 := visited_absent_row c.row c.col c.rest hr.1 j
    simp only [habs, Int.add_zero, spike, if_pos rfl, Int.one_mul]
    by_cases hjs : j = c.col
    · subst hjs
      simp [hcol_ne_fin, hv.start_frac]
    · by_cases hjf : j = finish c.col c.rest
      · subst hjf
        have hne : finish c.col c.rest ≠ c.col := Ne.symm hcol_ne_fin
        simp [hne, hv.finish_frac]
      · simp [hjs, hjf]
  · have hspike : spike c.row i = 0 := by simp [spike, hia]
    simpa [hspike] using visited_entry_spec d V c.col c.rest hr.2 hv.cols_nodup hv.chain_frac i j

theorem EvenCycle.Valid.delta_start {I J : Nat} {d : Int} {V : Matrix I J} {c : EvenCycle I J}
    (hv : c.Valid d V) :
    c.delta c.row c.col = 1 := by
  unfold EvenCycle.delta boundary
  have hr := List.nodup_cons.mp hv.rows_nodup
  have hc := List.nodup_cons.mp hv.cols_nodup
  have hfin_mem : finish c.col c.rest ∈ c.rest.map Prod.snd :=
    finish_mem_snd c.col c.rest hv.nonempty
  have hcol_ne_fin : c.col ≠ finish c.col c.rest := fun heq => hc.1 (heq ▸ hfin_mem)
  have habs : visited c.col c.rest c.row c.col = 0 :=
    visited_absent_row c.row c.col c.rest hr.1 c.col
  simp [habs, spike, hcol_ne_fin]

/-! ## Step size, alternating update, box invariant, and strict fractional-edge decrease -/

/-- Distance to the nearest multiple-of-`d` boundary in the direction of `c.delta`. -/
def cellDist {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J) (e : Edge I J) :
    Option Int :=
  let s := c.delta e.1 e.2
  if 0 < s then some (d - (V e.1 e.2 % d))
  else if s < 0 then some (V e.1 e.2 % d)
  else none

def cycleDists {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J) : List Int :=
  (allCells I J).filterMap (cellDist d V c)

private def minList : Int → List Int → Int
  | m, [] => m
  | m, x :: xs => minList (if x < m then x else m) xs

private theorem minList_le_head (m : Int) (xs : List Int) : minList m xs ≤ m := by
  induction xs generalizing m with
  | nil => exact Int.le_refl m
  | cons x xs ih =>
    unfold minList
    by_cases hxm : x < m
    · have h := ih x
      simp [hxm]
      omega
    · have h := ih m
      simp [hxm]
      exact h

private theorem minList_le_of_mem :
    ∀ (m : Int) (xs : List Int) {y : Int}, y ∈ xs → minList m xs ≤ y
  | _, [], _, hy => by cases hy
  | m, x :: xs, y, hy => by
    unfold minList
    cases List.mem_cons.mp hy with
    | inl hyx =>
      subst hyx
      by_cases hym : y < m
      · simpa [hym] using minList_le_head y xs
      · have h := minList_le_head m xs
        simp [hym]
        omega
    | inr hyxs =>
      exact minList_le_of_mem (if x < m then x else m) xs hyxs

private theorem minList_mem :
    ∀ (m : Int) (xs : List Int), minList m xs = m ∨ minList m xs ∈ xs
  | m, [] => Or.inl rfl
  | m, x :: xs => by
    unfold minList
    cases minList_mem (if x < m then x else m) xs with
    | inl heq =>
      rw [heq]
      by_cases hxm : x < m
      · simp [hxm]
      · simp [hxm]
    | inr hmem =>
      exact Or.inr (List.mem_cons_of_mem x hmem)

/-- Minimum positive integer distance to hit a floor/ceiling boundary along `c`. -/
def cycleStep {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J) : Int :=
  match cycleDists d V c with
  | [] => 0
  | x :: xs => minList x xs

/-- Apply one alternating cycle adjustment of width `cycleStep d V c`. -/
def applyCycle {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J) : Matrix I J :=
  let step := cycleStep d V c
  fun i j => V i j + step * c.delta i j

private theorem cycleStep_mem {I J : Nat} {d : Int} {V : Matrix I J} {c : EvenCycle I J}
    (hv : c.Valid d V) :
    cycleStep d V c ∈ cycleDists d V c := by
  have hstart_mem : d - (V c.row c.col % d) ∈ cycleDists d V c := by
    unfold cycleDists
    apply List.mem_filterMap.mpr
    refine ⟨(c.row, c.col), mem_allCells c.row c.col, ?_⟩
    simp [cellDist, hv.delta_start]
  unfold cycleStep
  cases hdists : cycleDists d V c with
  | nil =>
    rw [hdists] at hstart_mem
    cases hstart_mem
  | cons x xs =>
    dsimp only
    cases minList_mem x xs with
    | inl heq => rw [heq]; exact List.mem_cons_self ..
    | inr hmem => exact List.mem_cons_of_mem x hmem

private theorem cycleStep_le_of_mem {I J : Nat} {d : Int} {V : Matrix I J} {c : EvenCycle I J}
    {w : Int} (hw : w ∈ cycleDists d V c) :
    cycleStep d V c ≤ w := by
  unfold cycleStep
  cases hdists : cycleDists d V c with
  | nil =>
    rw [hdists] at hw
    cases hw
  | cons x xs =>
    rw [hdists] at hw
    cases List.mem_cons.mp hw with
    | inl hwx =>
      subst hwx
      exact minList_le_head w xs
    | inr hwxs =>
      exact minList_le_of_mem x xs hwxs

theorem cycleStep_pos {I J : Nat} {d : Int} {V : Matrix I J} {c : EvenCycle I J}
    (hd : 0 < d) (hv : c.Valid d V) :
    0 < cycleStep d V c := by
  have hmem := cycleStep_mem hv
  unfold cycleDists at hmem
  obtain ⟨e, _, hcd⟩ := List.mem_filterMap.mp hmem
  unfold cellDist at hcd
  have hspec := hv.delta_spec e.1 e.2
  have hd_ne : d ≠ 0 := by omega
  by_cases hpos : 0 < c.delta e.1 e.2
  · simp only [hpos, ↓reduceIte, Option.some.injEq] at hcd
    have hfrac : V e.1 e.2 % d ≠ 0 := hspec.2 (by omega)
    have hlt : V e.1 e.2 % d < d := Int.emod_lt_of_pos _ hd
    omega
  · simp only [hpos, ↓reduceIte] at hcd
    by_cases hneg : c.delta e.1 e.2 < 0
    · simp only [hneg, ↓reduceIte, Option.some.injEq] at hcd
      have hfrac : V e.1 e.2 % d ≠ 0 := hspec.2 (by omega)
      have hnn : 0 ≤ V e.1 e.2 % d := Int.emod_nonneg _ hd_ne
      omega
    · simp [hneg] at hcd

/-- Floor multiple of `d` below `v₀` in numerator units. -/
def boxLow (d v₀ : Int) : Int :=
  d * (v₀ / d)

/-- Ceiling multiple of `d` above `v₀` in numerator units. -/
def boxHigh (d v₀ : Int) : Int :=
  if v₀ % d = 0 then d * (v₀ / d) else d * (v₀ / d) + d

/-- Numerator-unit floor/ceiling box invariant relative to initial numerator `v₀`. -/
def InBox (d v₀ v : Int) : Prop :=
  boxLow d v₀ ≤ v ∧ v ≤ boxHigh d v₀

theorem inBox_refl {d : Int} (hd : 0 < d) (v₀ : Int) : InBox d v₀ v₀ := by
  unfold InBox boxLow boxHigh
  have hdiv := Int.ediv_add_emod v₀ d
  have hnn := Int.emod_nonneg v₀ (by omega : d ≠ 0)
  have hlt := Int.emod_lt_of_pos v₀ hd
  by_cases hmod : v₀ % d = 0 <;> simp [hmod] <;> omega

private theorem boxLow_mod (d v₀ : Int) : (boxLow d v₀) % d = 0 := by
  unfold boxLow
  exact Int.mul_emod_right d (v₀ / d)

private theorem boxHigh_mod (d v₀ : Int) : (boxHigh d v₀) % d = 0 := by
  unfold boxHigh
  by_cases h : v₀ % d = 0
  · simp [h, Int.mul_emod_right]
  · simp only [h, ↓reduceIte]
    have heq : d * (v₀ / d) + d = d * (v₀ / d + 1) := by
      rw [Int.mul_add, Int.mul_one]
    rw [heq]
    exact Int.mul_emod_right d (v₀ / d + 1)

private theorem inBox_of_frac {d v₀ v : Int} (hd : 0 < d)
    (hbox : InBox d v₀ v) (hfrac : v % d ≠ 0) :
    v₀ % d ≠ 0 ∧ boxLow d v₀ + v % d = v ∧ 0 < v % d ∧ v % d < d := by
  obtain ⟨hlo, hhi⟩ := hbox
  have hv₀_frac : v₀ % d ≠ 0 := by
    intro h0
    unfold boxLow at hlo
    unfold boxHigh at hhi
    simp only [h0, ↓reduceIte] at hhi
    have hveq : v = d * (v₀ / d) := by omega
    rw [hveq, Int.mul_emod_right] at hfrac
    exact hfrac rfl
  unfold boxLow at hlo
  unfold boxHigh at hhi
  simp only [hv₀_frac, ↓reduceIte] at hhi
  have hv_lt_hi : v ≠ d * (v₀ / d) + d := by
    intro heq
    have hmod0 : (d * (v₀ / d) + d) % d = 0 := by
      have : d * (v₀ / d) + d = d * (v₀ / d + 1) := by rw [Int.mul_add, Int.mul_one]
      rw [this]
      exact Int.mul_emod_right d (v₀ / d + 1)
    exact hfrac (heq ▸ hmod0)
  have hv_gt_lo : v ≠ d * (v₀ / d) := by
    intro heq
    exact hfrac (heq ▸ Int.mul_emod_right d (v₀ / d))
  -- Show v / d = v₀ / d, hence d * (v₀ / d) + v % d = v
  have hdiv_v := Int.ediv_add_emod v d
  have hnn_v := Int.emod_nonneg v (by omega : d ≠ 0)
  have hlt_v := Int.emod_lt_of_pos v hd
  have hq_eq : d * (v / d) = d * (v₀ / d) := by
    have hdiff : -d < d * (v / d - v₀ / d) ∧ d * (v / d - v₀ / d) < d := by
      rw [Int.mul_sub]
      omega
    by_cases hgt : 1 ≤ v / d - v₀ / d
    · have hmul : d * 1 ≤ d * (v / d - v₀ / d) :=
        Int.mul_le_mul_of_nonneg_left hgt (by omega)
      omega
    · by_cases hltq : v / d - v₀ / d ≤ -1
      · have hmul : d * (v / d - v₀ / d) ≤ d * (-1) :=
          Int.mul_le_mul_of_nonneg_left hltq (by omega)
        omega
      · have hzero : v / d = v₀ / d := by omega
        rw [hzero]
  unfold boxLow
  refine ⟨hv₀_frac, ?_, ?_, hlt_v⟩
  · omega
  · omega

theorem applyCycle_rowSum {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J)
    (hrow : RowSumZero V) :
    RowSumZero (applyCycle d V c) := by
  intro i
  unfold applyCycle EvenCycle.delta
  rw [axisSum_add, hrow i, axisSum_mul_left, boundary_rowSum]
  simp

theorem applyCycle_colSum {I J : Nat} (d : Int) (V : Matrix I J) (c : EvenCycle I J)
    (hcol : ColSumZero V) :
    ColSumZero (applyCycle d V c) := by
  intro j
  unfold applyCycle EvenCycle.delta
  rw [axisSum_add, hcol j, axisSum_mul_left, boundary_colSum]
  simp

theorem applyCycle_inBox {I J : Nat} {d : Int} {V₀ V : Matrix I J} {c : EvenCycle I J}
    (hd : 0 < d) (hv : c.Valid d V) (hbox : ∀ i j, InBox d (V₀ i j) (V i j)) :
    ∀ i j, InBox d (V₀ i j) (applyCycle d V c i j) := by
  intro i j
  have hstep_pos : 0 < cycleStep d V c := cycleStep_pos hd hv
  obtain ⟨hcases, hfrac_of_nz⟩ := hv.delta_spec i j
  unfold applyCycle
  rcases hcases with hpos1 | hneg1 | hzero
  · -- c.delta i j = 1
    have hfrac : V i j % d ≠ 0 := hfrac_of_nz (by omega)
    obtain ⟨hv₀_frac, hdecomp, _, _⟩ := inBox_of_frac hd (hbox i j) hfrac
    have hmem : d - (V i j % d) ∈ cycleDists d V c := by
      unfold cycleDists
      apply List.mem_filterMap.mpr
      refine ⟨(i, j), mem_allCells i j, ?_⟩
      simp [cellDist, hpos1]
    have hstep_le : cycleStep d V c ≤ d - (V i j % d) := cycleStep_le_of_mem hmem
    unfold InBox boxHigh
    simp only [hv₀_frac, ↓reduceIte, hpos1, Int.mul_one]
    unfold boxLow at hdecomp ⊢
    omega
  · -- c.delta i j = -1
    have hfrac : V i j % d ≠ 0 := hfrac_of_nz (by omega)
    obtain ⟨hv₀_frac, hdecomp, _, hrem_lt⟩ := inBox_of_frac hd (hbox i j) hfrac
    have hmem : V i j % d ∈ cycleDists d V c := by
      unfold cycleDists
      apply List.mem_filterMap.mpr
      refine ⟨(i, j), mem_allCells i j, ?_⟩
      simp [cellDist, hneg1]
    have hstep_le : cycleStep d V c ≤ V i j % d := cycleStep_le_of_mem hmem
    unfold InBox boxHigh
    simp only [hv₀_frac, ↓reduceIte, hneg1]
    unfold boxLow at hdecomp ⊢
    omega
  · -- c.delta i j = 0
    simpa [hzero] using hbox i j

private theorem filter_length_le {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, q x = true → p x = true) →
      (xs.filter q).length ≤ (xs.filter p).length
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := filter_length_le p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x (List.mem_cons_self ..)
    cases hqx : q x with
    | false =>
      cases hpx : p x <;> simp [List.filter, hqx, hpx] <;> omega
    | true =>
      have hpx : p x = true := hx hqx
      simp [List.filter, hqx, hpx]
      omega

private theorem filter_length_lt {α : Type} (p q : α → Bool) :
    ∀ (xs : List α),
      (∀ x ∈ xs, q x = true → p x = true) →
      (∃ x₀ ∈ xs, p x₀ = true ∧ q x₀ = false) →
      (xs.filter q).length < (xs.filter p).length
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: xs, hsub, ⟨x₀, hx₀_mem, hpx₀, hqx₀⟩ => by
    by_cases hdrop : p x = true ∧ q x = false
    · have hle := filter_length_le p q xs (fun y hy => hsub y (List.mem_cons_of_mem x hy))
      simp [List.filter, hdrop.1, hdrop.2]
      omega
    · have hx₀_xs : x₀ ∈ xs := by
        cases List.mem_cons.mp hx₀_mem with
        | inl heq =>
          subst heq
          exact False.elim (hdrop ⟨hpx₀, hqx₀⟩)
        | inr hmem => exact hmem
      have ih := filter_length_lt p q xs
        (fun y hy => hsub y (List.mem_cons_of_mem x hy))
        ⟨x₀, hx₀_xs, hpx₀, hqx₀⟩
      have hx := hsub x (List.mem_cons_self ..)
      cases hqx : q x with
      | false =>
        cases hpx : p x <;> simp [List.filter, hqx, hpx] <;> omega
      | true =>
        have hpx : p x = true := hx hqx
        simp [List.filter, hqx, hpx]
        omega

/-- Applying one valid even-cycle step strictly decreases the number of non-multiples of `d`. -/
theorem applyCycle_fracCount_lt {I J : Nat} {d : Int} {V : Matrix I J} {c : EvenCycle I J}
    (hv : c.Valid d V) :
    fracCount d (applyCycle d V c) < fracCount d V := by
  unfold fracCount
  apply filter_length_lt
  · -- Any cell still fractional after `applyCycle` was already fractional in `V`
    intro e _ hq
    simp only [decide_eq_true_eq] at hq ⊢
    intro hV0
    have hdelta0 : c.delta e.1 e.2 = 0 :=
      Decidable.byContradiction fun hnz => (hv.delta_spec e.1 e.2).2 hnz hV0
    have heq : applyCycle d V c e.1 e.2 = V e.1 e.2 := by
      simp [applyCycle, hdelta0]
    exact hq (heq ▸ hV0)
  · -- At least one cell on the cycle attains `cycleStep` and becomes a multiple of `d`
    have hmem := cycleStep_mem hv
    unfold cycleDists at hmem
    obtain ⟨e, he_mem, hcd⟩ := List.mem_filterMap.mp hmem
    refine ⟨e, he_mem, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      unfold cellDist at hcd
      by_cases hpos : 0 < c.delta e.1 e.2
      · exact (hv.delta_spec e.1 e.2).2 (by omega)
      · simp only [hpos, ↓reduceIte] at hcd
        by_cases hneg : c.delta e.1 e.2 < 0
        · exact (hv.delta_spec e.1 e.2).2 (by omega)
        · simp [hneg] at hcd
    · simp only [decide_eq_false_iff_not, Decidable.not_not]
      obtain ⟨hcases, _⟩ := hv.delta_spec e.1 e.2
      unfold cellDist at hcd
      have hdiv := Int.ediv_add_emod (V e.1 e.2) d
      rcases hcases with hpos1 | hneg1 | hzero
      · simp only [hpos1, show (0 : Int) < 1 by decide, ↓reduceIte, Option.some.injEq] at hcd
        unfold applyCycle
        rw [hpos1, Int.mul_one, ← hcd]
        have hval : V e.1 e.2 + (d - V e.1 e.2 % d) = d * (V e.1 e.2 / d + 1) := by
          rw [Int.mul_add, Int.mul_one]
          omega
        rw [hval]
        exact Int.mul_emod_right d _
      · simp only [hneg1, show ¬((0 : Int) < -1) by decide, ↓reduceIte,
                   show (-1 : Int) < 0 by decide, Option.some.injEq] at hcd
        unfold applyCycle
        rw [hneg1, ← hcd]
        have hval : V e.1 e.2 + V e.1 e.2 % d * (-1) = d * (V e.1 e.2 / d) := by omega
        rw [hval]
        exact Int.mul_emod_right d _
      · simp [hzero] at hcd

/-! ## Iterative rounding loop and final matrix rounding -/

/-- Repeatedly eliminate even cycles of non-integer edges until all entries are multiples of `d`. -/
def roundLoop {I J : Nat} (d : Int) : Nat → Matrix I J → Matrix I J
  | 0, V => V
  | fuel + 1, V =>
    match findCycle d V with
    | none => V
    | some c => roundLoop d fuel (applyCycle d V c)

/-- Computable matrix rounding of `(n / d) * P` preserving zero row and column sums. -/
def roundMatrix {I J : Nat} (n d : Int) (P : Matrix I J) : Matrix I J :=
  let V := roundLoop d (I * J) (fun i j => n * P i j)
  fun i j => V i j / d

private theorem roundLoop_invariant {I J : Nat} (d : Int) (V₀ : Matrix I J) (hd : 0 < d) :
    ∀ (fuel : Nat) (V : Matrix I J),
      RowSumZero V →
      ColSumZero V →
      (∀ i j, InBox d (V₀ i j) (V i j)) →
      fracCount d V ≤ fuel →
      RowSumZero (roundLoop d fuel V) ∧
      ColSumZero (roundLoop d fuel V) ∧
      (∀ i j, InBox d (V₀ i j) (roundLoop d fuel V i j)) ∧
      (∀ i j, roundLoop d fuel V i j % d = 0)
  | 0, V, hrow, hcol, hbox, hfuel => by
    have hall : ∀ i j, V i j % d = 0 := by
      intro i j
      refine Decidable.byContradiction fun hne => ?_
      have hmem : (i, j) ∈ (allCells I J).filter (fun e => decide (V e.1 e.2 % d ≠ 0)) :=
        List.mem_filter.mpr ⟨mem_allCells i j, decide_eq_true hne⟩
      have hpos : 0 < fracCount d V := List.length_pos_of_mem hmem
      omega
    exact ⟨hrow, hcol, hbox, hall⟩
  | fuel + 1, V, hrow, hcol, hbox, hfuel => by
    cases hstart : (allCells I J).find? (fun e => decide (V e.1 e.2 % d ≠ 0)) with
    | none =>
      have hall : ∀ i j, V i j % d = 0 := by
        intro i j
        refine Decidable.byContradiction fun hne => ?_
        have hnone := (List.find?_eq_none.mp hstart) (i, j) (mem_allCells i j)
        simp [hne] at hnone
      have hnone : findCycle d V = none := findCycle_none_iff d V hall
      unfold roundLoop
      rw [hnone]
      exact ⟨hrow, hcol, hbox, hall⟩
    | some start =>
      have hp := List.find?_some hstart
      simp only [decide_eq_true_eq] at hp
      have hex : ∃ i j, V i j % d ≠ 0 := ⟨start.1, start.2, hp⟩
      have hrow_mod : ∀ i : Fin I, (axisSum J (fun j => V i j)) % d = 0 := by
        intro i; rw [hrow i]; simp
      have hcol_mod : ∀ j : Fin J, (axisSum I (fun i => V i j)) % d = 0 := by
        intro j; rw [hcol j]; simp
      obtain ⟨c, hfind, hvalid⟩ := findCycle_some d V hrow_mod hcol_mod hex
      unfold roundLoop
      rw [hfind]
      have hrow' := applyCycle_rowSum d V c hrow
      have hcol' := applyCycle_colSum d V c hcol
      have hbox' := applyCycle_inBox hd hvalid hbox
      have hlt := applyCycle_fracCount_lt hvalid
      exact roundLoop_invariant d V₀ hd fuel (applyCycle d V c) hrow' hcol' hbox' (by omega)

private theorem inBox_div_spec {d v₀ v : Int} (hd : 0 < d)
    (hbox : InBox d v₀ v) (hmod : v % d = 0) :
    (-d < d * (v / d) - v₀ ∧ d * (v / d) - v₀ < d) ∧
    (v₀ / d ≤ v / d ∧ v / d ≤ (if v₀ % d = 0 then v₀ / d else v₀ / d + 1)) := by
  have hv_eq : d * (v / d) = v := by
    have h := Int.ediv_add_emod v d
    omega
  have hv₀_div := Int.ediv_add_emod v₀ d
  have hv₀_nn := Int.emod_nonneg v₀ (by omega : d ≠ 0)
  have hv₀_lt := Int.emod_lt_of_pos v₀ hd
  obtain ⟨hlo, hhi⟩ := hbox
  unfold boxLow at hlo
  unfold boxHigh at hhi
  constructor
  · by_cases hm : v₀ % d = 0 <;> simp only [hm, ↓reduceIte] at hhi <;> omega
  · by_cases hm : v₀ % d = 0
    · simp only [hm, ↓reduceIte] at hhi ⊢
      have heq : d * (v / d - v₀ / d) = 0 := by
        rw [Int.mul_sub]
        omega
      rcases Int.mul_eq_zero.mp heq with hd0 | hq0
      · omega
      · omega
    · simp only [hm, ↓reduceIte] at hhi ⊢
      have hge : v₀ / d ≤ v / d := by
        refine Decidable.byContradiction fun hlt => ?_
        have hle1 : v / d - v₀ / d ≤ -1 := by omega
        have hmul : d * (v / d - v₀ / d) ≤ d * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle1 (by omega)
        rw [Int.mul_sub] at hmul
        omega
      have hle : v / d ≤ v₀ / d + 1 := by
        refine Decidable.byContradiction fun hgt => ?_
        have hge2 : 2 ≤ v / d - v₀ / d := by omega
        have hmul : d * 2 ≤ d * (v / d - v₀ / d) :=
          Int.mul_le_mul_of_nonneg_left hge2 (by omega)
        rw [Int.mul_sub] at hmul
        omega
      exact ⟨hge, hle⟩

/-- Main specification of `roundMatrix`:
    given a balanced integer matrix `P` and rational time `n / d` (`0 < d`),
    `Q = roundMatrix n d P` has zero row sums, zero column sums, satisfies the common
    rounding predicate `-d < d * Q i j - n * P i j < d`, and stays in the floor/ceiling box. -/
theorem roundMatrix_spec {I J : Nat} (n d : Int) (P : Matrix I J)
    (hd : 0 < d) (hrow : RowSumZero P) (hcol : ColSumZero P) :
    RowSumZero (roundMatrix n d P) ∧
    ColSumZero (roundMatrix n d P) ∧
    MatrixRounded n d P (roundMatrix n d P) ∧
    (∀ i j, (n * P i j) / d ≤ roundMatrix n d P i j ∧
      roundMatrix n d P i j ≤
        (if (n * P i j) % d = 0 then (n * P i j) / d else (n * P i j) / d + 1)) := by
  let V₀ : Matrix I J := fun i j => n * P i j
  have hrow0 : RowSumZero V₀ := by
    intro i
    dsimp [V₀]
    rw [axisSum_mul_left, hrow i, Int.mul_zero]
  have hcol0 : ColSumZero V₀ := by
    intro j
    dsimp [V₀]
    rw [axisSum_mul_left, hcol j, Int.mul_zero]
  have hbox0 : ∀ i j, InBox d (V₀ i j) (V₀ i j) := fun i j => inBox_refl hd (V₀ i j)
  have hfuel0 : fracCount d V₀ ≤ I * J := fracCount_le d V₀
  obtain ⟨hrowV, hcolV, hboxV, hmodV⟩ :=
    roundLoop_invariant d V₀ hd (I * J) V₀ hrow0 hcol0 hbox0 hfuel0
  let V := roundLoop d (I * J) V₀
  have hd_mul_Q : ∀ i j, d * (roundMatrix n d P i j) = V i j := by
    intro i j
    unfold roundMatrix
    have hdiv := Int.ediv_add_emod (V i j) d
    have hm : V i j % d = 0 := hmodV i j
    change d * (V i j / d) = V i j
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hmul : d * axisSum J (fun j => roundMatrix n d P i j) = 0 := by
      rw [← axisSum_mul_left]
      have hcongr : (fun j => d * roundMatrix n d P i j) = (fun j => V i j) := by
        funext j; exact hd_mul_Q i j
      rw [hcongr]
      exact hrowV i
    rcases Int.mul_eq_zero.mp hmul with hd0 | hsum0
    · omega
    · exact hsum0
  · intro j
    have hmul : d * axisSum I (fun i => roundMatrix n d P i j) = 0 := by
      rw [← axisSum_mul_left]
      have hcongr : (fun i => d * roundMatrix n d P i j) = (fun i => V i j) := by
        funext i; exact hd_mul_Q i j
      rw [hcongr]
      exact hcolV j
    rcases Int.mul_eq_zero.mp hmul with hd0 | hsum0
    · omega
    · exact hsum0
  · intro i j
    exact (inBox_div_spec hd (hboxV i j) (hmodV i j)).1
  · intro i j
    exact (inBox_div_spec hd (hboxV i j) (hmodV i j)).2

theorem roundMatrix_rowSum {I J : Nat} (n d : Int) (P : Matrix I J)
    (hd : 0 < d) (hrow : RowSumZero P) (hcol : ColSumZero P) :
    RowSumZero (roundMatrix n d P) :=
  (roundMatrix_spec n d P hd hrow hcol).1

theorem roundMatrix_colSum {I J : Nat} (n d : Int) (P : Matrix I J)
    (hd : 0 < d) (hrow : RowSumZero P) (hcol : ColSumZero P) :
    ColSumZero (roundMatrix n d P) :=
  (roundMatrix_spec n d P hd hrow hcol).2.1

theorem roundMatrix_balanced {I J : Nat} (n d : Int) (P : Matrix I J)
    (hd : 0 < d) (hbal : Balanced P) :
    Balanced (roundMatrix n d P) :=
  ⟨roundMatrix_rowSum n d P hd hbal.1 hbal.2,
   roundMatrix_colSum n d P hd hbal.1 hbal.2⟩

theorem roundMatrix_rounded {I J : Nat} (n d : Int) (P : Matrix I J)
    (hd : 0 < d) (hrow : RowSumZero P) (hcol : ColSumZero P) :
    ∀ i j, -d < d * roundMatrix n d P i j - n * P i j ∧
           d * roundMatrix n d P i j - n * P i j < d :=
  (roundMatrix_spec n d P hd hrow hcol).2.2.1

/-- Bundled certificate packaging `roundMatrix n d P` with its zero-margin and rounding proofs. -/
structure RoundedMatrix {I J : Nat} (n d : Int) (P : Matrix I J) where
  matrix : Matrix I J
  rows : ∀ i : Fin I, axisSum J (matrix i) = 0
  cols : ∀ j : Fin J, axisSum I (fun i => matrix i j) = 0
  rounded : ∀ i j, Rounded n d (P i j) (matrix i j)

/-- Computable certified rounding entry point matching `SignedCycles` and `TimeGrid` interfaces. -/
def certifiedRound {I J : Nat} (n d : Int) (P : Matrix I J)
    (hd : 0 < d)
    (rows : ∀ i : Fin I, axisSum J (P i) = 0)
    (cols : ∀ j : Fin J, axisSum I (fun i => P i j) = 0) :
    RoundedMatrix n d P :=
  ⟨roundMatrix n d P,
   roundMatrix_rowSum n d P hd rows cols,
   roundMatrix_colSum n d P hd rows cols,
   roundMatrix_rounded n d P hd rows cols⟩

theorem sub_rowSum {I J : Nat} {A B : Matrix I J}
    (ha : RowSumZero A) (hb : RowSumZero B) :
    RowSumZero (fun i j => A i j - B i j) := by
  intro i
  rw [axisSum_sub, ha i, hb i]
  rfl

theorem sub_colSum {I J : Nat} {A B : Matrix I J}
    (ha : ColSumZero A) (hb : ColSumZero B) :
    ColSumZero (fun i j => A i j - B i j) := by
  intro j
  rw [axisSum_sub, ha j, hb j]
  rfl

/-! ## Exact-integer uniqueness and special cases (`n = 0`, `n = d`, `d = 1`, `P = 0`) -/

/-- When `n * p = d * m` is already an integer multiple of `d`, `q = m` is the unique value
    satisfying the rounding predicate `-d < d * q - n * p < d`. -/
theorem rounded_unique_int {n d p q m : Int} (hd : 0 < d)
    (hexact : n * p = d * m) (hr : Rounded n d p q) :
    q = m := by
  unfold Rounded at hr
  rw [hexact, ← Int.mul_sub] at hr
  by_cases hgt : 1 ≤ q - m
  · have hmul : d * 1 ≤ d * (q - m) := Int.mul_le_mul_of_nonneg_left hgt (by omega)
    omega
  · by_cases hlt : q - m ≤ -1
    · have hmul : d * (q - m) ≤ d * (-1) := Int.mul_le_mul_of_nonneg_left hlt (by omega)
      omega
    · omega

private theorem roundLoop_of_all_mod_zero {I J : Nat} (d : Int) (fuel : Nat) (V : Matrix I J)
    (hall : ∀ i j, V i j % d = 0) :
    roundLoop d fuel V = V := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    unfold roundLoop
    rw [findCycle_none_iff d V hall]

/-- At time `0 / d`, `roundMatrix` returns the zero matrix. -/
theorem roundMatrix_zero_num {I J : Nat} (d : Int) (P : Matrix I J) :
    roundMatrix 0 d P = (fun _ _ => 0) := by
  unfold roundMatrix
  have hloop : roundLoop d (I * J) (fun i j => (0 : Int) * P i j) = (fun _ _ => 0) := by
    have hfun : (fun i j => (0 : Int) * P i j) = (fun _ _ => (0 : Int)) := by
      funext i j; simp
    rw [hfun]
    exact roundLoop_of_all_mod_zero d (I * J) (fun _ _ => 0) (fun _ _ => Int.zero_emod d)
  rw [hloop]
  funext i j
  exact Int.zero_ediv d

/-- At time `d / d = 1` (`0 < d`), `roundMatrix` recovers `P` identically. -/
theorem roundMatrix_self_den {I J : Nat} (d : Int) (P : Matrix I J) (hd : 0 < d) :
    roundMatrix d d P = P := by
  unfold roundMatrix
  have hloop : roundLoop d (I * J) (fun i j => d * P i j) = (fun i j => d * P i j) :=
    roundLoop_of_all_mod_zero d (I * J) (fun i j => d * P i j)
      (fun i j => Int.mul_emod_right d (P i j))
  rw [hloop]
  funext i j
  exact Int.mul_ediv_cancel_left (P i j) (by omega)

/-- When `d = 1`, `roundMatrix n 1 P` evaluates directly to `n • P` with zero cycle steps. -/
theorem roundMatrix_den_one {I J : Nat} (n : Int) (P : Matrix I J) :
    roundMatrix n 1 P = (fun i j => n * P i j) := by
  unfold roundMatrix
  have hloop : roundLoop 1 (I * J) (fun i j => n * P i j) = (fun i j => n * P i j) :=
    roundLoop_of_all_mod_zero 1 (I * J) (fun i j => n * P i j)
      (fun i j => Int.emod_one (n * P i j))
  rw [hloop]
  funext i j
  exact Int.ediv_one (n * P i j)

/-- For the zero matrix, `roundMatrix` returns the zero matrix for any `n, d`. -/
theorem roundMatrix_zero_matrix {I J : Nat} (n d : Int) :
    roundMatrix n d (fun (_ : Fin I) (_ : Fin J) => 0) = (fun _ _ => 0) := by
  unfold roundMatrix
  have hfun : (fun (_ : Fin I) (_ : Fin J) => n * (0 : Int)) = (fun _ _ => (0 : Int)) := by
    funext i j; simp
  rw [hfun, roundLoop_of_all_mod_zero d (I * J) (fun _ _ => 0) (fun _ _ => Int.zero_emod d)]
  funext i j
  exact Int.zero_ediv d

end MinusOne.MatrixRounding
