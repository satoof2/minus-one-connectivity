import Cycle

namespace MinusOne.SignedCycles
open Cycle

/-- Data accepted directly by Cycle.generate_replay. -/
structure Circuit (I J : Nat) where
  row : Fin I
  col : Fin J
  rest : List (Edge I J)
  rows : (row :: rest.map Prod.fst).Nodup
  cols : (col :: rest.map Prod.snd).Nodup

def Circuit.value (c : Circuit I J) := boundary c.row c.col c.rest

private def pack (a : Fin I) (s : Fin J) (es : List (Edge I J)) : Option (Circuit I J) :=
  if hr : (a :: es.map Prod.fst).Nodup then
    if hc : (s :: es.map Prod.snd).Nodup then some ⟨a,s,es,hr,hc⟩ else none
  else none

-- Walk backwards. The path starts with a positive edge (a,s).
-- On a repeated column, close at the negative edge (a,t). On a
-- repeated row, the new positive edge (b,t) becomes the anchor.
private def walk (H : Matrix I J) : Nat → Fin I → Fin J → List (Edge I J) → Option (Circuit I J)
  | 0, _, _, _ => none
  | fuel+1, a, s, es => do
    let t ← (List.finRange J).find? (fun j => H a j < 0)
    if t = s then none
    else if t ∈ es.map Prod.snd then
      let before := es.takeWhile (fun e => e.2 != t)
      let last ← es.find? (fun e => e.2 == t)
      pack a s (before ++ [last])
    else
      let b ← (List.finRange I).find? (fun i => 0 < H i t)
      let path := (a,s) :: es
      if b ∈ path.map Prod.fst then
        pack b t (path.takeWhile (fun e => e.1 != b))
      else walk H fuel b t path

def extract (H : Matrix I J) : Option (Circuit I J) := do
  let a ← (List.finRange I).find? (fun i => (List.finRange J).any (fun j => 0 < H i j))
  let s ← (List.finRange J).find? (fun j => 0 < H a j)
  walk H (I+1) a s []

def between (x y z : Int) : Prop := min x z ≤ y ∧ y ≤ max x z

instance (x y z : Int) : Decidable (between x y z) := by unfold between; infer_instance

def mass (H : Matrix I J) : Nat :=
  ((List.finRange I).map fun i => ((List.finRange J).map fun j => (H i j).natAbs).sum).sum

def total : List (Circuit I J) → Matrix I J
  | [], _, _ => 0
  | c :: cs, i, j => c.value i j + total cs i j

/-- Every split of the output gives a partial sum in the endpoint box. -/
structure Certificate (H : Matrix I J) where
  cycles : List (Circuit I J)
  exactSum : total cycles = H
  prefixes : ∀ pre post, cycles = pre ++ post → ∀ i j, between 0 (total pre i j) (H i j)

  steps : ∀ pre c post, cycles = pre ++ c :: post → ∀ i j,
    between 0 (c.value i j) (H i j - total pre i j)

def decompose (H : Matrix I J) : Option (Certificate H) :=
  if hz : ∀ i j, H i j = 0 then
    some ⟨[], funext fun i => funext fun j => (hz i j).symm, by
      intro pre post h i j
      have he := (List.append_eq_nil_iff.mp h.symm).1
      simp [he,total,between,hz], by simp⟩
  else do
    let c ← extract H
    let R : Matrix I J := fun i j => H i j - c.value i j
    if h : (∀ i j, between 0 (c.value i j) (H i j)) ∧ mass R < mass H then
      let tail ← decompose R
      return ⟨c :: tail.cycles, by
        funext i j
        simp only [total,tail.exactSum,R]; omega, by
        intro pre post he i j
        cases pre with
        | nil => simp only [total,between]; omega
        | cons b bs =>
          obtain ⟨rfl, ht⟩ := List.cons.inj he
          have ht' := tail.prefixes bs post ht i j
          have hc := h.1 i j
          simp only [between,R,total] at *
          omega, by
        intro pre b post he i j
        cases pre with
        | nil =>
          obtain ⟨rfl, _⟩ := List.cons.inj he
          simpa [total] using h.1 i j
        | cons a bs =>
          obtain ⟨rfl, ht⟩ := List.cons.inj he
          have hs := tail.steps bs b post ht i j
          have eq : H i j - total (c :: bs) i j = R i j - total bs i j := by
            simp only [total,R]; omega
          rwa [eq]⟩
    else none
termination_by mass H
decreasing_by exact h.2

private theorem sumSpikeDiff (a b : Fin n) (f : Fin n → Int) (w : Int) :
    axisSum n (fun i => f i + (spike a i - spike b i) * w) = axisSum n f := by
  by_cases h : a = b
  · subst b; simp
  · simpa [pulse, spike, Fin.ext_iff] using sumPulse (⟨a,b,h⟩ : Pair n) f w

private theorem rowResidual (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (i : Fin I) (f : Fin J → Int) :
    axisSum J (fun j => f j - delta a s es i j) = axisSum J f := by
  induction es generalizing s f with
  | nil => simp [delta]
  | cons e es ih =>
    obtain ⟨b,t⟩ := e
    let g := fun j => f j + (spike s j - spike t j) * (-(spike a i - spike b i))
    calc
      _ = axisSum J (fun j => g j - delta a t es i j) := by
        congr 1; funext j
        simp [delta,g,Int.mul_neg, Int.neg_mul, Int.mul_comm]; omega
      _ = axisSum J g := ih t g
      _ = _ := sumSpikeDiff s t f _

private theorem colResidual (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (j : Fin J) (f : Fin I → Int) :
    axisSum I (fun i => f i - delta a s es i j) = axisSum I f := by
  induction es generalizing s f with
  | nil => simp [delta]
  | cons e es ih =>
    obtain ⟨b,t⟩ := e
    let g := fun i => f i + (spike a i - spike b i) * (-(spike s j - spike t j))
    calc
      _ = axisSum I (fun i => g i - delta a t es i j) := by
        congr 1; funext i
        simp [delta,g,Int.mul_neg]; omega
      _ = axisSum I g := ih t g
      _ = _ := sumSpikeDiff a b f _

theorem residualMargins (H : Matrix I J) (c : Circuit I J) :
    (∀ i, axisSum J (fun j => H i j - c.value i j) = axisSum J (H i)) ∧
    (∀ j, axisSum I (fun i => H i j - c.value i j) = axisSum I (fun i => H i j)) := by
  simp only [Circuit.value, ← delta_boundary]
  exact ⟨fun i => rowResidual _ _ _ i _, fun j => colResidual _ _ _ j _⟩

private theorem sumNonneg (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ axisSum n f := by
  induction n with
  | zero => simp [axisSum]
  | succ n ih =>
    unfold axisSum
    have := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have := h (Fin.last n)
    omega

private theorem zeroOfNonneg (f : Fin n → Int) (h : ∀ i, 0 ≤ f i)
    (hs : axisSum n f = 0) (i : Fin n) : f i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold axisSum at hs
    have := sumNonneg (fun i : Fin n => f i.castSucc) (fun i => h i.castSucc)
    have := h (Fin.last n)
    exact Fin.lastCases (by omega) (fun j => ih _ (fun k => h k.castSucc) (by omega) j) i

private theorem sumNeg (f : Fin n → Int) :
    axisSum n (fun i => -f i) = -axisSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [axisSum, ih]; omega

theorem negativeInRow (H : Matrix I J) (i : Fin I) (j : Fin J)
    (hs : axisSum J (H i) = 0) (hp : 0 < H i j) : ∃ t, H i t < 0 := by
  apply Classical.byContradiction
  intro hn
  have h := zeroOfNonneg (H i) (fun t => by
    have : ¬ H i t < 0 := fun h => hn ⟨t,h⟩
    omega) hs j
  omega

theorem positiveInCol (H : Matrix I J) (i : Fin I) (t : Fin J)
    (hs : axisSum I (fun b => H b t) = 0) (hn : H i t < 0) : ∃ b, 0 < H b t := by
  apply Classical.byContradiction
  intro hp
  have h := zeroOfNonneg (fun b => -H b t) (fun b => by
    have : ¬ 0 < H b t := fun h => hp ⟨b,h⟩
    change 0 ≤ -H b t
    omega) (by rw [sumNeg,hs]; decide) i
  omega

-- Sign conditions on a traversal, before the closing edge is attached.
private def Links (H : Matrix I J) (s : Fin J) : List (Edge I J) → Prop
  | [] => True
  | (b,t)::es => H b s < 0 ∧ 0 < H b t ∧ Links H t es

private theorem absentVisited (s : Fin J) (es : List (Edge I J)) (i : Fin I)
    (ha : i ∉ es.map Prod.fst) (j : Fin J) : visited s es i j = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨b,t⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at ha
    simp [visited,spike,ha.1,ih t ha.2]

private theorem signedRow (f : Fin J → Int) (s t j : Fin J)
    (hp : 0 < f t) (hn : f s < 0) : between 0 (spike t j - spike s j) (f j) := by
  unfold spike between
  split <;> split <;> subst_vars <;> omega

private theorem signedVisited (H : Matrix I J) (s : Fin J) (es : List (Edge I J))
    (hn : (es.map Prod.fst).Nodup) (hl : Links H s es) (i j) :
    between 0 (visited s es i j) (H i j) := by
  induction es generalizing s with
  | nil => simp only [visited,between]; omega
  | cons e es ih =>
    obtain ⟨b,t⟩ := e
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hn
    obtain ⟨hm,hp,ht⟩ := hl
    by_cases he : i = b
    · subst i
      simpa [visited,spike,absentVisited t es b ha] using signedRow (H b) s t j hp hm
    · simpa [visited,spike,he] using ih t hd ht

private def Signed (H : Matrix I J) (c : Circuit I J) :=
  0 < H c.row c.col ∧ Links H c.col c.rest ∧ H c.row (finish c.col c.rest) < 0

private theorem signedValues (H : Matrix I J) (c : Circuit I J) (hs : Signed H c) :
    (∀ i j, between 0 (c.value i j) (H i j)) ∧ c.value c.row c.col = 1 := by
  obtain ⟨hp,hl,hm⟩ := hs
  obtain ⟨ha,hd⟩ := List.nodup_cons.mp c.rows
  have ne : c.col ≠ finish c.col c.rest := by intro he; rw [← he] at hm; omega
  constructor
  · intro i j
    by_cases he : i = c.row
    · subst i
      simpa [Circuit.value,boundary,spike,absentVisited _ _ _ ha] using
        signedRow (H c.row) (finish c.col c.rest) c.col j hp hm
    · simpa [Circuit.value,boundary,spike,he] using signedVisited H _ _ hd hl i j
  · simp [Circuit.value,boundary,spike,ne,absentVisited _ _ _ ha]

private theorem sumMapLe (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := ih (fun x hx => h x (by simp [hx]))
    have := h a (by simp)
    simp only [List.map_cons,List.sum_cons]; omega

private theorem sumMapLt (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x)
    (hs : ∃ x ∈ xs, f x < g x) : (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => simp at hs
  | cons a xs ih =>
    obtain ⟨x,hx,lt⟩ := hs
    have ht := fun x (hx : x ∈ xs) => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (by simp)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sumMapLe xs f g ht; omega
    · have := ih ht ⟨x,hx,lt⟩; omega

private theorem signedDecrease (H : Matrix I J) (c : Circuit I J) (hs : Signed H c) :
    mass (fun i j => H i j - c.value i j) < mass H := by
  obtain ⟨hb,one⟩ := signedValues H c hs
  have le (i j) : (H i j - c.value i j).natAbs ≤ (H i j).natAbs := by
    have := hb i j
    unfold between at this
    omega
  have lt : (H c.row c.col - c.value c.row c.col).natAbs < (H c.row c.col).natAbs := by
    have := hs.1
    rw [one]; omega
  unfold mass
  apply sumMapLt
  · intro i _; apply sumMapLe; exact fun j _ => le i j
  · refine ⟨c.row, ?_, sumMapLt _ _ _ (fun j _ => le _ j) ⟨c.col, ?_, lt⟩⟩ <;> simp [List.finRange,List.mem_ofFn]

private theorem findHit (xs : List α) (p : α → Bool) (h : ∃ x ∈ xs, p x) :
    ∃ x, xs.find? p = some x ∧ p x := by
  have hh := List.find?_isSome.mpr h
  cases he : xs.find? p with
  | none => simp [he] at hh
  | some x => exact ⟨x,rfl,List.find?_some he⟩

private theorem cutAt [DecidableEq β] (key : α → β) (xs : List α) (v : β)
    (h : v ∈ xs.map key) :
    ∃ pre e post, xs = pre ++ e :: post ∧ key e = v ∧
      xs.find? (fun x => key x == v) = some e ∧
      xs.takeWhile (fun x => key x != v) = pre ∧ v ∉ pre.map key := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp h
  obtain ⟨e,hf,_⟩ := findHit xs (fun x => key x == v) ⟨x,hx,by simp [he]⟩
  obtain ⟨hv,pre,post,eq,hn⟩ := List.find?_eq_some_iff_append.mp hf
  have hv' : key e = v := by simpa using hv
  refine ⟨pre,e,post,eq,hv',hf,?_,?_⟩
  · rw [eq,List.takeWhile_append_of_pos (p := fun x => key x != v) (by simpa using hn)]; simp [List.takeWhile,hv']
  · intro h
    obtain ⟨z,hz,eqz⟩ := List.mem_map.mp h
    simpa [eqz] using hn z hz

private theorem linksCut (H : Matrix I J) (s : Fin J) (pre : List (Edge I J))
    (e : Edge I J) (post : List (Edge I J)) (h : Links H s (pre ++ e :: post)) :
    Links H s pre ∧ H e.1 (finish s pre) < 0 ∧ Links H s (pre ++ [e]) ∧
    finish s (pre ++ [e]) = e.2 := by
  induction pre generalizing s with
  | nil => exact ⟨trivial,h.1,⟨h.1,h.2.1,trivial⟩,rfl⟩
  | cons d pre ih =>
    obtain ⟨hl,hm,hs,hf⟩ := ih d.2 h.2.2
    exact ⟨⟨h.1,h.2.1,hl⟩,hm,⟨h.1,h.2.1,hs⟩,hf⟩

private theorem prefixNodup (key : α → β) (pre post : List α)
    (h : ((pre ++ post).map key).Nodup) : (pre.map key).Nodup := by
  rw [List.map_append] at h
  exact List.pairwise_append.mp h |>.1

private theorem cardBound [DecidableEq α] (xs ys : List α) (hd : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    have hm := hs a (by simp)
    have le := ih (ys.erase a) ht (fun x hx =>
      (List.mem_erase_of_ne (by intro he; exact ha (he ▸ hx))).mpr
        (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem hm] at le
    have := List.length_pos_of_mem hm
    simp only [List.length_cons]; omega

private theorem inRange (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]

private theorem packSigned (H : Matrix I J) (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (hr : (a :: es.map Prod.fst).Nodup) (hc : (s :: es.map Prod.snd).Nodup)
    (hp : 0 < H a s) (hl : Links H s es) (hn : H a (finish s es) < 0) :
    ∃ c, pack a s es = some c ∧ Signed H c := by
  exact ⟨⟨a,s,es,hr,hc⟩,by simp [pack,hr,hc],hp,hl,hn⟩

private theorem walkSigned (H : Matrix I J)
    (rows : ∀ i, axisSum J (H i) = 0) (cols : ∀ j, axisSum I (fun i => H i j) = 0)
    (fuel : Nat) (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (bound : I < fuel + es.length + 1)
    (hr : (a :: es.map Prod.fst).Nodup) (hc : (s :: es.map Prod.snd).Nodup)
    (hp : 0 < H a s) (hl : Links H s es) :
    ∃ c, walk H fuel a s es = some c ∧ Signed H c := by
  induction fuel generalizing a s es with
  | zero =>
    have le := cardBound _ (List.finRange I) hr (fun x _ => inRange x)
    simp at le
    omega
  | succ fuel ih =>
    obtain ⟨t₀,ht₀⟩ := negativeInRow H a s (rows a) hp
    obtain ⟨t,ht,hneg⟩ := findHit _ (fun j => decide (H a j < 0))
      ⟨t₀,inRange t₀,by simpa using ht₀⟩
    have hn : H a t < 0 := by simpa using hneg
    have hts : t ≠ s := by intro he; subst t; omega
    simp only [walk,ht,bind,Option.bind,hts,if_false]
    by_cases repeatCol : t ∈ es.map Prod.snd
    · obtain ⟨pre,e,post,eq,he,hf,hpre,_⟩ := cutAt Prod.snd es t repeatCol
      obtain ⟨_,_,hlinks,hfinish⟩ := linksCut H s pre e post (eq ▸ hl)
      simp only [repeatCol,if_true,hpre,hf,bind,Option.bind]
      apply packSigned
      · apply prefixNodup Prod.fst ((a,s)::(pre ++ [e])) post
        simpa [eq,List.append_assoc] using hr
      · apply prefixNodup Prod.snd ((a,s)::(pre ++ [e])) post
        simpa [eq,List.append_assoc] using hc
      · exact hp
      · exact hlinks
      · rwa [hfinish,he]
    · obtain ⟨b₀,hb₀⟩ := positiveInCol H a t (cols t) hn
      obtain ⟨b,hb,hpos⟩ := findHit _ (fun i => decide (0 < H i t))
        ⟨b₀,inRange b₀,by simpa using hb₀⟩
      have hbp : 0 < H b t := by simpa using hpos
      let path := (a,s)::es
      have hlinks : Links H t path := ⟨hn,hp,hl⟩
      have htpath : t ∉ path.map Prod.snd := by
        simp only [path,List.map_cons,List.mem_cons,not_or]; exact ⟨hts,repeatCol⟩
      simp only [repeatCol,if_false,hb,bind,Option.bind]
      by_cases repeatRow : b ∈ path.map Prod.fst
      · obtain ⟨pre,e,post,eq,he,_,hpre,habs⟩ := cutAt Prod.fst path b repeatRow
        obtain ⟨hl',hm,_,_⟩ := linksCut H t pre e post (eq ▸ hlinks)
        change ∃ c, (if b ∈ path.map Prod.fst then pack b t
          (path.takeWhile (fun e => e.1 != b)) else _) = some c ∧ Signed H c
        rw [if_pos repeatRow,hpre]
        apply packSigned
        · apply List.nodup_cons.mpr
          exact ⟨habs,prefixNodup _ pre (e::post) (eq ▸ (show (path.map Prod.fst).Nodup from hr))⟩
        · apply List.nodup_cons.mpr
          constructor
          · rw [eq,List.map_append,List.mem_append] at htpath
            exact fun h => htpath (.inl h)
          · exact prefixNodup _ pre (e::post) (eq ▸ (show (path.map Prod.snd).Nodup from hc))
        · exact hbp
        · exact hl'
        · rwa [← he]
      · change ∃ c, (if b ∈ path.map Prod.fst then _ else walk H fuel b t path) = some c ∧ Signed H c
        rw [if_neg repeatRow]
        exact ih b t path (by simp [path]; omega) (List.nodup_cons.mpr ⟨repeatRow,hr⟩)
          (List.nodup_cons.mpr ⟨htpath,hc⟩) hbp hlinks

private theorem extractSigned (H : Matrix I J)
    (rows : ∀ i, axisSum J (H i) = 0) (cols : ∀ j, axisSum I (fun i => H i j) = 0)
    (hn : ¬∀ i j, H i j = 0) : ∃ c, extract H = some c ∧ Signed H c := by
  have hex : ∃ i j, 0 < H i j := by
    apply Classical.byContradiction
    intro nh
    apply hn
    intro i j
    have nonpos (b : Fin I) : H b j ≤ 0 := by
      have : ¬ 0 < H b j := fun hp => nh ⟨b,j,hp⟩
      omega
    have h := zeroOfNonneg (fun b => -H b j) (fun b => by
      change 0 ≤ -H b j
      have := nonpos b; omega) (by rw [sumNeg,cols]; decide) i
    omega
  obtain ⟨i,j,hp⟩ := hex
  obtain ⟨a,ha,any⟩ := findHit _ (fun b => (List.finRange J).any (fun j => 0 < H b j))
    ⟨i,inRange i,List.any_eq_true.mpr ⟨j,inRange j,by simpa using hp⟩⟩
  obtain ⟨s,hf,hs⟩ := findHit _ _ (List.any_eq_true.mp any)
  simp only [extract,ha,hf,bind,Option.bind]
  exact walkSigned H rows cols _ a s [] (by simp; omega) (by simp) (by simp) (by simpa using hs) trivial

/-- Balanced matrices always return a checked decomposition. -/
theorem decompose_complete (H : Matrix I J)
    (rows : ∀ i, axisSum J (H i) = 0)
    (cols : ∀ j, axisSum I (fun i => H i j) = 0) : (decompose H).isSome := by
  rw [decompose]
  split
  · rfl
  · rename_i hn
    obtain ⟨c,hex,hs⟩ := extractSigned H rows cols hn
    let R : Matrix I J := fun i j => H i j - c.value i j
    have lt : mass R < mass H := signedDecrease H c hs
    have check := And.intro (signedValues H c hs).1 lt
    obtain ⟨hr,hc⟩ := residualMargins H c
    have tail := decompose_complete R (fun i => (hr i).trans (rows i))
      (fun j => (hc j).trans (cols j))
    cases he : decompose R with
    | none => simp [he] at tail
    | some cert =>
      simp only [hex,bind,Option.bind]
      rw [dif_pos check]
      dsimp [R] at he
      rw [he]
      rfl
termination_by mass H

/-- Computational entry point for the prefix-rounding construction. -/
def certifiedDecomposition (H : Matrix I J)
    (rows : ∀ i, axisSum J (H i) = 0)
    (cols : ∀ j, axisSum I (fun i => H i j) = 0) : Certificate H :=
  (decompose H).get (decompose_complete H rows cols)

end MinusOne.SignedCycles
