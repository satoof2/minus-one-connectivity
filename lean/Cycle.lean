import MinusOne

namespace MinusOne.Cycle

abbrev Edge (I J : Nat) := Fin I × Fin J
abbrev Matrix (I J : Nat) := Fin I → Fin J → Int

def spike (a i : Fin n) : Int := if i = a then 1 else 0

-- A fan is indexed by its anchor row, initial column, and successive
-- (non-anchor row, next column) pairs in traversal order.
def delta (a : Fin I) (s : Fin J) : List (Edge I J) → Matrix I J
  | [], _, _ => 0
  | (b,t) :: rest, i,j =>
    (spike a i - spike b i) * (spike s j - spike t j) + delta a t rest i j

def finish (s : Fin J) : List (Edge I J) → Fin J
  | [] => s
  | (_,t) :: rest => finish t rest

private theorem anchor (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (h : a ∉ es.map Prod.fst) (j : Fin J) :
    delta a s es a j = spike s j - spike (finish s es) j := by
  induction es generalizing s with
  | nil => simp [delta, finish]
  | cons e es ih =>
    obtain ⟨b,t⟩ := e
    simp at h
    simp [delta,finish,spike,h.1,ih t (by simpa using h.2)] <;> omega

private theorem absentRow (a i : Fin I) (s : Fin J) (es : List (Edge I J))
    (ha : i ≠ a) (h : i ∉ es.map Prod.fst) (j : Fin J) : delta a s es i j = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp at h
    simp [delta, spike, ha, h.1, ih e.2 (by simpa using h.2)]

private theorem absentCol (a : Fin I) (s j : Fin J) (es : List (Edge I J))
    (hs : j ≠ s) (h : j ∉ es.map Prod.snd) (i : Fin I) : delta a s es i j = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp at h
    simp [delta, spike, hs, h.1, ih e.2 h.1 (by simpa using h.2)]

def shift (l : Pair K) (d : Matrix I J) (x : Table I J K) : Table I J K :=
  fun i j k => x i j k + d i j * pulse l k

def PairSafe (l : Pair K) (x : Table I J K) :=
  ∀ i j, -1 ≤ x i j l.pos + x i j l.neg

private theorem pulseEq (p : Pair K) (k : Fin K) :
    pulse p k = spike p.pos k - spike p.neg k := by simp [pulse,spike,Fin.val_inj]

private theorem pairShift (l : Pair K) (x : Table I J K) (d : Matrix I J)
    (h : PairSafe l x) : PairSafe l (shift l d x) := by
  intro i j
  have := h i j
  simp [shift,pulseEq,spike,l.distinct,Ne.symm l.distinct]
  omega

private theorem join (p : Valid x ms y) (q : Valid y ns z) : Valid x (ms ++ ns) z := by
  induction p with
  | stop => exact q
  | step h _ ih => exact .step h (ih q)

-- The input lists encode alternating simple cycles: the anchor and visited
-- rows are distinct, as are the starting and visited columns.
def generate (l : Pair K) (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (hr : (a :: es.map Prod.fst).Nodup) (hc : (s :: es.map Prod.snd).Nodup)
    (x : Table I J K) (hx : Safe x) (hp : PairSafe l x)
    (hy : Safe (shift l (delta a s es) x)) :
    {ms : List (Move I J K) // Valid x ms (shift l (delta a s es) x)} := by
  match es with
  | [] =>
    have eq : shift l (delta a s []) x = x := by funext i j k; simp [shift,delta]
    rw [eq]; exact ⟨[], Valid.stop hx⟩
  | (b,t)::rest =>
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hr hc
    let m : Move I J K := ⟨⟨a,b,hr.1.1⟩,⟨s,t,hc.1.1⟩,l⟩
    let d := delta a t rest
    let y := shift l (delta a s ((b,t)::rest)) x
    have end1 : shift l d (m.apply x) = y := by
      funext i j k
      simp [shift,m,d,y,delta,Move.apply,pulseEq,Int.add_mul,Int.add_assoc]
    have end2 : m.apply (shift l d x) = y := by
      rw [← end1]
      funext i j k
      simp only [shift,m,Move.apply]; omega
    have mid (i : Fin I) (j : Fin J) (k : Fin K) (h : ¬(i = a ∧ j = t)) :
        -1 ≤ m.apply x i j k ∧ -1 ≤ shift l d x i j k := by
      have start := hx i j k
      have stop := hy i j k
      change -1 ≤ y i j k at stop
      rw [← end1] at stop
      by_cases hd : d i j = 0
      · simp [shift,hd] at stop ⊢
        exact ⟨stop,start⟩
      · have hi : i ≠ b := by
          intro he
          exact hd (he ▸ absentRow a b t rest (Ne.symm hr.1.1) hr.2.1 j)
        have hj : j ≠ s := by
          intro he
          exact hd (he ▸ absentCol a t s rest hc.1.1 hc.1.2 i)
        have zero : m.apply x i j k = x i j k := by
          by_cases he : i = a
          · have ht : j ≠ t := fun eq => h ⟨he,eq⟩
            simp [m,Move.apply,pulseEq,spike,hj,ht]
          · simp [m,Move.apply,pulseEq,spike,he,hi]
        simp only [shift,zero] at stop ⊢
        exact ⟨start,stop⟩
    have leftChord (k : Fin K) : m.apply x a t k = x a t k - pulse l k := by
      simp [m,Move.apply,pulseEq,spike,hr.1.1,Ne.symm hc.1.1] <;> omega
    have rows : (a :: rest.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hr.1.2,hr.2.2⟩
    have cols : (t :: rest.map Prod.snd).Nodup := List.nodup_cons.mpr hc.2
    by_cases first : 0 ≤ x a t l.pos
    · have hm : Safe (m.apply x) := by
        intro i j k
        by_cases h : i = a ∧ j = t
        · obtain ⟨hi,hj⟩ := h; subst i; subst j
          rw [leftChord,pulseEq]
          have := hx a t k
          simp only [spike]
          split <;> split <;> (try subst k) <;> simp at * <;> omega
        · exact (mid i j k h).1
      have pm : PairSafe l (m.apply x) := by
        exact pairShift l x (fun i j => pulse m.row i * pulse m.col j) hp
      let ⟨ms,p⟩ := generate l a t rest rows cols (m.apply x) hm pm (by rwa [end1])
      exact ⟨m::ms, by change Valid x (m::ms) y; rw [← end1]; exact Valid.step hx p⟩
    · have hm : Safe (shift l d x) := by
        intro i j k
        by_cases h : i = a ∧ j = t
        · obtain ⟨hi,hj⟩ := h; subst i; subst j
          have bound := hp a t
          have start := hx a t k
          simp only [shift,d,anchor a t rest hr.1.2,pulseEq,spike,if_pos rfl]
          by_cases ef : t = finish t rest <;> (first | rw [if_pos ef] | rw [if_neg ef]) <;>
            by_cases ep : k = l.pos <;> by_cases en : k = l.neg <;>
            simp [ep,en,l.distinct,Ne.symm l.distinct] at start ⊢ <;> omega
        · exact (mid i j k h).2
      let ⟨ms,p⟩ := generate l a t rest rows cols x hx hp hm
      have q : Valid (shift l d x) [m] y := .step hm (by rw [end2]; exact Valid.stop hy)
      exact ⟨ms ++ [m], join p q⟩

-- The traversal contributes (-previous,+next) on each visited row.
-- The closing row contributes (+initial,-final).
def visited (s : Fin J) : List (Edge I J) → Matrix I J
  | [], _, _ => 0
  | (b,t)::rest, i,j =>
    spike b i * (spike t j - spike s j) + visited t rest i j

def boundary (a : Fin I) (s : Fin J) (es : List (Edge I J)) : Matrix I J :=
  fun i j => spike a i * (spike s j - spike (finish s es) j) + visited s es i j

theorem delta_boundary (a : Fin I) (s : Fin J) (es : List (Edge I J)) :
    delta a s es = boundary a s es := by
  funext i j
  induction es generalizing s with
  | nil => simp [delta,boundary,finish,visited]
  | cons e rest ih =>
    obtain ⟨b,t⟩ := e
    simp only [delta, ih t, boundary, finish, visited, Int.sub_mul, Int.mul_sub]
    omega

theorem generate_replay (l : Pair K) (a : Fin I) (s : Fin J) (es : List (Edge I J))
    (hr : (a :: es.map Prod.fst).Nodup) (hc : (s :: es.map Prod.snd).Nodup)
    (x : Table I J K) (hx : Safe x) (hp : PairSafe l x)
    (hy : Safe (shift l (boundary a s es) x)) :
    replay x (generate l a s es hr hc x hx hp (by rwa [delta_boundary])).val =
      some (shift l (boundary a s es) x) := by
  let g := generate l a s es hr hc x hx hp (by rwa [delta_boundary])
  apply (replay_spec _ _ _).mpr
  change Valid x g.val _
  exact (congrArg (fun d => Valid x g.val (shift l d x)) (delta_boundary a s es)).mp g.property

end MinusOne.Cycle
