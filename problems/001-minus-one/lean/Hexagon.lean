import MinusOne

namespace MinusOne

structure Triple (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Triple

def first (t : Triple n) : Pair n := ⟨t.a, t.b, t.ab⟩
def outer (t : Triple n) : Pair n := ⟨t.a, t.c, t.ac⟩
def last (t : Triple n) : Pair n := ⟨t.b, t.c, t.bc⟩

end Triple

variable (r : Triple I) (c : Triple J) (l : Pair K)

def leftRect : Move I J K := ⟨r.first, c.first, l⟩
def rightRect : Move I J K := ⟨r.outer, c.last, l⟩

-- The three rows carry (+a,-c), (-a,+b), (-b,+c) on the column triple.
def hexDelta (i : Fin I) (j : Fin J) : Int :=
  if i = r.a then pulse c.outer j else
  if i = r.b then -pulse c.first j else
  if i = r.c then -pulse c.last j else 0

def hexEnd (x : Table I J K) : Table I J K :=
  fun i j k => x i j k + hexDelta r c i j * pulse l k

private theorem pulse_at (p : Pair n) (i : Fin n) :
    pulse p i = (if i = p.pos then 1 else 0) - (if i = p.neg then 1 else 0) := by
  simp [pulse, Fin.val_inj]

private theorem rectanglesSum (i : Fin I) (j : Fin J) :
    pulse r.first i * pulse c.first j + pulse r.outer i * pulse c.last j =
    hexDelta r c i j := by
  simp only [hexDelta, pulse_at, Triple.first, Triple.outer, Triple.last]
  by_cases ha : i = r.a <;> by_cases hb : i = r.b <;> by_cases hc : i = r.c <;>
    simp_all [r.ab, r.ac, r.bc, Ne.symm r.ab, Ne.symm r.ac, Ne.symm r.bc] <;> omega

private theorem composeRects (x : Table I J K) :
    (rightRect r c l).apply ((leftRect r c l).apply x) = hexEnd r c l x ∧
    (leftRect r c l).apply ((rightRect r c l).apply x) = hexEnd r c l x := by
  constructor <;> funext i j k <;>
    simp only [Move.apply, leftRect, rightRect, hexEnd, ← rectanglesSum, Int.add_mul] <;> omega

-- Outside (r.a,c.b) at most one rectangle has a nonzero update.
private theorem disjointOffChord (i : Fin I) (j : Fin J) (h : ¬(i = r.a ∧ j = c.b)) :
    pulse r.first i * pulse c.first j = 0 ∨ pulse r.outer i * pulse c.last j = 0 := by
  simp only [pulse_at, Triple.first, Triple.outer, Triple.last]
  by_cases hi : i = r.a
  · have hj : j ≠ c.b := fun e => h ⟨hi,e⟩
    by_cases e : j = c.a <;> simp [hj, e, c.ab, c.ac]
  · by_cases e : i = r.b <;> simp [hi, e, r.bc, Ne.symm r.ab]

def hexMoves (x : Table I J K) : List (Move I J K) :=
  if 0 ≤ x r.a c.b l.pos then [leftRect r c l, rightRect r c l]
  else [rightRect r c l, leftRect r c l]

theorem hexReplay (x : Table I J K) (hx : Safe x) (hy : Safe (hexEnd r c l x))
    (hs : -1 ≤ x r.a c.b l.pos + x r.a c.b l.neg) :
    replay x (hexMoves r c l x) = some (hexEnd r c l x) := by
  let L := leftRect r c l
  let R := rightRect r c l
  obtain ⟨hLR,hRL⟩ := composeRects r c l x
  have mid (i : Fin I) (j : Fin J) (k : Fin K) (h : ¬(i = r.a ∧ j = c.b)) :
      -1 ≤ L.apply x i j k ∧ -1 ≤ R.apply x i j k := by
    have endLR := congrFun (congrFun (congrFun hLR i) j) k
    have start := hx i j k
    have finish := hy i j k
    rcases disjointOffChord r c i j h with hz | hz <;>
      simp only [L, R, Move.apply, leftRect, rightRect, hz, Int.zero_mul, Int.add_zero] at * <;> omega
  have chord (k : Fin K) :
      L.apply x r.a c.b k = x r.a c.b k - pulse l k ∧
      R.apply x r.a c.b k = x r.a c.b k + pulse l k := by
    simp [L, R, Move.apply, leftRect, rightRect, pulse_at, Triple.first, Triple.outer,
      Triple.last, r.ab, r.ac, Ne.symm c.ab, c.bc] <;> omega
  apply (replay_spec _ _ _).mpr
  unfold hexMoves
  split
  · apply Valid.step hx
    apply Valid.step
    · intro i j k
      by_cases h : i = r.a ∧ j = c.b
      · obtain ⟨rfl,rfl⟩ := h
        rw [(chord k).1, pulse_at]
        have := hx r.a c.b k
        split <;> split <;> simp_all <;> omega
      · exact (mid i j k h).1
    · rw [hLR]
      exact .stop hy
  · apply Valid.step hx
    apply Valid.step
    · intro i j k
      by_cases h : i = r.a ∧ j = c.b
      · obtain ⟨rfl,rfl⟩ := h
        rw [(chord k).2, pulse_at]
        have := hx r.a c.b k
        split <;> split <;> simp_all <;> omega
      · exact (mid i j k h).2
    · rw [hRL]
      exact .stop hy

end MinusOne
