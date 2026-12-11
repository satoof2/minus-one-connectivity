import V014Counterexample

namespace MinusOne.V014.Torus12

private def lines := List.finRange 12
private def steps := List.range 24

/-- Each step starts on U for even t and on L for odd t. A horizontal
    circuit advances east, and a vertical circuit advances south. -/
private def position (vertical : Bool) (line : Fin 12) (t : Nat) : Fin 144 :=
  let moving := ((t+1)/2) % 12
  let x := if vertical then line.val else moving
  let y := if vertical then (12-moving)%12 else line.val
  ⟨12*x+y, by dsimp [x,y,moving]; cases vertical <;> simp <;> omega⟩

private def vertexAt (v : Bool) (l : Fin 12) (t : Nat) :=
  faceCell (decide (t%2 = 0)) (position v l t)

private def edgeAt (v : Bool) (l : Fin 12) (t : Nat) : Edge :=
  let d := if t%2 = 1 then 0 else if v then 2 else 1
  ⟨3*(position v l t).val + d, by dsimp [d]; split <;> (try split) <;> omega⟩

private def vertices (v : Bool) (l : Fin 12) := steps.map (vertexAt v l)
private def edges (v : Bool) (l : Fin 12) := steps.map (edgeAt v l)
private def remaining (v : Bool) : List Edge :=
  (List.finRange 144).map fun s => ⟨3*s.val + (if v then 1 else 2), by cases v <;> simp <;> omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem partitions (v : Bool) :
    (lines.flatMap (vertices v)).Perm faces ∧
    (lines.flatMap (edges v) ++ remaining v).Perm (List.finRange 432) := by
  cases v <;> decide +kernel

private theorem closed (v : Bool) (l : Fin 12) : vertexAt v l 24 = vertexAt v l 0 := by rfl

set_option maxRecDepth 100000 in
private theorem shared_vertex (h k : Fin 12) :
    ∃ c, c ∈ vertices false h ∧ c ∈ vertices true k := by
  have cross : ∀ h k : Fin 12, vertexAt false h (2*k.val) =
      vertexAt true k (2*((12-h.val)%12)) := by decide +kernel
  refine ⟨vertexAt false h (2*k.val), List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), (cross h k).symm⟩

private def mixed (p : α → Bool) (xs : List α) : Bool :=
  xs.any p && xs.any (fun a => !(p a))

private def dist (a b : Bool) : Nat := if a = b then 0 else 1

private theorem triangle (a b c : Bool) : dist a c ≤ dist a b + dist b c := by
  cases a <;> cases b <;> cases c <;> decide

private def changes (f : Nat → Bool) (n : Nat) :=
  (List.range n).countP (fun t => decide (f t ≠ f (t+1)))

private theorem changes_succ (f : Nat → Bool) (n : Nat) :
    changes f (n+1) = changes f n + dist (f n) (f (n+1)) := by
  simp only [changes, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
  by_cases h : f n = f (n+1) <;> simp [dist,h]

private theorem walk_dist (f : Nat → Bool) (n) : dist (f 0) (f n) ≤ changes f n := by
  induction n with
  | zero => simp [dist,changes]
  | succ n ih =>
    rw [changes_succ]
    have := triangle (f 0) (f n) (f (n+1))
    omega

private theorem via (f : Nat → Bool) (n t : Nat) (ht : t ≤ n) :
    dist (f 0) (f t) + dist (f t) (f n) ≤ changes f n := by
  induction n with
  | zero =>
    have eq : t = 0 := by omega
    subst t; simp [dist,changes]
  | succ n ih =>
    by_cases last : t = n+1
    · subst t; simpa [dist] using walk_dist f (n+1)
    · have prev := ih (by omega)
      have tri := triangle (f t) (f n) (f (n+1))
      rw [changes_succ]; omega

private theorem mixed_cycle (p : FaceCell → Bool) (v l)
    (hm : mixed p (vertices v l) = true) :
    2 ≤ changes (fun t => p (vertexAt v l t)) 24 := by
  let f t := p (vertexAt v l t)
  have opposite : ∃ t, t < 24 ∧ f t ≠ f 0 := by
    obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp hm
    cases h : f 0 with
    | false =>
      obtain ⟨c,hc,hp⟩ := List.any_eq_true.mp pos
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      exact ⟨t,List.mem_range.mp ht, Bool.ne_false_iff.mpr hp⟩
    | true =>
      obtain ⟨c,hc,hp⟩ := List.any_eq_true.mp neg
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
      exact ⟨t,List.mem_range.mp ht, by change p _ ≠ _; simpa [h] using hp⟩
  obtain ⟨t,ht,ne⟩ := opposite
  have back : f 24 = f 0 := congrArg p (closed v l)
  have d := via f 24 t (by omega)
  simpa [back,dist,ne,Ne.symm ne] using d

private def edgeBit (p : FaceCell → Bool) (e : Edge) :=
  decide (p (upperCell e) ≠ p (lowerCell e))

/- Check the two endpoints of every circuit step, including its closing edge. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem adjacent (v : Bool) :
    ∀ (l : Fin 12) (s : Fin 24),
      let e := edgeAt v l s.val
      let a := vertexAt v l s.val
      let b := vertexAt v l (s.val+1)
      (a = upperCell e ∧ b = lowerCell e) ∨ (a = lowerCell e ∧ b = upperCell e) := by
  cases v <;> decide +kernel

private theorem line_cut (p : FaceCell → Bool) (v l) :
    (edges v l).countP (edgeBit p) = changes (fun t => p (vertexAt v l t)) 24 := by
  rw [edges,List.countP_map]
  apply List.countP_congr
  intro t ht
  have h := adjacent v l ⟨t,List.mem_range.mp ht⟩
  change decide (p (upperCell _) ≠ p (lowerCell _)) = true ↔
    decide (p (vertexAt v l t) ≠ p (vertexAt v l (t+1))) = true
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [a,b,ne_comm]

private theorem mixed_cost (p : FaceCell → Bool) (v) (ls : List (Fin 12)) :
    2 * ls.countP (fun l => mixed p (vertices v l)) ≤
      (ls.flatMap (edges v)).countP (edgeBit p) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.countP_cons, List.flatMap_cons, List.countP_append]
    split
    · rename_i hm
      have := mixed_cycle p v l hm
      rw [← line_cut] at this; omega
    · omega

private theorem mixed_budget (p : FaceCell → Bool) (v) :
    2 * lines.countP (fun l => mixed p (vertices v l)) ≤ (List.finRange 432).countP (edgeBit p) := by
  have perm := (partitions v).2.countP_eq (edgeBit p)
  rw [List.countP_append] at perm
  have bound := mixed_cost p v lines
  omega

private theorem no_pure_area (p : FaceCell → Bool) (ls : List (Fin 12))
    (noPure : ∀ l ∈ ls, ¬ ∀ c ∈ vertices false l, p c = true) :
    (ls.flatMap (vertices false)).countP p ≤ 24 * ls.countP (fun l => mixed p (vertices false l)) := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have rest := ih fun k hk => noPure k (List.mem_cons_of_mem _ hk)
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons]
    by_cases h : mixed p (vertices false l) = true
    · have n := List.countP_le_length (p := p) (l := vertices false l)
      change (vertices false l).countP p ≤ 24 at n
      simp [h]; omega
    · have empty : (vertices false l).countP p = 0 := by
        apply List.countP_eq_zero.mpr
        intro c hc pc
        have neg : (vertices false l).any (fun a => !(p a)) = true := by
          apply Bool.ne_false_iff.mp
          intro hn
          apply noPure l (by simp)
          intro a ha
          cases hpa : p a with
          | true => rfl
          | false =>
            have ht : (vertices false l).any (fun a => !(p a)) = true := List.any_eq_true.mpr ⟨a, ha, (show (!(p a)) = true by simp [hpa])⟩
            rw [hn] at ht; contradiction
        exact h (Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨c,hc,pc⟩,neg⟩)
      simp [h, empty, rest]

private theorem pure_line (p : FaceCell → Bool) (area : 120 < faces.countP p)
    (few : lines.countP (fun l => mixed p (vertices false l)) ≤ 5) :
    ∃ l ∈ lines, ∀ c ∈ vertices false l, p c = true := by
  apply Classical.byContradiction
  intro none
  have bound := no_pure_area p lines (fun l hl all => none ⟨l,hl,all⟩)
  rw [(partitions false).1.countP_eq p] at bound
  omega

private theorem abstract_cut (p : FaceCell → Bool)
    (lo : 144 ≤ faces.countP p) (hi : faces.countP p ≤ 151) :
    12 ≤ (List.finRange 432).countP (edgeBit p) := by
  apply Nat.le_of_not_gt
  intro small
  have hb := mixed_budget p false
  have few : lines.countP (fun l => mixed p (vertices false l)) ≤ 5 := by omega
  have total : faces.length = 288 := by simp [faces,faceList]
  have splitArea := List.length_eq_countP_add_countP p (l := faces)
  obtain ⟨inside,_,allIn⟩ := pure_line p (by omega) few
  let q := fun c => !(p c)
  have compArea : 120 < faces.countP q := by
    simpa [q] using (show 120 < faces.countP (fun a => ¬ p a) by omega)
  have compMixed (l) : mixed q (vertices false l) = mixed p (vertices false l) := by
    simp [mixed,q,Bool.and_comm]
  obtain ⟨outside,_,allOut⟩ := pure_line q compArea (by simpa only [compMixed] using few)
  have every (k : Fin 12) : mixed p (vertices true k) = true := by
    obtain ⟨a,ai,ak⟩ := shared_vertex inside k
    obtain ⟨b,bo,bk⟩ := shared_vertex outside k
    exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨a,ak,allIn a ai⟩,
      List.any_eq_true.mpr ⟨b,bk,allOut b bo⟩⟩
  have full := List.countP_eq_length.mpr (fun k (_ : k ∈ lines) => every k)
  have vb := mixed_budget p true
  rw [full] at vb
  simp only [lines,List.length_finRange] at vb
  omega

private theorem face_mem (b : Bool) (i : Fin 144) : faceCell b i ∈ faceList b := by
  apply List.mem_map.mpr
  refine ⟨i, ?_, rfl⟩
  have idx : i.val < (List.finRange 144).length := by simp
  simpa using List.getElem_mem (l := List.finRange 144) idx

private theorem bit_indicator (z : Table 96 96 144) (e : Edge) :
    cutEdge 1 (atCell z (upperCell e)) (atCell z (lowerCell e)) =
      if edgeBit (flipped z) e then 1 else 0 := by
  have up : upperCell e ∈ faceList true := face_mem true _
  have low : lowerCell e ∈ faceList false := face_mem false _
  have disj := (List.pairwise_append.mp faces_nodup).2.2
  have excl : lowerCell e ∉ faceList true := fun h => (disj _ h _ low) rfl
  simp only [edgeBit, flipped, if_pos up, if_neg excl, cutEdge]
  by_cases a : atCell z (upperCell e) ≤ 0 <;> by_cases b : 1 ≤ atCell z (lowerCell e) <;>
    simp [a,b]

private theorem axis_count (p : Fin n → Bool) :
    (axisSum n fun i => if p i then 1 else 0) = ((List.finRange n).countP p : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last]
    simp only [axisSum, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil,
      Int.natCast_add]
    have rec := ih (fun i => p i.castSucc)
    cases h : p (Fin.last n) <;> simp [h,Function.comp_def] at * <;> omega

theorem torus_boundary_lower (z : Table 96 96 144) (lo : 144 ≤ size z) (hi : size z ≤ 151) :
    12 ≤ boundarySize z := by
  have h := abstract_cut (flipped z) lo hi
  unfold boundarySize
  simp only [bit_indicator, axis_count]
  omega

theorem counterexample_of_load (load : ResidualLoadBound) : CounterexampleAt12 :=
  counterexample_of_bounds load torus_boundary_lower

#print axioms torus_boundary_lower
#print axioms counterexample_of_load

end MinusOne.V014.Torus12
