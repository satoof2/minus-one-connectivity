import Std

namespace MinusOne.TimeGrid

-- Zero entries impose no restriction on the denominator.
def size : List Int → Nat
  | [] => 1
  | p :: ps => if p = 0 then size ps else Nat.lcm p.natAbs (size ps)

theorem positive (ps : List Int) : 0 < size ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [size]
    split
    · exact ih
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

private theorem divides (ps : List Int) (p : Int) (h : p ∈ ps) (nz : p ≠ 0) :
    p.natAbs ∣ size ps := by
  induction ps with
  | nil => contradiction
  | cons b ps ih =>
    rcases List.mem_cons.mp h with eq | tail
    · subst b; simpa [size,nz] using Nat.dvd_lcm_left p.natAbs (size ps)
    · simp only [size]
      split
      · exact ih tail
      · exact Nat.dvd_trans (ih tail) (Nat.dvd_lcm_right _ _)

-- Definitionally equal to MatrixRounding.Rounded; no dependency on its construction.
abbrev Rounded (n d p q : Int) := -d < d*q - n*p ∧ d*q - n*p < d

private theorem slack (m d e : Int) (md : m ∣ d) (me : m ∣ e)
    (lo : -d < e) (hi : e < d) : m ≤ d+e ∧ m ≤ d-e :=
  ⟨Int.le_of_dvd (by omega) (Int.dvd_add md me),
   Int.le_of_dvd (by omega) (Int.dvd_sub md me)⟩

/-- Both endpoint boxes embed into the box at the midpoint of this grid cell. -/
theorem midpoint (ps : List Int) (p : Int) (hp : p ∈ ps)
    (h : Fin (size ps)) (q : Int) :
    (Rounded h.val (size ps) p q ∨ Rounded ((h.val : Int)+1) (size ps) p q) →
    Rounded (2*(h.val : Int)+1) (2*(size ps : Int)) p q := by
  let d : Int := size ps
  let n : Int := h.val
  change (Rounded n d p q ∨ Rounded (n+1) d p q) → Rounded (2*n+1) (2*d) p q
  intro H
  simp only [Rounded, Int.add_mul, Int.mul_assoc, Int.one_mul] at *
  by_cases hz : p = 0
  · subst p; simp at *; omega
  have md : (p.natAbs : Int) ∣ d := Int.ofNat_dvd.mpr (divides ps p hp hz)
  have mp : (p.natAbs : Int) ∣ p := by cases p <;> simp
  have me : (p.natAbs : Int) ∣ d*q - n*p :=
    Int.dvd_sub (Int.dvd_trans md (Int.dvd_mul_right d q)) (Int.dvd_trans mp (Int.dvd_mul_left n p))
  rcases H with H | H
  · have := slack _ _ _ md me H.1 H.2
    omega
  · have := slack _ d (d*q - n*p - p) md (Int.dvd_sub me mp) (by omega) (by omega)
    omega

end MinusOne.TimeGrid
