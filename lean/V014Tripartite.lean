import V014Load

namespace MinusOne.Tripartite
open V014 V014.Torus12 V015

/-- The three kinds of edges of the complete tripartite graph K_{I,J,K}. -/
inductive Edge (I J K : Nat) where
  | ij (i : Fin I) (j : Fin J)
  | ik (i : Fin I) (k : Fin K)
  | jk (j : Fin J) (k : Fin K)

/-- A triangle has one vertex in each part. Sum its counts over the possible
third vertices to obtain the multiplicity of a given edge. -/
def multiplicity (x : Table I J K) : Edge I J K → Int
  | .ij i j => axisSum K (x i j)
  | .ik i k => axisSum J (fun j => x i j k)
  | .jk j k => axisSum I (fun i => x i j k)

/-- Any two nonnegative triangle decompositions with the prescribed edge
multiplicities can be joined by basic moves with total deficit at most one. -/
def SingleDefectConnected (μ : Edge I J K → Int) : Prop :=
  ∀ x y : Table I J K, Prefix.Nonnegative x → Prefix.Nonnegative y →
    multiplicity x = μ → multiplicity y = μ →
    ∃ ms : List (Move I J K), stateAt x ms ms.length = y ∧ PeakLE x ms 1

theorem positive_nonuniform_counterexample :
    ∃ μ : Edge 96 96 144 → Int, (∀ e, 0 < μ e) ∧
      (∃ e f, μ e ≠ μ f) ∧ ¬ SingleDefectConnected μ := by
  refine ⟨multiplicity (endpoint true), ?_, ?_, ?_⟩
  · have pos := endpoint_positive true
    intro e
    cases e with
    | ij i j => exact pos.2.2 i j
    | ik i k => exact pos.2.1 i k
    | jk j k => exact pos.1 j k
  · -- All 144 layers contain the diagonal (0,0). Auxiliary layer 48
    -- contains every column in row 0, giving a different multiplicity, 96.
    refine ⟨.ij 0 0, .ik 0 48, ?_⟩
    have diagonal : multiplicity (endpoint true) (.ij 0 0) = 144 := by decide +kernel
    have row : multiplicity (endpoint true) (.ik 0 48) = 96 := by decide +kernel
    omega
  · intro connected
    have same : multiplicity (endpoint false) = multiplicity (endpoint true) := by
      funext e
      cases e with
      | ij i j => exact (endpoint_sameMargins.2.2 i j).symm
      | ik i k => exact (endpoint_sameMargins.2.1 i k).symm
      | jk j k => exact (endpoint_sameMargins.1 j k).symm
    obtain ⟨ms, finish, peak⟩ := connected _ _ (endpoint_nonnegative true)
      (endpoint_nonnegative false) rfl same
    have reach := replay_of_peak_le_one peak
    rw [finish] at reach
    obtain ⟨t, ht, lo, hi⟩ := crossing_of_replay reach
    have lower := torus_boundary_lower _ lo hi
    have upper := boundary_at_prefix residual_load ms t
    have small := peak t ht
    omega

/-- Positive, nonuniform edge multiplicities do not guarantee single-defect
connectivity for all complete tripartite graphs with nonempty parts. -/
theorem not_always_singleDefectConnected :
    ¬ (∀ (I J K : Nat), 0 < I → 0 < J → 0 < K → ∀ μ : Edge I J K → Int,
      (∀ e, 0 < μ e) → (∃ e f, μ e ≠ μ f) → SingleDefectConnected μ) := by
  intro all
  obtain ⟨μ, pos, nonuniform, disconnected⟩ := positive_nonuniform_counterexample
  exact disconnected (all 96 96 144 (by decide) (by decide) (by decide) μ pos nonuniform)

end MinusOne.Tripartite
