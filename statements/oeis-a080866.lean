import Mathlib

/-!
Hugo Pfoertner's OEIS A080866 gives conjectural numbers of shortest edges of
optimal configurations for the Tammes problem on the two-dimensional sphere.
The table below is the proposed continuation at orders 15 through 50.

https://oeis.org/A080866
Formalization by @matebenyovszky with OpenAI Codex.
-/

namespace OMA.S_oeis_a080866

abbrev UnitSphere := {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}

def contactTable : List ℕ :=
  [30, 32, 34, 34, 34, 39, 40, 42, 43, 60, 48, 46, 52, 52, 54, 63, 60, 66,
   66, 68, 66, 72, 66, 72, 76, 78, 81, 85, 82, 88, 84, 91, 89, 120, 96, 102]

/-- Sum up the pairs at chordal distance exactly `d`, counting each only once. -/
noncomputable def contacts {n : ℕ} (x : Fin n ↪ UnitSphere) (d : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ dist (x ij.1) (x ij.2) = d).card

/-- An optimal packing realizes separation `d`, and every competing packing has
some pair at distance at most `d`. The two bounds characterize the optimal
minimum chord length. Chord length and central angle have the same ordering. -/
def IsOptimalAt {n : ℕ} (x : Fin n ↪ UnitSphere) (d : ℝ) : Prop :=
  (∀ i j : Fin n, i < j → d ≤ dist (x i) (x j)) ∧
  ∀ y : Fin n ↪ UnitSphere, ∃ i j : Fin n, i < j ∧ dist (y i) (y j) ≤ d

/-- Each proposed contact count occurs in a Tammes-optimal configuration. -/
theorem main : ∀ i : Fin contactTable.length,
    ∃ (x : Fin (15 + i.val) ↪ UnitSphere) (d : ℝ),
      IsOptimalAt x d ∧ contacts x d = contactTable.get i := by
  sorry

end OMA.S_oeis_a080866
