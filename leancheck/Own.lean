import Main
-- Statement written independently, Mathlib terms only.
theorem own : ∃ g₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∀ (v : Fin (n + 1)) (p : G.Walk v v), p.IsCycle → g₀ ≤ p.length) →
    ∃ k : ℕ, ∃ (v : Fin (n + 1)) (p : G.Walk v v), p.IsCycle ∧ p.length = 2 ^ k := by
  obtain ⟨g, h⟩ := theorem_C_decidable
  refine ⟨g, fun n G _ hd hg => ?_⟩
  obtain ⟨k, _, v, p, hp⟩ := h G hd hg
  exact ⟨k, v, p, hp⟩
#print axioms own
#print axioms theorem_C_decidable
#print axioms theorem_core_even_cycles
