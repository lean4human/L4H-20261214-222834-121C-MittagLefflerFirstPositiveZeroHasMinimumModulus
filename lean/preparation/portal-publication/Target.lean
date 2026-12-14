import Mathlib

def wishpool_target_prop : Prop :=
  ∀ α : ℝ, 1 < α → α < 2 →
    let f : ℂ → ℂ := fun z =>
      tsum (fun n : ℕ =>
        (-z) ^ n / Complex.Gamma (Complex.ofReal (α * (n : ℝ) + (α - 2))))
    ∃ p : ℝ, 0 < p ∧ f (p : ℂ) = 0 ∧
      (∀ x : ℝ, 0 < x → f (x : ℂ) = 0 → p ≤ x) ∧
      (∀ z : ℂ, f z = 0 → p ≤ ‖z‖)
