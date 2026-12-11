import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∃ (d n : ℕ), 0 < d ∧ 3 * d / 2 < n ∧
    ∃ (q : Fin n → ℝ) (ρ : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ x, 0 < q x) ∧
      (∑ x, q x) = 1 ∧
      Function.Injective ρ ∧
      (∀ x, (ρ x).PosSemidef ∧ Matrix.trace (ρ x) = 1) ∧
      ∃ (m : ℕ) (M : Fin m → Matrix (Fin d) (Fin d) ℂ)
        (f : Fin m → Fin 2 → Fin n),
        (∀ z, (M z).PosSemidef) ∧
        (∑ z, M z) = 1 ∧
        (∀ z, f z 0 ≠ f z 1) ∧
        (∑ z, ∑ ℓ, q (f z ℓ) * (Matrix.trace (ρ (f z ℓ) * M z)).re) = 1
