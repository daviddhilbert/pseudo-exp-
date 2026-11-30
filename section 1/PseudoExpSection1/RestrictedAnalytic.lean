module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Restricted analytic functions

Section 1 of the paper: a restricted analytic function `ℝ^n → ℝ` is given on the cube `[-1, 1]^n`
by a power series in `n` variables over `ℝ` that converges in a neighborhood of `[-1, 1]^n`, and
is `0` elsewhere.

A power series converges on a neighborhood of the compact cube exactly when it converges
absolutely on some cube `[-ρ, ρ]^n` with `ρ > 1`; this is the form used here
(`IsRestrictedAnalytic`): the coefficients `c` satisfy `∑ |c_α| ρ^{|α|} < ∞` for some `ρ > 1`.
-/

public section

noncomputable section

namespace PseudoExp.Section1

/-- The closed cube `[-1, 1]^n`. -/
@[expose] def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ 1}

/-- The monomial `x^α = ∏ x_i^{α_i}`. -/
@[expose] def monomial {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ := ∏ i, x i ^ α i

open Classical in
/-- `f` is a restricted analytic function: on the cube it is the sum of a power series that
converges absolutely on a larger cube `[-ρ, ρ]^n`, `ρ > 1`, and it is `0` off the cube. -/
@[expose] def IsRestrictedAnalytic {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (c : (Fin n → ℕ) → ℝ) (ρ : ℝ), 1 < ρ ∧ Summable (fun α => |c α| * ρ ^ (∑ i, α i)) ∧
    ∀ x, f x = if x ∈ cube n then ∑' α, c α * monomial α x else 0

/-- The restricted analytic functions in `n` variables. -/
@[expose] def RestrictedAnalytic (n : ℕ) : Type := {f : (Fin n → ℝ) → ℝ // IsRestrictedAnalytic f}

/-- The zero function is restricted analytic. -/
theorem isRestrictedAnalytic_zero (n : ℕ) : IsRestrictedAnalytic (fun _ : Fin n → ℝ => (0 : ℝ)) :=
  ⟨fun _ => 0, 2, by norm_num, by simp, fun x => by simp⟩

instance (n : ℕ) : Inhabited (RestrictedAnalytic n) := ⟨⟨_, isRestrictedAnalytic_zero n⟩⟩

end PseudoExp.Section1
