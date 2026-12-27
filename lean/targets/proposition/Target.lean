import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Polynomial

noncomputable def crossedQInteger (n : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range n, X ^ i

noncomputable def crossedQFactorial (n : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range n, crossedQInteger (i + 1)

noncomputable def crossedGaussian (n k : ℕ) : ℚ[X] :=
  crossedQFactorial n / (crossedQFactorial k * crossedQFactorial (n - k))

def crossedDominates (f g : ℚ[X]) : Prop :=
  ∀ d : ℕ, g.coeff d ≤ f.coeff d

def wishpool_target_prop : Prop :=
  ∀ A B a b D E d e : ℕ, B ≤ A → b ≤ a → E ≤ D → e ≤ d →
    let F := crossedGaussian A B
    let G := crossedGaussian a b
    let H := crossedGaussian D E
    let I := crossedGaussian d e
    crossedDominates F G → crossedDominates H I →
    (F * H).natDegree = (G * I).natDegree →
    ∀ R S : ℚ[X], F = R * I → G = S * H →
      ∀ t : ℕ, 0 ≤ (R - S).coeff t
