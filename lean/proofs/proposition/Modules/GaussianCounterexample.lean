import Target
import Mathlib

open Polynomial
namespace Gauss
theorem step (n : ℕ) : crossedQFactorial (n+1) = crossedQFactorial n * crossedQInteger (n+1) := Finset.prod_range_succ _ _
theorem one : crossedQInteger 1 = 1 := by simp [crossedQInteger]
theorem qne (n : ℕ) : crossedQInteger (n+1) ≠ 0 := by
  intro eq
  have h := congrArg (Polynomial.eval (1:ℚ)) eq
  simp [crossedQInteger,Polynomial.eval_finsetSum] at h
  have p : (0:ℚ) < n + 1 := by positivity
  exact ne_of_gt p h

theorem nonzero (n : ℕ) : crossedQFactorial n ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => qne i)

theorem two (n : ℕ) (p : ℚ[X]) (e : crossedQInteger (n+1)*crossedQInteger (n+2) = p * crossedQInteger 2) :
    crossedGaussian (n+2) 2 = p := by
  unfold crossedGaussian
  rw [Nat.add_sub_cancel]
  have a : crossedQFactorial 2 = crossedQInteger 2 := by
    rw [step 1,step 0,one]
    simp [show crossedQFactorial 0 = 1 by simp [crossedQFactorial]]
  have d : crossedQFactorial 2 * crossedQFactorial n ≠ 0 := mul_ne_zero (nonzero _) (nonzero _)
  have b : crossedQFactorial (n+2) = p*(crossedQFactorial 2*crossedQFactorial n) := by
    rw [step (n+1),step n,mul_assoc,e,a]
    ring
  rw [b,mul_div_cancel_right₀ _ d]

theorem five : crossedGaussian 5 1 = crossedQInteger 5 := by
  have d : crossedQFactorial 1 * crossedQFactorial 4 ≠ 0 := mul_ne_zero (nonzero _) (nonzero _)
  have b : crossedQFactorial 5 = crossedQInteger 5*(crossedQFactorial 1*crossedQFactorial 4) := by
    rw [step 4,step 0,one]
    simp [show crossedQFactorial 0 = 1 by simp [crossedQFactorial],mul_comm]
  change crossedQFactorial 5 / (crossedQFactorial 1*crossedQFactorial 4) = crossedQInteger 5
  rw [b,mul_div_cancel_right₀ _ d]
end Gauss

open Polynomial
namespace Gauss
noncomputable def R : ℚ[X] :=
  (1+X^5+X^10)*(1+X^2+X^4+X^6+X^8+X^10+X^12+X^14)
noncomputable def S : ℚ[X] :=
  (1+X^3+X^6+X^9+X^12)*(1+X^4+X^8+X^12)
theorem diff : R - S = (X:ℚ[X])^22-X^21+X^19+X^14+X^10+X^5-X^3+X^2 := by
  unfold R S
  ring
theorem negative : (R-S).coeff 3 = -1 := by
  rw [diff]
  norm_num [coeff_X_pow]
theorem q15 : crossedQInteger 15 = crossedQInteger 5 * (1+X^5+X^10) := by
  simp only [crossedQInteger,Finset.sum_range_succ,Finset.sum_range_zero]
  ring
theorem q16 : crossedQInteger 16 = crossedQInteger 2 * (1+X^2+X^4+X^6+X^8+X^10+X^12+X^14) := by
  simp only [crossedQInteger,Finset.sum_range_succ,Finset.sum_range_zero]
  ring
theorem q15' : crossedQInteger 15 = crossedQInteger 3 * (1+X^3+X^6+X^9+X^12) := by
  simp only [crossedQInteger,Finset.sum_range_succ,Finset.sum_range_zero]
  ring
theorem q16' : crossedQInteger 16 = crossedQInteger 4 * (1+X^4+X^8+X^12) := by
  simp only [crossedQInteger,Finset.sum_range_succ,Finset.sum_range_zero]
  ring
end Gauss

open Polynomial
namespace Gauss
theorem Hval : crossedGaussian 4 2 = crossedQInteger 5 + X^2 := by
  apply two 2
  norm_num [crossedQInteger,Finset.sum_range_succ]
  ring

theorem dominates : crossedDominates (crossedGaussian 4 2) (crossedGaussian 5 1) := by
  intro k
  rw [Hval,five,coeff_add,coeff_X_pow]
  split <;> norm_num

theorem deg : (crossedGaussian 4 2).natDegree = (crossedGaussian 5 1).natDegree := by
  rw [Hval,five]
  have d : (crossedQInteger 5).natDegree = 4 := by
    norm_num [crossedQInteger,Finset.sum_range_succ]
    compute_degree!
  exact natDegree_add_eq_left_of_natDegree_lt (by rw [d,natDegree_X_pow]; decide)

theorem prodR : crossedGaussian 16 2 = R * crossedGaussian 5 1 := by
  apply two 14
  change crossedQInteger 15 * crossedQInteger 16 = _
  rw [five,q15,q16]
  unfold R
  ring

theorem prodS : crossedGaussian 16 2 = S * crossedGaussian 4 2 := by
  apply two 14
  change crossedQInteger 15 * crossedQInteger 16 = _
  have k : crossedQInteger 3 * crossedQInteger 4 = crossedGaussian 4 2 * crossedQInteger 2 := by
    rw [Hval]
    norm_num [crossedQInteger,Finset.sum_range_succ]
    ring
  rw [q15',q16',mul_assoc S,← k]
  unfold S
  ring
theorem degprod : (crossedGaussian 16 2 * crossedGaussian 4 2).natDegree =
    (crossedGaussian 16 2 * crossedGaussian 5 1).natDegree := by
  have b : crossedGaussian 5 1 ≠ 0 := by rw [five]; exact qne 4
  have c : crossedGaussian 4 2 ≠ 0 := by
    intro h
    have t := dominates 0
    rw [h,five] at t
    norm_num [crossedQInteger,Finset.sum_range_succ,coeff_X_pow] at t
  by_cases a : crossedGaussian 16 2 = 0
  · simp [a]
  rw [natDegree_mul a c,natDegree_mul a b,deg]
end Gauss
