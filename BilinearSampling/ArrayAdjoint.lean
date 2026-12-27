module

public import BilinearSampling.ArrayLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two adjoints with the exact normalizations -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Dual

open Shift Spectrum GridRows

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

def dot (N : ℝ) (s : Finset ℕ) (A B : ℕ → ℂ) :=
  (∑ n ∈ s, A n * conj (B n)) / (N:ℂ)

def inner (V W : Rows Q) := (∑ i, ∑ y, V i y * conj (W i y)) / (Q:ℂ)^2

def pairing (M : ℝ) (a : Choices Q) (V W : Rows Q) :=
  (∑ i, ∑ m ∈ observed M (2*M) (num i),
    V i (target (a i) m) * conj (W i (target (a i) m))) / ((Q:ℂ)*M)

theorem dot_self (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    dot N s A A = (power N s A:ℂ) := by
  simp only [dot,power,mass,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem inner_self (V : Rows Q) : inner V V = (raw V:ℂ) := by
  simp only [inner,raw,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem pairing_self (M : ℝ) (a : Choices Q) (V : Rows Q) :
    pairing M a V V = (sample M a V:ℂ) := by
  simp only [pairing,sample,samplePower,← sum_div,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,target]
  ring

theorem row_dot (s : Finset ℕ) (A : ℕ → ℂ) (V : ZMod q₀ → ℂ) (J : ℝ) :
    (∑ y, row q₀ J s A y * conj (V y)) =
      (J:ℂ)⁻¹ * ∑ n ∈ s, A n * conj (V n) := by
  simp only [row,sum_filter,mul_assoc,sum_mul,ite_mul,zero_mul,← mul_sum]
  rw [sum_comm]
  simp

theorem U_dual (h : Scales N J Q) (s : Finset ℕ) (A : ℕ → ℂ) (V : Rows Q) :
    inner (rows Q J s A) V = dot N s A (average V) := by
  simp only [inner,dot,rows,average,row_dot,map_mul,map_inv₀,Complex.conj_ofReal,
    map_sum,← mul_sum]
  conv_rhs => enter [1,2,n];rw [mul_left_comm,mul_sum]
  rw [← mul_sum, sum_comm (s := s),← h.eq,Complex.ofReal_mul]
  ring

theorem T_dual (h : Scales N J Q) (s : Finset ℕ) (A : ℕ → ℂ) (V : Rows Q) :
    inner (T Q J s A) V = dot N s A (Tstar J V) := by
  rw [Tstar,← U_dual h,inner,inner]
  congr 1
  exact sum_congr rfl fun i _ => band_self (retained_sub _ _) _ _

theorem projection_dual (h : Scales N J Q) (s : Finset ℕ) (A : ℕ → ℂ) (V : Rows Q) :
    inner (projected Q J s A) V = dot N s A (viewed J V) := by
  rw [viewed,← U_dual h,inner,inner]
  congr 1
  exact sum_congr rfl fun i _ => band_self (low_sub _ _) _ _

theorem mu_dual (hq : 0 < Q) (M : ℝ) (a : Choices Q) (V W : Rows Q) :
    inner V (mu M a W) = pairing M a V W := by
  have he (i : Moduli Q) : (∑ y, V i y * conj (mu M a W i y)) =
      (Q:ℂ)/M * ∑ m ∈ observed M (2*M) (num i),
        V i (target (a i) m) * conj (W i (target (a i) m)) := by
    refine Eq.trans ?_ (Spectrum.weighted_sum M Q (a i) (V i) (fun y => conj (W i y)))
    exact sum_congr rfl fun y _ => by
      rw [mu,Spectrum.weighted,Spectrum.weighted,map_mul,Complex.conj_ofReal];ring
  have hp : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [inner,pairing,sum_congr rfl (fun i _ => he i),← mul_sum]
  field_simp

end Dual

end
end
end Sampling
