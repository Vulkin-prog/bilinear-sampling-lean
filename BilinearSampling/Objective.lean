module

public import BilinearSampling.HuberPenalty
public import BilinearSampling.LineVariation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite penalty minimization problem -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Variation

open Shift Spectrum GridRows Sampling.Dual

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

def fine (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) (n : ℕ) :=
  if (n:ℤ) ∈ Y then J^7 * penalty J (corrected Q J s F n) else 0

def pressure (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) (n : ℕ) :=
  if (n:ℤ) ∈ Y then J^7 * tilt J (corrected Q J s F n) else 0

def objective (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (Y : Set ℤ) (F : ℕ → ℂ) :=
  power N s (F-A) + mean N s (fine Q J s Y F)

structure Minimum (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (X Y : Set ℤ) (F : ℕ → ℂ) :
    Prop where
  lives : Lives X F
  best : ∀ G, Lives X G → objective N Q J s A Y F ≤ objective N Q J s A Y G

theorem corrected_cont (Q J : ℝ) (s : Finset ℕ) (n : ℕ) :
    Continuous (fun F => corrected Q J s F n) := by
  simp only [corrected_eq,field,lifted,T,rows,Spectrum.residual,Spectrum.band,row,smooth,
    carry,square]
  fun_prop

theorem fine_cont (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (n : ℕ) :
    Continuous (fun F => fine Q J s Y F n) := by
  by_cases hn : (n:ℤ) ∈ Y
  · simp only [fine,ite_eq_left hn]
    exact continuous_const.mul ((penalty_continuous J).comp (corrected_cont Q J s n))
  · simp only [fine,ite_eq_right hn]
    exact continuous_const

theorem objective_cont (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (Y : Set ℤ) :
    Continuous (objective N Q J s A Y) := by
  unfold objective power mean mass
  simp only [Pi.sub_apply]
  refine Continuous.add (by fun_prop)
    (Continuous.div_const (continuous_finsetSum _ fun n _ => fine_cont Q J s Y n) N)

theorem T_agree (Q J : ℝ) (he : ∀ n ∈ s, F n = G n) : T Q J s F = T Q J s G := by
  have hh : rows Q J s F = rows Q J s G := by
    funext i y
    rw [rows,rows,row,row]
    exact congrArg _ (sum_congr rfl fun n hn => he n (mem_filter.mp hn).1)
  unfold T
  rw [hh]

theorem objective_agree (N Q J : ℝ) (A : ℕ → ℂ) (Y : Set ℤ)
    (he : ∀ n ∈ s, F n = G n) : objective N Q J s A Y F = objective N Q J s A Y G := by
  have hc : carry Q J s (square F) = carry Q J s (square G) := by
    funext i y
    unfold carry
    congr 1
    exact sum_congr rfl fun n hn => by rw [square,square,he n (mem_filter.mp hn).1]
  have hp : power N s (F-A) = power N s (G-A) := by
    exact mean_congr N fun n hn => by simp only [Pi.sub_apply,he n hn]
  rw [objective,objective,hp]
  congr 1
  apply mean_congr
  intro n _
  simp only [fine,corrected_eq,smooth,T_agree Q J he,hc]

theorem zero_value (hn : 0 < J) (N Q : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (Y : Set ℤ) :
    objective N Q J s A Y 0 = power N s A := by
  have he := (flat hn (by positivity : 0 ≤ 1/J)).1
  simp [objective,power,mass,mean,fine,corrected_eq,T_zero,field,smooth,lifted,carry,
    square,he]

theorem objective_lower (hn : 0 ≤ N) (hj : 0 < J) (Q : ℝ) (s : Finset ℕ)
    (A F : ℕ → ℂ) (Y : Set ℤ) : power N s (F-A) ≤ objective N Q J s A Y F := by
  apply le_add_of_nonneg_right
  refine mean_nonneg hn fun n _ => ?_
  unfold fine
  split_ifs
  · exact mul_nonneg (by positivity) (penalty_nn hj _)
  · exact le_rfl

end Variation

end
end
end Sampling
