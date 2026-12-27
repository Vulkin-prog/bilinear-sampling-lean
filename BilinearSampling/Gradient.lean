module

public import BilinearSampling.Stationarity
public import BilinearSampling.Minimizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cancellation of the value at the base point in the Euler equation -/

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

def jointTerm (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) (n : ℕ) :=
  (Q:ℂ)⁻¹ * ∑ i : Moduli Q, off (num i) J s (toSeq b) n * GridRows.L (num i) J s F n

def bandTerm (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) :=
  viewed J (weigh (carry Q J s b) (T Q J s F))

theorem Lives.sub (hf : Lives X F) (hg : Lives X G) : Lives X (F-G) := by
  intro n hn
  simp [hf n hn,hg n hn]

theorem pressure_off (hd : Disjoint X Y) (hn : (n:ℤ) ∈ X) (Q J : ℝ) (s : Finset ℕ)
    (F : ℕ → ℂ) : pressure Q J s Y F n = 0 :=
  ite_eq_right (Set.disjoint_left.mp hd hn)

theorem split_star (V : Rows Q) (J : ℝ) :
    Tstar J V = average V - viewed J V := by
  funext n
  simp only [Tstar,average,viewed,residual_eq,Pi.sub_apply,sum_sub_distrib,mul_sub]

theorem carry_off (hn : n ∈ s) (hb : b n = 0) (J : ℝ) (i : Moduli Q) :
    (carry Q J s b i n : ℂ) = off (num i) J s (toSeq b) n := by
  rw [cast_carry,rows,row_off hn,toSeq,hb]
  simp

theorem gradient_at (hn : n ∈ s) (hb : b n = 0) (Q J : ℝ) (F : ℕ → ℂ) :
    gradient Q J s b F n = jointTerm Q J s b F n - bandTerm Q J s b F n := by
  rw [gradient,split_star,Pi.sub_apply,sub_right_comm]
  unfold bandTerm
  congr 1
  simp only [average,weigh,smooth,lifted,Complex.ofReal_div,Complex.ofReal_sum,
    carry_off hn hb,jointTerm,GridRows.L,T,rows,mul_sub,sum_sub_distrib]
  rw [← sum_mul]
  ring

theorem Minimum.equation (hm : Minimum N Q J s A X Y F) (h : Scales N J Q)
    (ha : Lives X A) (hn : n ∈ s) :
    (A-F) n = mask X (gradient Q J s (pressure Q J s Y F) F) n := by
  let R := gradient Q J s (pressure Q J s Y F) F
  let G := (A-F) - mask X R
  have hg : Lives X G := (ha.sub hm.lives).sub (mask_lives X R)
  have he : (dot N s G G).re = 0 := by
    change (dot N s G ((A-F)-mask X R)).re = 0
    rw [dot_sub,mask_dot hg,Complex.sub_re,hm.stationary h hg,sub_self]
  rw [dot_self,Complex.ofReal_re,power] at he
  have hm0 : mass s G = 0 :=
    (div_eq_zero_iff.mp he).resolve_right (zero_lt_one.trans_le h.large).ne'
  have hv := in_ball (F := G) hn le_rfl
  rw [hm0,sqrt_zero] at hv
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hv)

theorem Minimum.formula (hm : Minimum N Q J s A X Y F) (h : Scales N J Q)
    (ha : Lives X A) (hd : Disjoint X Y) (hn : n ∈ s) :
    let b := pressure Q J s Y F
    (A-F) n = mask X (jointTerm Q J s b F - bandTerm Q J s b F) n := by
  rw [hm.equation h ha hn]
  by_cases hx : (n:ℤ) ∈ X
  · simp only [mask,ite_eq_left hx,gradient_at hn (pressure_off hd hx ..),Pi.sub_apply]
  · simp only [mask,ite_eq_right hx]

end Variation

end
end
end Sampling
