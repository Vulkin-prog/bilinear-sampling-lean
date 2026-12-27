module

public import BilinearSampling.MiddleBand
public import BilinearSampling.DivisorMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithms and divisor weights at the ambient scale -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


structure Large (N : ℝ) : Prop where
  two : 2 ≤ N
  log : 3 ≤ Real.log N

theorem large_atTop : ∀ᶠ N in atTop, Large N := by
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 3)] with N h h' using ⟨h,h'⟩

namespace Large
variable (h : Large N)
include h

theorem one : 1 ≤ N := by linarith [h.two]
theorem pos : 0 < N := zero_lt_one.trans_le h.one
theorem lo : 1 ≤ Real.log N := by linarith [h.log]
theorem lp : 0 < Real.log N := zero_lt_one.trans_le h.lo

theorem log_two : Real.log (2*N) ≤ 2*Real.log N := by
  rw [Real.log_mul (by norm_num) h.pos.ne']
  linarith [h.log,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_sq : Real.log (2*N) ≤ Real.log N ^ 2 := h.log_two.trans (by nlinarith [h.log])

theorem one_log : 1 ≤ Real.log (2*N) :=
  h.lo.trans (Real.log_le_log h.pos (by linarith [h.pos]))

theorem cap : 2*N ≤ N^4 :=
  (show 2*N ≤ N^2 by nlinarith [h.two]).trans (pow_le_pow_right₀ h.one (by decide))

theorem log_tax : Real.log (2*N) ≤ overhead N := by
  have hc := log_le_log (by linarith [h.pos] : 0 < 2*N) (h.cap.trans (le_max_right 1 _))
  have hl := log_nonneg (le_max_left 1 (N^4))
  unfold overhead
  linarith [Nat.cast_nonneg (α := ℝ) ((range (⌊N^4⌋₊+1)).sup (fun q => q.divisors.card))]

theorem tau {n : ℕ} (hn : (n:ℝ) ≤ 2*N) : (n.divisors.card:ℝ) ≤ overhead N :=
  tau_le (hn.trans h.cap)

theorem moment (hq : 0 < Q) (hc : Q ≤ N) (k : ℕ) :
    ∑ i : Moduli Q, ((num i).divisors.card:ℝ)^k ≤ Q*(Real.log N)^(1+2*2^k:ℕ) := by
  rw [over_moduli Q (fun q => (q.divisors.card:ℝ)^k)]
  refine le_trans (b := ∑ q ∈ Ioc 0 ⌊2*Q⌋₊, (q.divisors.card:ℝ)^k)
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) le_rfl)
      (fun _ _ _ => by positivity)) ?_
  refine (Moments.truncated (by positivity) h.two h.lo (by linarith : 2*Q ≤ 2*N) k).trans ?_
  have hl := h.log
  have hp := h.lp
  rw [pow_add,pow_one,pow_mul,← mul_assoc,mul_comm Q]
  exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
    (by positivity) (by positivity)

end Large

theorem divisor_pos {n : ℕ} (hn : 0 < n) : 1 ≤ (n.divisors.card:ℝ) := by
  exact_mod_cast show 1 ≤ n.divisors.card from
    card_pos.mpr ⟨n,Nat.mem_divisors_self n hn.ne'⟩

def DivisorBound (K : ℕ) (N : ℝ) (A : ℕ → ℂ) : Prop :=
  ∀ n ∈ box N, ‖A n‖ ≤ (n.divisors.card:ℝ)^K * (log (2*N))^K

def energyCost (K : ℕ) : ℕ := 1+2*2^(2*K)+4*K

end Reduction

namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


theorem real_bound (h : Large N) (c : ℝ)
    (ha : ∀ n ∈ box N, ‖A n‖ ≤ (n.divisors.card:ℝ)^c * (log (2*N))^c) :
    DivisorBound ⌈c⌉₊ N A := by
  intro n hn
  have hp := divisor_pos (segment_pos (show n ∈ segment N (2*N) from hn))
  refine (ha n hn).trans ?_
  rw [← Real.rpow_natCast (n.divisors.card:ℝ) ⌈c⌉₊,← Real.rpow_natCast (log (2*N)) ⌈c⌉₊]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hp (Nat.le_ceil c))
    (rpow_le_rpow_of_exponent_le h.one_log (Nat.le_ceil c))
    (rpow_nonneg (by linarith [h.one_log]) _) (by positivity)

theorem DivisorBound.uniform (ha : DivisorBound K N A) (h : Large N) :
    ∀ n ∈ box N, ‖A n‖ ≤ overhead N^(2*K) := by
  intro n hn
  have hb := h.tau ((FreeNumerator.mem_box h.pos.le).mp hn).2
  rw [two_mul,pow_add]
  exact (ha n hn).trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _)
    (pow_le_pow_left₀ (zero_le_one.trans h.one_log) h.log_tax _)
    (pow_nonneg (zero_le_one.trans h.one_log) _) (pow_nonneg (overhead_pos N).le _))

theorem DivisorBound.energy (ha : DivisorBound K N A) (h : Large N) :
    power N (box N) A ≤ log N ^ (energyCost K) := by
  have hh := h.moment h.pos le_rfl (2*K)
  rw [over_moduli N (fun q => (q.divisors.card:ℝ)^(2*K))] at hh
  have hp := h.pos
  have hl := h.lp
  rw [power,div_le_iff₀ hp]
  calc
    _ ≤ ∑ n ∈ box N, (n.divisors.card:ℝ)^(2*K) * (log N)^(4*K) := by
      refine sum_le_sum fun n hn => (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2).trans ?_
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm K 2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [show 4*K = 2*(2*K) by omega,pow_mul (log N)]
      exact pow_le_pow_left₀ (zero_le_one.trans h.one_log) h.log_sq _
    _ ≤ _ := by
      rw [← sum_mul,energyCost,pow_add (log N) _ (4*K)]
      exact (mul_le_mul_of_nonneg_right hh (pow_nonneg hl.le _)).trans_eq (by ring)

end Reduction

end
end
end Sampling
