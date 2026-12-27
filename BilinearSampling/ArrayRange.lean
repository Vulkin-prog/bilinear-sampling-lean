module

public import BilinearSampling.ProjectedSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Size assumptions, Spectrum.density and coefficient budget for the sampled array -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace GridRows

open Shift Spectrum

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

structure Range (N J Q M : ℝ) : Prop extends Scales N J Q where
  two : 2 ≤ N
  sq : J^2 ≤ N
  sample_lo : J ≤ M
  sample_hi : M ≤ Q

namespace Range

variable (h : Range N J Q M)
include h

theorem np : 0 < N := zero_lt_one.trans_le h.large

theorem jp : 0 < J := zero_lt_one.trans_le h.j

theorem qp : 0 < Q := zero_lt_one.trans_le h.q

theorem mp : 0 < M := h.jp.trans_le h.sample_lo

theorem size (i : Moduli Q) : N ≤ (num i:ℝ)*J := by
  rw [← h.eq]
  exact mul_le_mul_of_nonneg_right (num_range h.qp.le i).1.le h.jp.le

theorem cap (i : Moduli Q) : (num i:ℝ) ≤ 2*N :=
  (num_range h.qp.le i).2.trans (by linarith [h.qn])

theorem four : 2*N ≤ N^4 := by
  have he := pow_le_pow_right₀ h.large (by decide : 2 ≤ 4)
  exact (by nlinarith [h.two] : 2*N ≤ N^2).trans he

theorem price (i : Moduli Q) : strength (num i) ≤ 2 * overhead N^2 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (tau_le ((h.cap i).trans h.four)) 2) (by norm_num)

theorem inj (i : Moduli Q) (a : (ZMod (num i))ˣ) :
    Set.InjOn (target a) (observed M (2*M) (num i) : Set ℕ) := by
  intro m hm n hn he
  have hp := target_separates M a _ (dvd_refl _) m hm n hn (by simp [he])
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub m n (num i)).mp (by simpa using hp)
  have ex (r : ℕ) (hr : r ∈ observed M (2*M) (num i)) : M < r ∧ (r:ℝ) ≤ 2*M :=
    (mem_segment h.mp.le (by linarith [h.mp])).mp (mem_filter.mp hr).1
  have hb : |(n:ℝ)-m| < num i := by
    have := (num_range h.qp.le i).1
    rw [abs_lt]
    constructor <;> linarith [(ex m hm).1,(ex m hm).2,(ex n hn).1,(ex n hn).2,h.sample_hi]
  have hl : ((n:ℤ)-m).natAbs < (num i:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have : |(n:ℤ)-m| < (num i:ℤ) := by exact_mod_cast hb
    rw [abs_lt] at this
    omega
  exact Nat.cast_injective (R := ℤ) (sub_eq_zero.mp
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hl)).symm

theorem density_le (i : Moduli Q) (a : (ZMod (num i))ˣ) (y : ZMod (num i)) :
    0 ≤ Spectrum.density M Q a y ∧ Spectrum.density M Q a y ≤ Q/M := by
  have hq := h.qp
  have hm := h.mp
  rw [Spectrum.density, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine ⟨by positivity, mul_le_of_le_one_right (by positivity) ?_⟩
  have ht := h.inj i a
  exact_mod_cast (Finset.card_le_one.mpr (fun x hx z hz =>
    ht (mem_filter.mp hx).1 (mem_filter.mp hz).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)) :
    ((observed M (2*M) (num i)).filter (fun m => target a m = y)).card ≤ 1)

end Range

def mu (M : ℝ) (a : Choices Q) (V : Rows Q) : Rows Q := fun i => weighted M Q (a i) (V i)

theorem density_identity (M : ℝ) (a : Choices Q) (V : Rows Q) :
    sample M a V = (∑ i, ∑ y, Spectrum.density M Q (a i) y * ‖V i y‖^2) / Q^2 := by
  conv_rhs => enter [1,2,i]; rw [Spectrum.density_sum M Q (a i) (fun y => ‖V i y‖^2)]
  simp only [sample,samplePower,← mul_sum,← sum_div,target]
  by_cases h : Q = 0
  · simp [h]
  field_simp

end GridRows

end
end
end Sampling
