module

public import BilinearSampling.OtherPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean square at one fixed argument of the low-frequency projection -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable [NeZero q] {V W : ZMod q → ℂ}

theorem slice_wave (s : Finset ℕ) (A : ℕ → ℂ) (d x : ℕ) :
    ‖∑ v ∈ units d, hat s A ((v:ℝ)/d) * phase (x*((v:ℝ)/d))‖^2 ≤ d * slice s A d := by
  refine (norm_sum_sq _ _).trans ?_
  simp only [norm_mul,PrimeVariance.phase_norm,mul_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (unit_card _)) (slice_nn _ _ _)

def contribution (s : Finset ℕ) (A : ℕ → ℂ) (q : ℕ) (J : ℝ) :=
  ∑ d ∈ low q J, (d:ℝ) * slice s A d

theorem contribution_nn (s : Finset ℕ) (A : ℕ → ℂ) (q : ℕ) (J : ℝ) :
    0 ≤ contribution s A q J :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (slice_nn _ _ _)

theorem low_point (hj : 0 < J) (hn : 0 < N) (hq : N ≤ (q:ℝ)*J)
    (ht : (q.divisors.card:ℝ) ≤ C) (s : Finset ℕ) (A : ℕ → ℂ) (x : ZMod q) :
    ‖proj J (row q J s A) x‖^2 ≤ C / N^2 * contribution s A q J := by
  have hc := (Nat.cast_nonneg _).trans ht
  have hw : ‖wave (low q J) (hat s A) x.val‖^2 ≤ C * contribution s A q J := by
    refine (norm_sum_sq _ _).trans ?_
    exact mul_le_mul ((Nat.cast_le.mpr (card_le_card (low_sub ..))).trans ht)
      (sum_le_sum (fun d _ => slice_wave s A d x.val)) (by positivity) hc
  rw [proj,band_transform (low_sub ..),norm_mul,norm_inv,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hj.le,Complex.norm_natCast,mul_pow,inv_pow,inv_mul_eq_div]
  rw [show C/N^2 * contribution s A q J = C * contribution s A q J / N^2 by ring]
  exact (div_le_div_of_nonneg_right hw (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hc (contribution_nn ..)) (by positivity)
      (pow_le_pow_left₀ hn.le (by linarith) 2))

theorem pay_divisor (hq : 0 ≤ Q) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (∑ _q ∈ segment Q (2*Q) with d ∣ _q, (d:ℝ)*x) ≤ 2*Q*x := by
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (multiple_mean hq (by positivity) hd)
    (by positivity)).trans_eq (by field_simp)

theorem contribution_sum (hq : 0 ≤ Q) (hj : 0 ≤ J) (s : Finset ℕ) (A : ℕ → ℂ) :
    (∑ q ∈ segment Q (2*Q), contribution s A q J) ≤
      2*Q * ∑ d ∈ upto J, slice s A d := by
  have he (q : ℕ) (hx : q ∈ segment Q (2*Q)) :
      low q J = (upto J).filter (fun d => d ∣ q) := by
    ext d
    have hu := segment_pos hx
    rw [low,mem_filter,mem_filter,mem_upto hj]
    exact ⟨fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,(Nat.mem_divisors.mp h.1).1⟩,
      fun h => ⟨Nat.mem_divisors.mpr ⟨h.2,hu.ne'⟩,h.1.2⟩⟩
  have ht (q : ℕ) (hx : q ∈ segment Q (2*Q)) :
      contribution s A q J =
      ∑ d ∈ upto J, if d ∣ q then (d:ℝ)*slice s A d else 0 := by
    rw [contribution,he q hx,sum_filter]
  rw [sum_congr rfl ht,sum_comm,mul_sum]
  exact sum_le_sum fun d hd => by
    rw [← sum_filter]
    exact pay_divisor hq (upto_pos hd) (slice_nn _ _ _)

end Spectrum

end
end
end Sampling
