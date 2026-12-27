module

public import BilinearSampling.Punctured
public import BilinearSampling.ArrayBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages of punctured row operators -/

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

def off (q : ℕ) (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) :=
  (J:ℂ)⁻¹ * ∑ l ∈ near q s n, A l

def L (q : ℕ) [NeZero q] (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) :=
  Spectrum.residual J (row q J s A) n - A n / J

def spread (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) :=
  (∑ i : Moduli Q, ‖L (num i) J s A n‖^2) / Q

theorem row_off (hn : n ∈ s) (q : ℕ) (J : ℝ) (A : ℕ → ℂ) :
    row q J s A n = off q J s A n + A n/J := by
  have he : n ∈ fibre s (n:ZMod q) := mem_filter.mpr ⟨hn,rfl⟩
  rw [row,off,near,div_eq_inv_mul,← mul_add,sum_erase_add _ _ he]
  rfl

theorem L_eq (hn : n ∈ s) (q : ℕ) [NeZero q] (J : ℝ) (A : ℕ → ℂ) :
    L q J s A n = off q J s A n - proj J (row q J s A) n := by
  rw [L,residual_eq,Pi.sub_apply,row_off hn]
  ring

theorem off_lone (h : Scales N J Q) (hs : Span N s) (hn : n ∈ s) (A : ℕ → ℂ) :
    (∑ i : Moduli Q, ‖off (num i) J s A n‖) / Q ≤
      overhead N * ((∑ l ∈ s, ‖A l‖) / N) := by
  have hq := zero_lt_one.trans_le h.q
  have hj := zero_lt_one.trans_le h.j
  rw [over_moduli Q (fun q => ‖off q J s A n‖)]
  simp only [off,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hj.le,← mul_sum]
  have he := (sum_le_sum (s := segment Q (2*Q))
    (fun q _ => norm_sum_le (near q s n) A)).trans (hs.others h.large hn Q
      (fun l => ‖A l‖) (fun _ _ => norm_nonneg _))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (inv_nonneg.mpr hj.le)) hq.le).trans_eq (by rw [← h.eq];ring)

theorem off_point (h : Scales N J Q) (hs : Span N s) (i : Moduli Q) (n : ℕ)
    (A : ℕ → ℂ) :
    ‖off (num i) J s A n‖^2 ≤ 2/J * mass (near (num i) s n) A := by
  have hj := zero_lt_one.trans_le h.j
  have hq := zero_lt_one.trans_le h.q
  have hi : N ≤ (num i:ℝ) * J := h.eq ▸ mul_le_mul_of_nonneg_right
    (num_range hq.le i).1.le hj.le
  have he := (Nat.cast_le.mpr (card_le_card (erase_subset n (fibre s (n:ZMod (num i)))))).trans
    (span_count hs (zero_le_one.trans h.large) h.j hi (n:ZMod (num i)))
  rw [off,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hj.le,mul_pow]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_sq _ _).trans
    (mul_le_mul_of_nonneg_right he (mass_nn _ _))) (sq_nonneg _)).trans_eq (by
      unfold near mass
      field_simp)

theorem off_mean (h : Scales N J Q) (hs : Span N s) (hn : n ∈ s) (A : ℕ → ℂ) :
    (∑ i : Moduli Q, ‖off (num i) J s A n‖^2) / Q ≤ 2 * overhead N * power N s A := by
  have hj := zero_lt_one.trans_le h.j
  have hq := zero_lt_one.trans_le h.q
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => off_point h hs i n A)) hq.le).trans ?_
  rw [← mul_sum,over_moduli Q (fun q => mass (near q s n) A)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hs.others h.large hn Q (fun l => ‖A l‖^2) (fun _ _ => sq_nonneg _))
    (by positivity)) hq.le).trans_eq (by unfold power mass;rw [← h.eq];ring)

end GridRows

end
end
end Sampling
