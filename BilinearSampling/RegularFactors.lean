module

public import BilinearSampling.MultiplyBundles
public import BilinearSampling.ScaleBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expansion costs of the minimizer and its multiplier -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Regularization

open Shift GridRows Spectrum Variation Expansion

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G A B : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
  {u : Choices Q}

def firstPrice (N : ℝ) := 8192*overhead N^2

theorem firstPrice_lb (N : ℝ) : 12 ≤ firstPrice N := by
  unfold firstPrice
  nlinarith [overhead_one N]

theorem firstPrice_pos (N : ℝ) : 0 < firstPrice N := by linarith [firstPrice_lb N]

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)

include h hr ha

theorem energy_root : √(power N s F) ≤ 12 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by norm_num,(hr.minimum.energy h.np.le h.jp).trans (by linarith [ha.energy])⟩

theorem gap_root : √(power N s (A-F)) ≤ 6 := by
  rw [power_flip]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,(hr.minimum.dist h.np.le h.jp).trans (by linarith [ha.energy])⟩

include hs in
theorem pressure_bundle :
    Bundle N J Q s (J^3) 1 1 (other Q J s (toSeq (pressure Q J s Y F))) (11*(8*J^4)) := by
  have hj := h.jp
  refine other_bundle h hs (by positivity) (moving_ext h.np.le (by positivity) ?_ ?_)
  · intro n _
    have hh := pressure_bound hj Q s Y F n
    rw [toSeq,Complex.norm_real,Real.norm_of_nonneg hh.1]
    exact hh.2.trans (by nlinarith [pow_nonneg hj.le 7])
  · refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact (hr.minimum.pressure_power h ha).trans_eq (by ring)

include hs hx hd

theorem first_bundle :
    Bundle N J Q s (J^4) 1 J (centered Q J s F) (17*firstPrice N) := by
  refine centered_bundle h hs (firstPrice_pos N) h.jp (by positivity)
    (fun n hn => hr.minimum.sup h ha hs hd hx hn) ?_ ?_
  · rw [mul_one]
    exact (energy_root h hr ha).trans (firstPrice_lb N)
  · rw [mul_one]

theorem joint_visible :
    Visible N J Q (.fixed 0) s (jointTerm Q J s (pressure Q J s Y F) F)
      (2^24 * overhead N^2 * J^8) := by
  have hj := h.jp
  have ht := overhead_pos N
  have he := pair_cost h.toScales (pressure_bundle h hs hr ha) (first_bundle h hs hr ha hx hd)
    zero_lt_one hj le_rfl le_rfl le_rfl (le_self_pow₀ h.j (by decide : 4 ≠ 0))
  refine he.extend (fun _ _ => rfl) ?_
  unfold firstPrice
  linarith [mul_nonneg (sq_nonneg (overhead N)) (pow_nonneg hj.le 8)]

omit hx in
theorem band_visible :
    Visible N J Q (.fixed 0) s (bandTerm Q J s (pressure Q J s Y F) F)
      (2048 * overhead N^2 * J^8) := by
  have hj := h.jp
  have ht := overhead_pos N
  refine (viewed_visible h (.fixed 0) s _).extend (fun _ _ => rfl) ?_
  refine (mul_le_mul_of_nonneg_left (hr.minimum.product_bound h ha hs hd)
    (by positivity : 0 ≤ overhead N*J)).trans ?_
  have he : √J ≤ J := Real.sqrt_le_iff.mpr ⟨hj.le,le_self_pow₀ h.j (by decide)⟩
  have hh : J * √J ≤ J^8 := (mul_le_mul_of_nonneg_left he hj.le).trans
    (by rw [← sq];exact pow_le_pow_right₀ h.j (by decide))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (by positivity))

end Regularization

namespace Regularization

open Shift GridRows Spectrum Variation Expansion

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G A B : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
  {u : Choices Q}

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
  (hc : Colour.Simple N X)

include h hs hr ha hx hd hc

theorem gap_visible :
    Visible N J Q (.fixed 0) s (A-F) (2^31*overhead N^3*J^8) := by
  have he := ((joint_visible h hs hr ha hx hd).sub (band_visible h hs hr ha hd)).colour hc
  refine he.extend (fun n hn => (hr.minimum.formula h.toScales hx hd hn).symm) ?_
  have hj := h.jp
  have ht := overhead_pos N
  refine (mul_le_mul_of_nonneg_right (colour_price h.large) (by positivity)).trans ?_
  linarith [mul_nonneg (pow_nonneg ht.le 3) (pow_nonneg hj.le 8)]

omit hs hx hd hc in
theorem gap_cost (hl : Height N Λ) :
    11*(2^31*overhead N^3*J^8) + 6*J*√(power N s (A-F)) ≤ Λ^5*J^8 := by
  have ht := overhead_pos N
  have hw := hl.pos
  have hj := h.jp
  have hv := one_le_pow₀ (n := 3) (overhead_one N)
  have he : J ≤ overhead N^3*J^8 := (le_self_pow₀ h.j (by decide : 8 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hv)
  have hb := mul_le_mul_of_nonneg_left (gap_root h hr ha) (show 0 ≤ 6*J by positivity)
  have hl' : (2:ℝ)^35 ≤ Λ^2 :=
    (by norm_num : (2:ℝ)^35 ≤ (2^20)^2).trans (pow_le_pow_left₀ (by norm_num) hl.large _)
  calc
    _ ≤ 2^35*overhead N^3*J^8 := by linarith
    _ ≤ Λ^2*Λ^3*J^8 := by
      have := hl.tax
      gcongr
    _ = _ := by ring

theorem gap_sample (hl : Height N Λ) (hi : Interval s) (hn : 10 ≤ N) (u : Choices Q)
    (hq : J^168 ≤ Q) (hh : Q/M ≤ J^2) :
    GridRows.sample M u (T Q J s (A-F)) ≤ Λ^18/J := by
  have ht := hl.pos
  have hj := h.jp
  refine ((gap_visible h hs hr ha hx hd hc).fixed_sample h hs hi hl hn u 3 8 5 hq
    (gap_cost h hr ha hl)).trans ?_
  have hd' := (hr.minimum.dist h.np.le hj).trans ha.energy
  rw [power_flip N s A]
  have h1 := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 176/J)
  have h2 : Λ^(7+2*5)*(Q/M)/J^3 ≤ Λ^17/J := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (pow_nonneg ht.le _)) (pow_nonneg hj.le _)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hj]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.j (by decide : 3 ≤ 3)) (by positivity))
  refine (add_le_add h1 h2).trans ?_
  rw [div_mul_eq_mul_div,← add_div]
  have hb := le_self_pow₀ hl.one (by decide : 17 ≠ 0)
  exact div_le_div_of_nonneg_right (by
    nlinarith [hl.large,show 0 ≤ (Λ-2)*Λ^17 from mul_nonneg (by linarith [hl.large])
      (by positivity)]) hj.le

end Regularization

end
end
end Sampling
