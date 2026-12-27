module

public import BilinearSampling.Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The penalty multiplier and its saturated exceptional set -/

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

structure Data (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Prop where
  energy : power N s A ≤ 32
  sup : ∀ n ∈ s, ‖A n‖ ≤ 4

def bad (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) : Finset ℕ :=
  s.filter (fun n => (n:ℤ) ∈ Y ∧ 2/J < corrected Q J s F n)

theorem pressure_eq (hj : 0 < J) (hn : n ∈ bad Q J s Y F) :
    pressure Q J s Y F n = J^7 := by
  obtain ⟨_,hy,he⟩ := mem_filter.mp hn
  rw [pressure,ite_eq_left hy,(saturated hj he.le).2,mul_one]

theorem spread_nn (hq : 0 ≤ Q) (J : ℝ) (s : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    0 ≤ spread Q J s F n := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hq

theorem weighted_spread (hf : Lives X F) (hd : Disjoint X Y) (Q J : ℝ) (s : Finset ℕ) :
    ∀ n, pressure Q J s Y F n * spread Q J s F n =
        pressure Q J s Y F n * field (T Q J s F) n := by
  intro n
  by_cases hx : (n:ℤ) ∈ X
  · rw [pressure_off hd hx,zero_mul,zero_mul]
  · rw [field_spread (hf n hx)]

namespace Minimum

variable (hm : Minimum N Q J s A X Y F) (h : GridRows.Range N J Q M) (ha : Data N s A)
include hm h ha

theorem small :
    mean N s (pressure Q J s Y F) ≤ 64*J := by
  refine (hm.total h.toScales).trans ?_
  nlinarith [h.jp,ha.energy]

theorem pressure_power :
    power N s (toSeq (pressure Q J s Y F)) ≤ 64*J^8 := by
  let b := pressure Q J s Y F
  have he := mean_le h.np.le (s := s) (b := square (toSeq b)) (c := fun n => J^7*b n)
    (fun n _ => by
      have hh := pressure_bound h.jp Q s Y F n
      simp only [square,toSeq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [sq]
      exact mul_le_mul_of_nonneg_right hh.2 hh.1)
  rw [mean_square,mean_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (hm.small h ha)
    (pow_nonneg h.jp.le 7)).trans_eq (by ring))

theorem diagonal (hs : Span N s) (hn : n ∈ s) (hx : (n:ℤ) ∉ X) :
    spread Q J s F n ≤ corrected Q J s F n + 128*overhead N/J := by
  have hf := hm.lives n hx
  have he := smooth_off h.toScales hs (b := square F) (fun _ _ => sq_nonneg _) hn
    (by simp [square,hf])
  rw [mean_square] at he
  have hp := (hm.energy h.np.le h.jp).trans (mul_le_mul_of_nonneg_left ha.energy (by norm_num))
  have hu := div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hp
    (overhead_pos N).le)) h.jp.le
  rw [corrected_eq,field_spread hf]
  rw [show overhead N * ((4:ℝ) * 32) = 128*overhead N by ring] at hu
  linarith

theorem force (hs : Span N s) (hd : Disjoint X Y) :
    mean N s (fun n => pressure Q J s Y F n * spread Q J s F n) ≤ 16384*overhead N := by
  let b := pressure Q J s Y F
  let C := 128*overhead N/J
  have hc : 0 ≤ C := div_nonneg (mul_nonneg (by norm_num) (overhead_pos N).le) h.jp.le
  have he := mean_le h.np.le (s := s) (b := fun n => b n * spread Q J s F n)
    (c := fun n => b n * corrected Q J s F n + C*b n) (fun n hn => by
      by_cases hx : (n:ℤ) ∈ X
      · simp [b,pressure_off hd hx]
      · rw [mul_comm C,← mul_add]
        exact mul_le_mul_of_nonneg_left (hm.diagonal h ha hs hn hx) (pressure_bound h.jp Q s Y F n).1)
  rw [mean_add,mean_mul N s C] at he
  have hw := (hm.work h.toScales).trans (mul_le_mul_of_nonneg_left ha.energy (by norm_num))
  refine he.trans ((add_le_add hw (mul_le_mul_of_nonneg_left (hm.small h ha) hc)).trans ?_)
  rw [show C * (64 * J) = 8192*overhead N by unfold C; have := h.jp; field_simp; ring]
  linarith [overhead_one N]

theorem amount_bound (hs : Span N s) (hd : Disjoint X Y) :
    amount (carry Q J s (pressure Q J s Y F)) (T Q J s F) ≤ 16384*overhead N := by
  rw [← measure_field h.toScales]
  exact (mean_congr N (fun n _ => (weighted_spread hm.lives hd Q J s n).symm)).trans_le
    (hm.force h ha hs hd)

end Minimum

end Variation

namespace Variation

open Shift Spectrum GridRows Sampling.Dual

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

theorem saturated_sum (hn : 0 ≤ N) (hj : 0 < J) (Q : ℝ) (s : Finset ℕ) (Y : Set ℤ)
    (F : ℕ → ℂ) (hb : ∀ n ∈ s, 0 ≤ b n) :
    J^7 * mean N (bad Q J s Y F) b ≤ mean N s (fun n => pressure Q J s Y F n * b n) := by
  rw [← mean_mul]
  have hs : bad Q J s Y F ⊆ s := filter_subset ..
  refine le_trans (mean_congr N (c := fun n => pressure Q J s Y F n*b n)
    (fun n h => by rw [pressure_eq hj h])).le ?_
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs (fun n h _ =>
    mul_nonneg (pressure_bound hj Q s Y F n).1 (hb n h))) hn

namespace Minimum
variable (hm : Minimum N Q J s A X Y F) (h : GridRows.Range N J Q M) (ha : Data N s A)
include hm h ha

theorem bad_mass :
    ((bad Q J s Y F).card:ℝ) / N ≤ 64 / J^6 := by
  have hh := saturated_sum h.np.le h.jp Q s Y F (b := fun _ => 1) (fun _ _ => zero_le_one)
  have he : J^7 * (((bad Q J s Y F).card:ℝ) / N) ≤ 64 * J := by
    refine le_trans ?_ (hm.small h ha)
    simpa [mean] using hh
  have hj := h.jp
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_iff_left₀ hj).mp (by linarith))

theorem bad_spread (hs : Span N s) (hd : Disjoint X Y) :
    mean N (bad Q J s Y F) (spread Q J s F) ≤ 16384*overhead N / J^7 := by
  rw [le_div_iff₀ (pow_pos h.jp 7),mul_comm]
  exact (saturated_sum h.np.le h.jp Q s Y F
    (fun n _ => spread_nn h.qp.le J s F n)).trans (hm.force h ha hs hd)

theorem good_spread (hs : Span N s) (hd : Disjoint X Y) (hn : n ∈ s)
    (hy : (n:ℤ) ∈ Y) (he : n ∉ bad Q J s Y F) :
    spread Q J s F n ≤ 130 * overhead N / J := by
  have ht : corrected Q J s F n ≤ 2/J :=
    le_of_not_gt fun hh => he (mem_filter.mpr ⟨hn,hy,hh⟩)
  have hx := Set.disjoint_right.mp hd hy
  refine (hm.diagonal h ha hs hn hx).trans ?_
  refine (add_le_add_left ht _).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [overhead_one N]) h.jp.le

end Minimum
end Variation

end
end
end Sampling
