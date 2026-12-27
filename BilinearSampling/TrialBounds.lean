module

public import BilinearSampling.PartEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The trial weight and the two terms in its first variation -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

namespace Part

include h hs hl hf hb

omit hl in
theorem field_bound :
    mean N s (fun n => b n * field (T Q J s F) n) ≤ 176*Λ^6 := by
  let V := T Q J s F
  have he : mean N s (fun n => b n * field V n) ≤ mean N s (field V) :=
    mean_le h.np.le (fun n hn => mul_le_of_le_one_left (field_nn h.qp.le _ _) (hb.one n hn))
  have ht : mean N s (field V) ≤ 2*raw V :=
    Mixed.total_lifted (w := fun i y => ‖V i y‖^2) h hs (fun _ _ => sq_nonneg _)
  have hc : 88/J ≤ 88 := div_le_self (by norm_num) h.j
  have hp := (GridRows.global h.toScales hs F).trans
    (mul_le_mul hc hf.energy (power_nn h.np.le s F) (by norm_num))
  change raw V ≤ _ at hp
  exact he.trans (ht.trans (by linarith))

theorem trial_size : Variation.size (weigh (carry Q J s b) (T Q J s F)) ≤ Λ^4 := by
  have hp := hl.pos
  have h1 := size_product h.toScales hb.nn (T Q J s F)
  rw [← measure_field h.toScales] at h1
  have hn := mean_nonneg h.np.le (s := s) (b := fun n => b n*field (T Q J s F) n)
    (fun n hn => mul_nonneg (hb.nn n hn) (field_nn h.qp.le _ _))
  have hb' : 2*mean N s b ≤ 4 := by linarith [hb.mass_le h hs]
  refine le_of_sq_le_sq (h1.trans ((mul_le_mul hb' (hf.field_bound h hs hb) hn
    (by norm_num)).trans ?_)) (by positivity)
  have he : (704:ℝ)*Λ^6 ≤ Λ^8 := (hl.pay (by norm_num) 6).trans (hl.asc (by decide))
  linarith

theorem trial_energy :
    √(power N s (Mixed.test J s Y (carry Q J s b) F)) ≤ Λ^6 := by
  have hp := hl.pos
  have hj := h.jp
  have ho := overhead_pos N
  have h1 := hb.tested_power h hs hf.lives (by positivity) (fun n _ => hf.uniform h hl n)
  have h2 := hb.mass_le h hs
  have h3 := hb.mass_nn h
  have h4 : mean N s b*power N s F/J^2 ≤ 2*Λ^6 :=
    (div_le_self (mul_nonneg h3 (power_nn h.np.le _ _)) (one_le_pow₀ h.j)).trans
      (mul_le_mul h2 hf.energy (power_nn h.np.le _ _) (by norm_num))
  refine sqrt_le_iff.mpr ⟨by positivity,h1.trans ?_⟩
  have h5 := (add_le_add (hf.field_bound h hs hb) h4)
  have hn := mean_nonneg h.np.le (s := s) (b := fun n => b n*field (T Q J s F) n)
    (fun n hn => mul_nonneg (hb.nn n hn) (field_nn h.qp.le _ _))
  have hr := power_nn h.np.le s F
  calc
    _ ≤ 264 * Λ^2 * 2 * (176*Λ^6 + 2*Λ^6) := by
      exact mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (hl.oh 2) (by norm_num : (0:ℝ) ≤ 264)) h2 h3 (by positivity))
        h5 (add_nonneg hn (by positivity)) (by positivity)
    _ = 93984*Λ^8 := by ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact (hl.pay (by norm_num) 8).trans (hl.asc (by decide))

end Part
end Three

end
end
end Sampling
