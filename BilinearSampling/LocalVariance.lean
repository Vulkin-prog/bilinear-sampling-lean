module

public import BilinearSampling.TrialClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted local second moment off the supporting colour -/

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

include h hs hl hf hi hq hh hn

include hb in
theorem local_unit :
    mean N s (fun n => b n * field (T Q J s F) n) ≤
      Λ^80 * (mean N s b/J + 1/J^20) := by
  have hp := hl.pos
  have hj := h.jp
  have hc := hb.tested_value h hs hf.lives
  have hd := mean_nonneg h.np.le (s := s) (b := fun n => b n * field (T Q J s F) n)
    (fun n hn' => mul_nonneg (hb.nn n hn') (field_nn h.qp.le _ _))
  exact trial_absorb hl h.j (hb.mass_nn h) hd (power_nn h.np.le s F) hf.energy
    (hc.trans (add_le_add (Complex.re_le_norm _) le_rfl))
    (hb.tested_power h hs hf.lives (by positivity) (fun n _ => hf.uniform h hl n))
    (hf.trial_test h hs hl hi hq hh hn hb)

theorem local_weight (hc : 0 ≤ C) (hb₀ : ∀ n ∈ s, 0 ≤ b n)
    (hb₁ : ∀ n ∈ s, b n ≤ C) (hz : ∀ n ∈ s, (n:ℤ) ∈ Y → b n = 0) :
    mean N s (fun n => b n * field (T Q J s F) n) ≤
      Λ^80 * (mean N s b/J + C/J^20) := by
  rcases hc.eq_or_lt with hc|hc
  · subst C
    have hu : ∀ n ∈ s, b n = 0 := fun n h => le_antisymm (hb₁ n h) (hb₀ n h)
    have h1 := sum_eq_zero hu
    have h2 : (∑ n ∈ s, b n * field (T Q J s F) n) = 0 :=
      sum_eq_zero fun n hn' => by rw [hu n hn',zero_mul]
    simp [mean,h1,h2]
  let v := fun n => b n / C
  have hv : Mixed.Trial s Y v := ⟨fun n h => div_nonneg (hb₀ n h) hc.le,fun n h =>
    div_le_one_of_le₀ (hb₁ n h) hc.le,fun n h hy => by rw [show v n = b n/C by rfl,hz n h hy,zero_div]⟩
  have ht := mul_le_mul_of_nonneg_left (hf.local_unit h hs hl hi hq hh hn hv) hc.le
  rw [← mean_mul,mul_left_comm C (Λ^80),mul_add,mul_one_div,← mul_div_assoc,← mean_mul] at ht
  have hC (n : ℕ) : C*v n = b n := by unfold v; field_simp
  simp only [← mul_assoc,hC] at ht
  exact ht

end Part
end Three

open GridRows Spectrum Variation Three Expansion

/-- Lemma 10.2. Only the values of g in the given interval are needed. -/
theorem lemma_10_2 {N J Q M Λ ρ C : ℝ} {F g : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {Y : Set ℤ} (h : GridRows.Range N J Q M) (hs : Span N s)
    (hi : Interval s) (hl : Height N Λ) (hn : 10 ≤ N) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hf : Part N J Q M Λ ρ s u Y F) (hg : ∀ n ∈ s, ‖g n‖ ≤ C)
    (hz : ∀ n ∈ s, (n:ℤ) ∈ Y → g n = 0) :
    mean N s (fun n => ‖g n‖^2 * field (T Q J s F) n) ≤
      Λ^80 * (power N s g/J + C^2/J^20) := by
  refine hf.local_weight (b := square g) h hs hl hi hq hh hn (sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun n hn' => pow_le_pow_left₀ (norm_nonneg _) (hg n hn') 2)
    (fun n hn' hY => ?_)
  simp [square,hz n hn' hY]

end
end
end Sampling
