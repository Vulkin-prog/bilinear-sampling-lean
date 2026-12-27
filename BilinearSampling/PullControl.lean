module

public import BilinearSampling.RowCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the adjoint of the truncated array -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Height
variable {N Λ c : ℝ} {a b k : ℕ}

theorem asc (h : Height N Λ) (he : a ≤ b) : Λ^a ≤ Λ^b :=
  pow_le_pow_right₀ h.one he

theorem oh (h : Height N Λ) (a : ℕ) : overhead N^a ≤ Λ^a :=
  pow_le_pow_left₀ (overhead_pos _).le h.tax a

theorem pay (h : Height N Λ) (hc : c ≤ 2^20) (k : ℕ) : c*Λ^k ≤ Λ^(k+1) :=
  (mul_le_mul_of_nonneg_right (h.pad hc) (pow_nonneg h.pos.le _)).trans_eq (by ring)

theorem constant (h : Height N Λ) (hc : c ≤ 2^20) (a : ℕ) :
    c*overhead N^a ≤ Λ^(a+1) :=
  (mul_le_mul (h.pad hc) (h.oh a) (pow_nonneg (overhead_pos _).le _) h.pos.le).trans_eq (by ring)

end Height

namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

def probe (Q J M Λ : ℝ) (s : Finset ℕ) (u : Choices Q) (Y : Set ℤ) (F : ℕ → ℂ) :=
  pull J M u Y (clip (Λ^3) (T Q J s F))

theorem input_bound (h : GridRows.Range N J Q M) (hs : Span N s)
    (hl : Height N Λ) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) : Bounded (T Q J s A) (Λ^3) :=
  fun i y => (bounded_T h hs zero_le_one ha i y).trans
    (by rw [mul_one];exact hl.constant (by norm_num) 2)

theorem probe_lives (J M Λ : ℝ) (s : Finset ℕ) (u : Choices Q) (Y : Set ℤ)
    (F : ℕ → ℂ) : Lives Y (probe Q J M Λ s u Y F) := pull_lives _ _ _ _ _

theorem probe_sup (h : GridRows.Range N J Q M) (hl : Height N Λ)
    (s : Finset ℕ) (u : Choices Q) (Y : Set ℤ) (F : ℕ → ℂ) (n : ℕ) :
    ‖probe Q J M Λ s u Y F n‖ ≤ Λ^6*(Q/M) := by
  have hp := hl.pos
  have hd := div_pos h.qp h.mp
  refine (pull_sup h u Y (by positivity) (clip_bound (by positivity) (T Q J s F)) n).trans ?_
  exact (mul_le_mul_of_nonneg_right (hl.constant (by norm_num : (4:ℝ) ≤ 2^20) 2)
    (by positivity : 0 ≤ Q/M*Λ^3)).trans_eq (by ring)

theorem probe_rows (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (u : Choices Q) (Y : Set ℤ) (F : ℕ → ℂ) :
    Bounded (T Q J s (probe Q J M Λ s u Y F)) (Λ^9*(Q/M)) := by
  have hp := hl.pos
  have hd := div_pos h.qp h.mp
  intro i y
  refine (bounded_T h hs (by positivity) (fun n _ => probe_sup h hl s u Y F n) i y).trans ?_
  exact (mul_le_mul_of_nonneg_right (hl.constant (by norm_num : (4:ℝ) ≤ 2^20) 2)
    (by positivity : 0 ≤ Λ^6*(Q/M))).trans_eq (by ring)

theorem probe_power (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (u : Choices Q) (Y : Set ℤ) (F : ℕ → ℂ) :
    power N s (probe Q J M Λ s u Y F) ≤ Λ^7*(Q/M)/J := by
  have hp := hl.pos
  have hd := div_pos h.qp h.mp
  have hj := h.jp
  refine (pull_power h hs u Y _).trans ?_
  have hb := SampleBounds.sup h u (clip_bound (pow_nonneg hp.le 3) (T Q J s F))
  calc
    _ ≤ 88/J*(Q/M*(4*(Λ^3)^2)) := by gcongr
    _ = 352*Λ^6*(Q/M)/J := by ring
    _ ≤ _ := by
      have := hl.pay (by norm_num : (352:ℝ) ≤ 2^20) 6
      gcongr

theorem probe_energy (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hh : Q/M ≤ J^2) (u : Choices Q) (Y : Set ℤ) (F : ℕ → ℂ) :
    √(power N s (probe Q J M Λ s u Y F)) ≤ Λ^9*J := by
  have hp := hl.pos
  have hj := h.jp
  refine sqrt_le_iff.mpr ⟨by positivity,(probe_power h hs hl u Y F).trans ?_⟩
  rw [mul_pow,← pow_mul]
  exact (div_le_self (by have := div_pos h.qp h.mp; positivity) h.j).trans
    (mul_le_mul (hl.asc (by decide)) hh (div_pos h.qp h.mp).le (by positivity))

theorem probe_energy_sharp (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hh : Q/M ≤ J^2) (u : Choices Q) (Y : Set ℤ) (F : ℕ → ℂ) :
    √(power N s (probe Q J M Λ s u Y F)) ≤ Λ^9*√J := by
  have hp := hl.pos
  have hj := h.jp
  refine sqrt_le_iff.mpr ⟨by positivity,(probe_power h hs hl u Y F).trans ?_⟩
  rw [mul_pow,← pow_mul,sq_sqrt hj.le,div_le_iff₀ hj,mul_assoc,← sq]
  exact mul_le_mul (hl.asc (by decide)) hh (div_pos h.qp h.mp).le (by positivity)

end Mixed

end
end
end Sampling
