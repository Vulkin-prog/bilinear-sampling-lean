module

public import BilinearSampling.LeadingBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A test estimate with arbitrary row and exceptional mass bounds -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open Shift Spectrum GridRows Sampling.Dual Variation

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {P D₀ W₀ B R₀ : ℝ} {e : Finset ℕ}

theorem power_mask (hn : 0 ≤ N) (s : Finset ℕ) (X : Set ℤ) (A : ℕ → ℂ) :
    power N s (mask X A) ≤ power N s A := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_) hn
  by_cases hx : (n:ℤ) ∈ X <;> simp [mask,hx]

theorem mask_sub (X : Set ℤ) (A F : ℕ → ℂ) :
    mask X (A-F) = mask X A - mask X F := by
  funext n
  by_cases hx : (n:ℤ) ∈ X <;> simp [mask,hx]

def bound (N J K D B R C Y P : ℝ) :=
  2 * (2 * (D * (2 * Y + (1/J^2) * (D*P + C^2 * R)) + 2*C^2*B*R)
    + 128 * overhead N * K * Y)

theorem Control.norm (hh : Control N s X w D₀ B R)
    (h : GridRows.Range N J Q M) (hs : Span N s)
    (hk : 0 ≤ K) (hr : ∀ i, ∑ y, w i y ≤ 2*Q*K)
    (hf : Lives X F) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) (hv : Bounded (T Q J s F) C) :
    power N s (test J s X w F) ≤
      Mixed.bound N J K D₀ B R C (amount w (T Q J s F)) (power N s F) := by
  rw [test_split,mask_sub]
  exact (power_sub h.np.le s _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
    (hh.leading_power h hs hf hf' hv)
    ((power_mask h.np.le s X _).trans (limited_dual h hs hh.density hk hr _))) (by norm_num))

theorem Control.cap_norm (hh : Control N s X w D₀ B R)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hw : Cap J w)
    (hf : Lives X F) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) (hv : Bounded (T Q J s F) C) :
    power N s (test J s X w F) ≤
      Mixed.bound N J (1/J) D₀ B R C (amount w (T Q J s F)) (power N s F) :=
  hh.norm h hs (div_pos zero_lt_one h.jp).le
    (fun i => by rw [mul_one_div]; exact cap_row h hw i) hf hf' hv

theorem bounded_both (h : GridRows.Range N J Q M) (hs : Span N s) (hc : 0 ≤ C)
    (hf : ∀ n ∈ s, ‖F n‖ ≤ C) :
    (∀ n ∈ s, ‖F n‖ ≤ 4 * overhead N^2 * C) ∧
      Bounded (T Q J s F) (4*overhead N^2*C) := by
  have he : 1 ≤ 4*overhead N^2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (overhead_one N))
  exact ⟨fun n hn => (hf n hn).trans (le_mul_of_one_le_left hc he), bounded_T h hs hc hf⟩

end Mixed

end
end
end Sampling
