module

public import BilinearSampling.TwoImages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform pointwise estimate for the weighted operator on a colour -/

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

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hw : Dual.Positive w) (hc : 0 ≤ C) (ht : ∀ i y, w i y ≤ C)

include h hw ht

omit hw in
theorem trace_sup (hc : 0 ≤ C) : Mixed.traceMass w ≤ 4*C := by
  have hq := h.qp
  unfold Mixed.traceMass
  apply (div_le_iff₀ (by positivity : 0 < Q^2)).mpr
  calc
    _ ≤ ∑ _i : Moduli Q, 2*Q*C := by
      refine sum_le_sum fun i _ => (sum_le_sum (s := univ) (fun y _ => ht i y)).trans ?_
      rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
      exact mul_le_mul_of_nonneg_right (num_range hq.le i).2 hc
    _ = (Fintype.card (Moduli Q):ℝ) * (2*Q*C) := by simp
    _ ≤ 2*Q * (2*Q*C) := mul_le_mul_of_nonneg_right (GridRows.count hq.le) (by positivity)
    _ = _ := by ring

omit hw h in
theorem amount_sup (V : Rows Q) : amount w V ≤ C*raw V := by
  rw [amount,raw,← mul_div_assoc]
  simp only [mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (ht i y) (sq_nonneg _)) (sq_nonneg _)

include hc

theorem size_sup (V : Rows Q) : (Variation.size (weigh w V))^2 ≤ 4*C*(C*raw V) := by
  refine (weighted_size hw V).trans (mul_le_mul ?_ (amount_sup ht V)
    (amount_nn hw _) (by positivity))
  simpa [amount,Mixed.traceMass] using trace_sup h ht hc

include hs

omit hc in
theorem leading_sup (hn : n ∈ s) (g : ℕ → ℂ) :
    ‖Mixed.leading J w (T Q J s g) g n‖^2 ≤ 2*C^2*(132*overhead N*power N s g) := by
  rw [Mixed.leading_eq,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.qp.le,
    ← div_eq_inv_mul,div_pow]
  have hb : (∑ i, ‖(w i n:ℂ)‖^2)/Q ≤ 2*C^2 := by
    refine mean_bound h.qp (sq_nonneg _) fun i => ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (hw i n)]
    exact pow_le_pow_left₀ (hw i n) (ht i n) _
  have hd := spread_bound h hs hn g
  refine le_trans ?_ (mul_le_mul hb hd (show 0 ≤ spread Q J s g n by
    unfold spread;have := h.qp;positivity) (by positivity))
  rw [spread,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (cs _ _ _ _ (fun _ _ => sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun _ _ => by rw [norm_mul,mul_pow])) (sq_nonneg _)

end Three

namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hw : Dual.Positive w) (hc : 0 ≤ C) (ht : ∀ i y, w i y ≤ C)

include h hs hw hc ht

theorem viewed_squared (g : ℕ → ℂ) :
    (overhead N*J*Variation.size (weigh w (T Q J s g)))^2 ≤
      352*overhead N^2*C^2*J*power N s g := by
  have hj := h.jp
  rw [mul_pow]
  have hb := (size_sup h hw hc ht (T Q J s g)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (GridRows.global h.toScales hs g) hc) (by positivity))
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by field_simp;ring)

theorem operator_point (hn : n ∈ s) (Y : Set ℤ) (g : ℕ → ℂ) :
    ‖Mixed.test J s Y w g n‖^2 ≤ 2048*overhead N^2*C^2*J*power N s g := by
  have hj := h.jp
  have hp := power_nn h.np.le s g
  rw [Mixed.test_split,mask]
  split
  · rw [Pi.sub_apply]
    have he := (pow_le_pow_left₀ (norm_nonneg _) (viewed_size h _ n) 2).trans
      (viewed_squared h hs hw hc ht g)
    have ho := overhead_pos N
    have hh := leading_sup h hs hw ht hn g
    have ht' : overhead N ≤ overhead N^2*J :=
      (le_self_pow₀ (overhead_one N) (by decide : 2 ≠ 0)).trans
        (le_mul_of_one_le_right (sq_nonneg _) h.j)
    refine (sub_square _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ C^2*power N s g),
      show 0 ≤ overhead N^2*C^2*J*power N s g by positivity]
  · rw [norm_zero,show (0:ℝ)^2=0 by norm_num]
    positivity

end Three

end
end
end Sampling
