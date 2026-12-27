module

public import BilinearSampling.ThreeSaving
public import BilinearSampling.FourthClosure
public import BilinearSampling.ProbeWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Estimating the paired test at the scale of the main term -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

variable (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
  (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
  (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ Λ^9*(Q/M))
  (ht : Bounded (T Q J s f) (Λ^9*(Q/M))) (he : √(power N s f) ≤ Λ^9*√J)
  (hh : Q/M ≤ J^2)

include h hs hl hr ha hd hf hf' hh

theorem diagonal_scaled :
    let w := Mixed.trim J (T Q J s F)
    J^2*amount w (T Q J s f) ≤ J^2*‖dot N s f (test J s Y w f)‖ +
      Λ^20*(power N s f+Q/M/J^2) := by
  have hc := (trim_cap h.jp (T Q J s F)).nn
  have hb := diagonal_fourth hr h hs hd ha hc (trim_le h.jp.le _) hf hf'
  dsimp only
  rw [test_value h.toScales hf,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))
    ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
      (diag_scale hl h.j (power_nn h.np.le s f) (div_pos h.qp h.mp).le hh))

include hx ht he in
theorem test_scaled (hi : Interval s) (hy : Colour.Simple N Y)
    (hn : 10 ≤ N) (hq : J^200 ≤ Q) (u : Choices Q) :
    let w := Mixed.trim J (T Q J s F)
    let G := test J s Y w f
    J^4*sample M u (T Q J s G) ≤ Λ^43 *
      (J^2 * amount w (T Q J s f) + power N s f + Q/M/J^2) := by
  have hj := h.jp
  have hp := hl.pos
  have hc := (trim_cap h.jp (T Q J s F)).nn
  have hw := amount_nn hc (T Q J s f)
  have hz := power_nn h.np.le s f
  have hd' := div_pos h.qp h.mp
  have hg := lemma_8_2 h hs hd ha hr hf hf' ht
  have hb := (mul_le_mul_of_nonneg_left hg (pow_nonneg hj.le 3)).trans
    (power_scale hl h.j hh hz hw hd'.le)
  have hx' := mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le 9)
  have hv := test_sample_sharp h hs hr ha hx hd (pow_pos hp 9) hf
    (fun n hn' => (hf' n hn').trans hx') (fun i y => (ht i y).trans hx') he hi hy hl
    (k := 9) le_rfl hn hq u
  exact sample_scale hl h.j hz hw hd'.le hb hv

include hx ht he in
theorem tested_upper (hi : Interval s) (hy : Colour.Simple N Y)
    (hn : 10 ≤ N) (hq : J^200 ≤ Q) (u : Choices Q)
    (heq : f = probe Q J M Λ s u Y F)
    (hc : sample M u (clip (Λ^3) (T Q J s F)) ≤ Λ^21*(√(power N s f)+1/J)) :
    J^2*amount (Mixed.trim J (T Q J s F)) (T Q J s f) ≤
      Λ^65*(√(power N s f)+1/J+power N s f+Q/M/J^2) := by
  let w := Mixed.trim J (T Q J s F)
  let G := test J s Y w f
  have hj := h.jp
  have hp := hl.pos
  have hw := amount_nn (trim_cap h.jp (T Q J s F)).nn (T Q J s f)
  have hz := power_nn h.np.le s f
  have hd' := div_pos h.qp h.mp
  have hb := test_scaled h hs hl hr ha hx hd hf hf' ht he hh hi hy hn hq u
  have hv := probe_test h u (test_lives J s Y w f) s F Λ
  rw [← heq] at hv
  refine fourth_upper hl (mul_nonneg (sq_nonneg _) hw) hz (div_nonneg hd'.le (sq_nonneg _)) (by positivity)
    (diagonal_scaled h hs hl hr ha hd hf hf' hh) ?_
  rw [mul_pow,← pow_mul]
  have hr' := (mul_le_mul_of_nonneg_left hv (pow_nonneg hj.le 4)).trans_eq
    (mul_assoc (J^4) (sample M u (T Q J s G)) _).symm
  refine hr'.trans ?_
  exact (mul_le_mul hb hc (sample_nn h.qp.le h.mp.le u _)
    (by positivity)).trans_eq (by ring)

end Mixed

end
end
end Sampling
