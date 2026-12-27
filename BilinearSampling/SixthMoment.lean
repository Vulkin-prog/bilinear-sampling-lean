module

public import BilinearSampling.RemovedWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted sixth moment on the small spectral subspace -/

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

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

namespace Third
variable (hc : Third N J Q M Λ ρ s u Y Z E F G A g B)
include h hc

variable (hroom : Room J Q (Q/M) Λ ρ⁻¹)
include hs hl hi hq hh hn hroom

theorem rest_weight :
    ρ^2 * mean N s (fun n => square (A-B) n * lifted (double Q J s F G) n) ≤ Λ^490/J^2 := by
  let w := double Q J s F G
  let d := lifted w
  have ht := hl.pos
  have hj := h.jp
  have he : mean N s (fun n => square (A-B) n*d n) ≤
      2*(mean N s (fun n => square A n*d n) + mean N s (fun n => square B n*d n)) := by
    rw [← mean_add,← mean_mul]
    refine mean_le h.np.le fun n _ => ?_
    rw [← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sub_square _ _) (Mixed.lifted_nn h.qp.le (double_nn h s F G) n)
  have h1 := hc.last_weight h hs hl hi hq hh hn
  have h2 := (hc.removed_weight h hs hl hi hq hh hn hroom).trans
    (div_le_div_of_nonneg_right (hl.asc (by decide : 249 ≤ 489)) (sq_nonneg _))
  have hv := mul_le_mul_of_nonneg_left he (sq_nonneg ρ)
  rw [mul_left_comm,mul_add] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num :
    (0:ℝ) ≤ 2)).trans ?_)
  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right
    (hl.pay (by norm_num : (4:ℝ) ≤ 2^20) 489) (sq_nonneg _))

theorem sixth :
    ρ^2 * amount (double Q J s F G) (T Q J s (A-B)) ≤ Λ^491/J^3 := by
  have ht := hl.pos
  have hj := h.jp
  have hb := hc.cut.low_test h.np.le hj
  have hc' := (hc.cut.rest_le h.np.le).trans hc.last.energy
  have h1 := ((Complex.re_le_norm _).trans hb).trans
    (div_le_div_of_nonneg_right hc' (pow_nonneg hj.le 3))
  rw [Mixed.test_value h.toScales (hc.last.lives.sub hc.cut.image_lives),mul_add]
  have h2 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)).trans
    (mul_le_mul_of_nonneg_right hc.last.upper (by positivity))
  rw [← mul_div_assoc (ρ^2)]
  refine (add_le_add h2 (div_le_div_of_nonneg_right (hc.rest_weight h hs hl hi hq hh hn hroom) hj.le)).trans ?_
  rw [← mul_div_assoc,← pow_add,show Λ^490/J^2/J = Λ^490/J^3 by ring,← add_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hj.le _)
  have he : (2:ℝ)*Λ^490 ≤ Λ^491 := hl.pay (by norm_num) _
  linarith [hl.asc (by decide : 7+6 ≤ 490)]

end Third
end Three

end
end
end Sampling
