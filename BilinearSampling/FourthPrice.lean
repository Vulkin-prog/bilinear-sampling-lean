module

public import BilinearSampling.FourthTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three translated factors in the second colour test -/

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

theorem triples {f g : Input Q} {β : Moduli Q → ℂ}
    (h : GridRows.Range N J Q M) (hf : Bundle N J Q s J 1 J f C)
    (hg : Bundle N J Q s J 1 J g C) (hβ : ∀ i, ‖β i‖ ≤ 1) :
    Visible N J Q (.fixed 1) s (avg (f*(dual f*(g*liftWeight β)))) (C*(C*(C*J^3))) := by
  have hj := h.jp
  refine hf.triple hf.conjugate hg _ (by positivity) fun x y z hx hy hz => ?_
  refine Ready.visible (fun t => ?_) s
  have he := (Packed.weight N J t hβ).piece h.toScales hz hj le_rfl le_rfl
  exact (he.fixed h.toScales hx hy hj hj h.j le_rfl le_rfl le_rfl).congr rfl
    (le_of_eq (by ring))

namespace Part

include h hs hl hf hg hd

theorem fourth_visible :
    Visible N J Q (.fixed 1) s (Mixed.test J s Z (Mixed.trim J (T Q J s F)) G) (Λ^24*J^3) := by
  have hj := h.jp
  have hp := hl.pos
  have ho := overhead_pos N
  let V := T Q J s F
  let w := Mixed.trim J V
  have hβ : ∀ i, ‖(Mixed.factor J V i:ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real,Real.norm_of_nonneg (Mixed.factor_pos hj.le _ i).le]
    exact Mixed.factor_le hj.le _ i
  have hv := triples h (hf.expansion h hs hl) (hg.expansion h hs hl) hβ
  have hb := viewed_visible h (.fixed 1) s (weigh w (T Q J s G))
  rw [Mixed.test_split]
  refine ((hv.sub hb).colour hg.simple).extend (fun n _ => ?_) ?_
  · by_cases hz : (n:ℤ) ∈ Z
    · have hF := hf.lives n fun hy => Set.disjoint_left.mp hd hy hz
      simp only [mask,ite_eq_left hz,Pi.sub_apply,w,V,Mixed.masked_product hF]
    · simp [mask,hz]
  have hx := Mixed.weighted_trivial h (Mixed.trim_cap hj V) (by positivity) (hg.rows_plain h hs hl)
  have he : overhead N*J*Variation.size (weigh w (T Q J s G)) ≤ 4*Λ^21*J^3 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hl.tax hj.le) hx
      (size_nn _) (by positivity)).trans ?_
    calc
      _ = 4*Λ^11*J := by field_simp
      _ ≤ _ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hl.asc (by decide)) (by norm_num))
          (le_self_pow₀ h.j (by decide)) hj.le (by positivity)
  have hc := (colour_price h.large).trans
    (mul_le_mul_of_nonneg_left hl.tax (by norm_num : (0:ℝ) ≤ 64))
  refine (mul_le_mul hc (add_le_add le_rfl he) (add_nonneg hv.1 hb.1) (by positivity)).trans ?_
  have hz : (314688:ℝ)*Λ^22 ≤ Λ^24 := (hl.pay (by norm_num) 22).trans (hl.asc (by decide))
  linarith [mul_le_mul_of_nonneg_right hz (pow_nonneg hj.le 3)]

include hi hq hh hn in
theorem fourth_dot :
    let G₀ := Mixed.test J s Z (Mixed.trim J (T Q J s F)) G
    ‖dot N s G G₀‖^2 ≤ Λ^291*(power N s G₀/J+1/J^4) := by
  refine hg.tested h hs hl hi hq hh hn (Mixed.test_lives _ _ _ _ _)
    (hf.fourth_visible h hs hl hg hd) (a := 3) (r := 120) (e := 4) ?_ (by decide)
  have hp := hl.pos
  have hj := h.jp
  have he := hf.second_test_root h hs hl hi hq hh hn hg hd
  have h1 := mul_le_mul (hl.asc (by decide : 24 ≤ 102)) le_rfl
    (pow_nonneg hj.le 3) (pow_nonneg hp.le 102)
  have h2 := mul_le_mul he (le_self_pow₀ h.j (by decide : 3 ≠ 0)) hj.le (pow_nonneg hp.le _)
  have h3 : 17*Λ^102 ≤ Λ^120 := (hl.pay (by norm_num) 102).trans (hl.asc (by decide))
  linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg hj.le 3)]

end Part
end Three

end
end
end Sampling
