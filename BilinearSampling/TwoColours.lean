module

public import BilinearSampling.ProbeTarget
public import BilinearSampling.RescaledTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additive sampling inequality with two colours -/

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
  (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hp : Split N J Q M s u A p)
  (hr : Regular N Q J s (p.part 0 A) (p.group 0) (p.group 1) F)
  (hi : Interval s) (hq : J^200 ≤ Q) (hh : Q/M ≤ J^2)

include h hs hl ha hp hr hi hq hh in
theorem second_comparison (hn : 10 ≤ N) :
    sample M u (T Q J s A) ≤ Λ^88*(Q/M/J^2)^((1:ℝ)/3) := by
  let f := probe Q J M Λ s u (p.group 1) F
  have hc := hp.data h.large hs ha 0
  have he := probe_lower h hs hl hr hc u
  have hf : Lives (p.group 1) f := probe_lives J M Λ s u (p.group 1) F
  have hf' : ∀ n ∈ s, ‖f n‖ ≤ Λ^9*(Q/M) := fun n _ =>
    (probe_sup h hl s u (p.group 1) F n).trans (mul_le_mul_of_nonneg_right
      (hl.asc (by decide)) (div_pos h.qp h.mp).le)
  exact second_finish hl h.j (one_le_div h.mp |>.mpr h.sample_hi) hh (power_nn h.np.le s f)
    (probe_target h hs hl ha hp hr hi hq hh) he
    (tested_upper h hs hl hr hc (part_lives p 0 A) hp.disjoint hf hf'
      (probe_rows h hs hl u _ _) (probe_energy_sharp h hs hl hh u _ _) hh hi (hp.simple 1)
      hn hq u rfl (probe_clip h hs hl ha hp hr hi hq hh))

end Mixed

open GridRows Spectrum Expansion Regularization

/-- Equation (additive) of §9. The support may be any interval of diameter
at most N. No constraint on its position or on the residue choices is used. -/
theorem additive {N J Q M Λ : ℝ} {s : Finset ℕ} {A : ℕ → ℂ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hq : J^200 ≤ Q) (hh : Q/M ≤ J^2) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) :
    sample M u (T Q J s A) ≤ Λ^88*(Q/M/J^2)^((1:ℝ)/3) := by
  rcases le_total 10 N with hn|hn
  · obtain ⟨p,hp⟩ := split_exists h hs ha u
    obtain ⟨F,hr⟩ := hp.choose h hs ha
    exact Mixed.second_comparison h hs hl ha hp hr hi hq hh hn
  · have hj := h.jp
    have hc := Variation.power_bound h.large hs ha
    have hd := (Mixed.root_three h.j ((one_le_div h.mp).mpr h.sample_hi) hh).1
    have hv : 880*power N s A ≤ Λ := by linarith [hl.large]
    refine (SampleBounds.sample_short h hs hn u A).trans ?_
    rw [show 880/J*power N s A = (880*power N s A)*(1/J) by ring]
    exact mul_le_mul (hv.trans (le_self_pow₀ hl.one (by decide))) hd (by positivity)
      (pow_nonneg hl.pos.le _)

end
end
end Sampling
