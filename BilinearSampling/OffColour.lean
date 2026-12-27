module

public import BilinearSampling.LocalVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of the first row weight on every other colour -/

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

namespace Part
include h hs hl hf

theorem point_off (hn : n ∈ s) (hy : (n:ℤ) ∉ Y) :
    field (T Q J s F) n ≤ Λ^8 := by
  rw [field_spread (hf.lives n hy)]
  refine (spread_bound h hs hn F).trans ?_
  have hp := hl.pos
  have he : 132*overhead N ≤ Λ^2 := by
    simpa using hl.constant (by norm_num : (132:ℝ) ≤ 2^20) 1
  exact (mul_le_mul he hf.energy (power_nn h.np.le s F) (sq_nonneg _)).trans_eq (by ring)

include hi hq hh hn

theorem off_control (hd : Disjoint Y Z) (hw : Dual.Positive w)
    (hw' : ∀ i y, w i y ≤ ‖T Q J s F i y‖^2) :
    Mixed.Control N s Z w (Λ^80/J) (Λ^8) (Λ^80/J^20) := by
  have hp := hl.pos
  have hj := h.jp
  have he (n : ℕ) : lifted w n ≤ field (T Q J s F) n :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => hw' i _) h.qp.le
  refine ⟨hw,by positivity,by positivity,by positivity,fun n hn' hz => (he n).trans
    (hf.point_off h hs hl hn' (Set.disjoint_right.mp hd hz)),?_⟩
  intro b C hc hb hz hu
  have hv := hf.local_weight h hs hl hi hq hh hn hc hb hu
    (fun n hn' hy => hz n hn' (Set.disjoint_left.mp hd hy))
  exact (mean_le h.np.le (fun n hn' => mul_le_mul_of_nonneg_left (he n) (hb n hn'))).trans
    (hv.trans_eq (by ring))

theorem trim_control (hd : Disjoint Y Z) :
    Mixed.Control N s Z (Mixed.trim J (T Q J s F)) (Λ^80/J) (Λ^8) (Λ^80/J^20) :=
  hf.off_control h hs hl hi hq hh hn hd (Mixed.trim_cap h.jp _).nn (Mixed.trim_le h.jp.le _)

end Part
end Three

end
end
end Sampling
