module

public import BilinearSampling.CostedColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing the accounting for blocks with at most two shifts -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {p : Plan}

variable {x y z c i : ℤ}

variable {S₁ S₂ S₃ D₁ D₂ D₃ P₁ P₂ P₃ : ℝ}

variable {f g r u v w : Input Q}

variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}

theorem padded (hj : 1 ≤ J) (hx : Admits N J Q k X) : Admits N J Q (k+1) X := by
  cases hx with
  | none => exact .none
  | some _ _ ha hb ht => exact .some _ _ ha hb (ht.pad hj)

theorem second_of_simple (h : Scales N J Q) (hx : SimpleCost N X C) :
    SecondCost N X C := by
  obtain ⟨x,y,hf,hg,he⟩ := hx
  exact ⟨x,y,y,hf,.sup hg,hg,by rw [← sq,sqrt_sq (hg.nonneg h.large)];exact he⟩

theorem Fits.promote (h : Scales N J Q) (hf : Fits N J Q (.fixed 0) F C) :
    Fits N J Q .paired F (C/J^4) := by
  have hp := zero_lt_one.trans_le h.j
  obtain ⟨X,hx,hc,he⟩ := hf.2
  have hu : C ≤ C/J^4 * J^10 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.j (by decide : 4 ≤ 10))
      (div_nonneg hf.1 (pow_nonneg hp.le 4))
    rwa [div_mul_cancel₀ _ (by positivity : J^4 ≠ 0)] at hh
  refine ⟨div_nonneg hf.1 (by positivity),⟨X,padded h.j hx,?_,he⟩,Or.inl ⟨X,hx,?_,he⟩⟩
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact second_of_simple h hc
  · obtain ⟨x,y,hf,hg,hl⟩ := hc
    exact ⟨x,y,hf,hg,hl.trans hu⟩

theorem Shows.promote (h : Scales N J Q) (hf : Shows N J Q (.fixed 0) I F C) :
    Shows N J Q .paired I F (C/J^4) := by
  induction hf with
  | empty => rw [zero_div]; exact .empty
  | term ξ hu he => exact .term ξ hu (he.promote h)
  | add _ _ h1 h2 => rw [add_div]; exact h1.add h2
  | scale c _ ih => rw [mul_div_assoc]; exact ih.scale c
  | extend _ he hl ih => exact ih.extend he (div_le_div_of_nonneg_right hl (by positivity))

theorem Visible.promote (h : Scales N J Q) (ha : Visible N J Q (.fixed 0) s A C) :
    Visible N J Q .paired s A (C/J^4) :=
  ⟨div_nonneg ha.1 (by positivity),fun t I hi hu => (ha.2 t I hi hu).promote h⟩

theorem Visible.paired_array (ha : Visible N J Q .paired s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (i : Moduli Q) :
    Shows N J Q .paired (periods (num i) ⌊J⌋₊) (fun z : ℤ => T Q J s A i z)
      (11*C + 6*J*√(power N s A)/J^4) := by
  have hw := periods_window h.toScales (num_range h.qp.le i).2
  have hn : ∀ n ∈ periods (num i) ⌊J⌋₊, 0 ≤ n := fun _ he => (mem_Ioc.mp he).1.le
  exact ((ha.row h hs hi hw i).sub ((projected_cost h hs hw hn i (.fixed 0) A).promote
    h.toScales)).agree (fun _ _ => (T_apply ..).symm)

theorem Visible.paired_expands (ha : Visible N J Q .paired s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s)
    (hu : 11*C + 6*J*√(power N s A)/J^4 ≤ R) :
    Expands N J Q Plan.paired.orders (T Q J s A) (Plan.paired.bill J (R^2)) :=
  square_array h.toScales (fun i => (ha.paired_array h hs hi i).weaken hu)

end Expansion

end
end
end Sampling
