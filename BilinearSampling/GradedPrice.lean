module

public import BilinearSampling.MultiplyBundles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distinguishing four and five moving factors in a row -/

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

variable {f g x y z u v w : Input Q}
variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}


theorem Fits.short (h : Scales N J Q) (hc : Fits N J Q (.fixed 2) F C)
    (R : ℝ) : Fits N J Q (.graded R) F (C/J^7) := by
  have hj := zero_lt_one.trans_le h.j
  obtain ⟨X,hx,⟨x,y,hf,hg,he⟩,hv⟩ := hc.2
  refine ⟨div_nonneg hc.1 (by positivity),hj.le,Or.inl ⟨X,hx,⟨x,y,hf,hg,?_⟩,hv⟩⟩
  rw [div_mul_cancel₀ _ (by positivity),abs_of_pos hj]
  exact he.trans (le_mul_of_one_le_right hc.1 (one_le_pow₀ h.j))

theorem Fits.low (h : Scales N J Q) (hc : Fits N J Q (.fixed 0) F C)
    (R : ℝ) : Fits N J Q (.graded R) F (C/J^7) := by
  obtain ⟨X,hx,he,hv⟩ := hc.2
  exact Fits.short h ⟨hc.1,⟨X,padded h.j (padded h.j hx),he,hv⟩⟩ R

theorem Fits.tone (h : Scales N J Q) (R : ℝ) :
    Fits N J Q (.graded R) 1 (1/J^8) := by
  have hj := zero_lt_one.trans_le h.j
  have hu : Uniform N (1:ℤ → ℂ) 1 := fun _ _ => by simp
  refine ⟨by positivity,hj.le,Or.inl ⟨blank,.none,⟨1,1,.sup hu,hu,?_⟩,rfl⟩⟩
  simp [blank,abs_of_pos hj]
  field_simp
  exact le_rfl

theorem Shows.graded (h : Scales N J Q) (hv : Shows N J Q (.fixed 0) I F C) (R : ℝ) :
    Shows N J Q (.graded R) I F (C/J^7) := by
  induction hv with
  | empty => rw [zero_div]; exact .empty
  | term ξ hu he => exact .term ξ hu (he.low h R)
  | add _ _ h1 h2 => rw [add_div]; exact h1.add h2
  | scale c _ ih => rw [mul_div_assoc]; exact ih.scale c
  | extend _ he hl ih =>
    have := zero_lt_one.trans_le h.j
    exact ih.extend he (div_le_div_of_nonneg_right hl (by positivity))

theorem Visible.graded (h : Scales N J Q) (ha : Visible N J Q (.fixed 0) s A C) (R : ℝ) :
    Visible N J Q (.graded R) s A (C/J^7) := by
  have := zero_lt_one.trans_le h.j
  exact ⟨div_nonneg ha.1 (by positivity),fun t I hi hu => (ha.2 t I hi hu).graded h R⟩

theorem Visible.graded_array (ha : Visible N J Q (.graded R) s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (i : Moduli Q) :
    Shows N J Q (.graded R) (periods (num i) ⌊J⌋₊) (fun z : ℤ => T Q J s A i z)
      (11*C + 6*J*√(power N s A)/J^7) := by
  have hw := periods_window h.toScales (num_range h.qp.le i).2
  have hn : ∀ n ∈ periods (num i) ⌊J⌋₊, 0 ≤ n := fun _ he => (mem_Ioc.mp he).1.le
  exact ((ha.row h hs hi hw i).sub ((projected_cost h hs hw hn i (.fixed 0) A).graded
    h.toScales R)).agree (fun _ _ => (T_apply ..).symm)

theorem Visible.graded_expands (ha : Visible N J Q (.graded R) s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s)
    (hu : 11*C + 6*J*√(power N s A)/J^7 ≤ D) :
    Expands N J Q (Plan.graded R).orders (T Q J s A) ((Plan.graded R).bill J (D^2)) :=
  square_array h.toScales (fun i => (ha.graded_array h hs hi i).weaken hu)

end Expansion

namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {f g x y z u v w : Input Q}
variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}

def Pure (Q P : ℝ) (f : Input Q) :=
  ∃ (ξ : ℝ) (β : Moduli Q → ℂ), (∀ i, ‖β i‖ ≤ P) ∧ f = tone ξ β

theorem Pure.weight (hβ : ∀ i, ‖β i‖ ≤ 1) : Pure Q 1 (liftWeight β) :=
  ⟨0,β,hβ,funext fun n => funext fun i => by simp [tone,liftWeight]⟩

theorem Pure.prefix (hf : Pure Q C f) (hβ : ∀ i, ‖β i‖ ≤ P) (ξ : ℝ) :
    Pure Q (P*C) (tone ξ β * f) := by
  obtain ⟨η,γ,hγ,rfl⟩ := hf
  refine ⟨ξ+η,β*γ,fun i => ?_,?_⟩
  · rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hβ _) (hγ _) (norm_nonneg _) ((norm_nonneg _).trans (hβ i))
  · funext n i
    simp only [Pi.mul_apply,tone,add_mul,phase_add]
    ring

/-- After all shifts have disappeared the inner sum is a scalar, so
there is no change-of-measure factor for this column. -/
theorem Pure.graded (h : Scales N J Q) (hc : Pure Q (J^8) f)
    (R : ℝ) (s : Finset ℕ) : Visible N J Q (.graded R) s (avg f) 2 := by
  have hj := zero_lt_one.trans_le h.j
  have hq := zero_lt_one.trans_le h.q
  obtain ⟨ξ,β,hβ,rfl⟩ := hc
  have hv : Visible N J Q (.graded R) s 1 (1/J^8) := by
    refine ⟨by positivity,fun t I hi _ => ?_⟩
    exact (Shows.term 0 hi (Fits.tone h R)).agree (fun n hn => by simp [tile,trim,hn])
  refine ((hv.modulate ξ).scale ((Q:ℂ)⁻¹ * ∑ i, β i)).extend (fun n _ => ?_) ?_
  · simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,avg,tone,← mul_sum]
    ring
  · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hq.le]
    have he : ‖∑ i, β i‖ ≤ 2*Q*J^8 := calc
      _ ≤ ∑ _i : Moduli Q, J^8 := (norm_sum_le _ _).trans (sum_le_sum fun i _ => hβ i)
      _ = (Fintype.card (Moduli Q):ℝ)*J^8 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (GridRows.count hq.le) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ Q⁻¹)) (by positivity : 0 ≤ 1/J^8)).trans_eq (by field_simp)

end Expansion

end
end
end Sampling
