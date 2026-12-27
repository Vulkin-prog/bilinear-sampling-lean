module

public import BilinearSampling.LowFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exposing a position in a translated block -/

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

def Displays (t : ℤ) (f : Input Q) (ξ : ℝ) (Z : Slice) : Prop :=
  ∀ n : ℤ, 0 ≤ n+t → ∀ i, f (n+t).toNat i = phase (ξ*n) * Z n (num i)

def amp (β : Moduli Q → ℂ) (q : ℕ) :=
  if h : q ∈ segment Q (2*Q) then β ⟨q,h⟩ else 0

def UnitWeight (β : Moduli Q → ℂ) := ∀ i, ‖β i‖ ≤ 1

theorem amp_num (β : Moduli Q → ℂ) (i : Moduli Q) : amp β (num i) = β i := by
  unfold amp
  split
  · rfl
  · exact absurd i.property (by assumption)

structure Slot (J : ℝ) (t : ℤ) (f : Input Q) (a : ℤ) (F : ℤ → ℂ)
    (ξ : ℝ) (β : Moduli Q → ℂ) : Prop where
  slope : Slope J a
  unit : UnitWeight β
  repr : ∀ n : ℤ, 0 ≤ n+t → ∀ i,
    f (n+t).toNat i = phase (ξ*n) * F (n+a*num i) * β i

theorem shift_slot (t : ℤ) (ha : Slope J a) (F : ℤ → ℂ) :
    Slot J t (shift Q a F) a (slide t F) 0 1 := by
  refine ⟨ha,fun _ => by simp,fun n hn i => ?_⟩
  simp only [shift,Int.toNat_of_nonneg hn,zero_mul,phase_zero,one_mul,
    Pi.one_apply,mul_one,slide]
  congr 1
  ring

theorem tone_slot (t : ℤ) (hj : 1 ≤ J) (hp : 0 < P) (hβ : ∀ i, ‖β i‖ ≤ P) (ξ : ℝ) :
    Slot J t (tone ξ β) 1 (fun _ => (P:ℂ)) ξ (fun i => phase (ξ*t) * β i / P) := by
  refine ⟨Slope.one hj, fun i => ?_,fun n hn i => ?_⟩
  · rw [norm_div,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact div_le_one_of_le₀ (hβ i) hp.le
  · have hh := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [tone,← Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,mul_add,phase_add]
    field_simp

theorem Moving.uniform (hf : Moving N F S D) (t : ℤ) : Uniform N (slide t F) S :=
  fun _ _ => hf.sup _

theorem Piece.slot (hf : Piece N J Q S D P f) (t : ℤ) (hj : 1 ≤ J) (hp : 0 < P) :
    ∃ a F ξ β, Slot J t f a F ξ β ∧ Uniform N F (max S P) ∧ Pay N F (max D P) := by
  cases hf with
  | @move a F ha hm =>
    exact ⟨_,_,_,_,shift_slot t ha F,fun n hn => (hm.uniform t n hn).trans (le_max_left ..),
      .two ((hm.two t).trans (le_max_left ..))⟩
  | @wave ξ β hβ =>
    have he : Uniform N (fun _ => (P:ℂ)) P :=
      fun _ _ => by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact ⟨_,_,_,_,tone_slot t hj hp hβ ξ, fun n hn => (he n hn).trans (le_max_right ..),
      .sup (fun n hn => (he n hn).trans (le_max_right ..))⟩

theorem Slot.merge (hf : Slot J t f a F ξ β) (hg : Slot J t g a G η γ) :
    Slot J t (f*g) a (F*G) (ξ+η) (β*γ) := by
  refine ⟨hf.slope, fun i => ?_,fun n hn i => ?_⟩
  · rw [Pi.mul_apply,norm_mul]
    exact (mul_le_mul (hf.unit i) (hg.unit i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · simp only [Pi.mul_apply,hf.repr n hn,hg.repr n hn,add_mul,phase_add]
    ring

theorem uniform_product (hf : Uniform N F C) (hg : Uniform N G D) :
    Uniform N (F*G) (C*D) := by
  intro n hn
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hf n hn) (hg n hn) (norm_nonneg _) ((norm_nonneg _).trans (hf n hn))

end Expansion

end
end
end Sampling
