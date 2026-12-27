module

public import BilinearSampling.BlockSlots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pricing ordinary positions and the terminal modulus weight -/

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

def liftWeight (β : Moduli Q → ℂ) : Input Q := fun _ i => β i

def Packed (N J Q : ℝ) (t : ℤ) (k : ℕ) (f : Input Q) (C : ℝ) :=
  ∃ (ξ : ℝ) (Z : Slice) (u : ℝ), Tail N J Q k u Z ∧ u ≤ C ∧ Displays t f ξ Z

theorem amp_bound (hβ : ∀ i, ‖β i‖ ≤ P) (hq : q ∈ segment Q (2*Q)) :
    ‖amp β q‖ ≤ P := by
  let i : Moduli Q := ⟨q,hq⟩
  exact (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (amp_num β i))).trans (hβ i)

theorem tail_weight (hz : Tail N J Q k C Z) (hβ : ∀ i, ‖β i‖ ≤ P) :
    Tail N J Q k (P*C) (fun n q => amp β q * Z n q) := by
  induction hz with
  | @weight A w hw =>
    refine .weight (w := fun q => amp β q * w q) ?_
    intro r hr
    rw [norm_mul]
    exact mul_le_mul (amp_bound hβ hr) (hw r hr) (norm_nonneg _)
      ((norm_nonneg _).trans (amp_bound hβ hr))
  | @more k a F W B C ha hf _ ih =>
    rw [show (fun n q => amp β q * (Shift.factor a F * W) n q) =
      Shift.factor a F * (fun n q => amp β q * W n q) by
        funext n q; simp only [Pi.mul_apply];ring, mul_left_comm P B]
    exact .more ha hf ih

theorem unit_tail (hz : Tail N J Q k C Z) (hβ : UnitWeight β) :
    Tail N J Q k C (fun n q => amp β q * Z n q) := by
  have he := tail_weight (β := β) (P := 1) hz hβ
  rw [one_mul] at he
  exact he

theorem Packed.weight (N J : ℝ) (t : ℤ) (hβ : ∀ i, ‖β i‖ ≤ P) :
    Packed N J Q t 0 (liftWeight β) P := by
  refine ⟨0,fun _ q => amp β q,P,.weight (fun _ hr => amp_bound hβ hr),le_rfl,?_⟩
  intro n _ i
  simp [liftWeight,amp_num]

theorem Packed.one (N J Q : ℝ) (t : ℤ) : Packed N J Q t 0 1 1 :=
  Packed.weight (β := 1) N J t (fun _ => by simp)

theorem Packed.pad (hz : Packed N J Q t k u C) (hj : 1 ≤ J) :
    Packed N J Q t (k+1) u C := by
  obtain ⟨ξ,Z,U,hZ,hu,he⟩ := hz
  exact ⟨ξ,Z,U,hZ.pad hj,hu,he⟩

theorem Packed.prefix (hz : Packed N J Q t k u C) (h : Scales N J Q)
    (hf : Slot J t f a F ξ β) (hm : Uniform N F S) :
    Packed N J Q t (k+1) (f*u) (S*C) := by
  obtain ⟨η,Z,U,hZ,hu,he⟩ := hz
  refine ⟨ξ+η,_,_,Tail.more hf.slope hm (unit_tail hZ hf.unit),
    mul_le_mul_of_nonneg_left hu (hm.nonneg h.large),?_⟩
  intro n hn i
  simp only [Pi.mul_apply,hf.repr n hn,he n hn,Shift.factor,amp_num,add_mul,phase_add]
  ring

theorem Packed.piece (hz : Packed N J Q t k u C) (h : Scales N J Q)
    (hf : Piece N J Q S D P f) (hp : 0 < P) (hs : S ≤ R) (hu : P ≤ R) :
    Packed N J Q t (k+1) (f*u) (R*C) := by
  obtain ⟨a,F,ξ,β,he,hb,_⟩ := hf.slot t h.j hp
  exact hz.prefix h he (fun n hn => (hb n hn).trans (max_le hs hu))

theorem Packed.phase (hz : Packed N J Q t k u C)
    (hp : 0 ≤ P) (hβ : ∀ i, ‖β i‖ ≤ P) (ξ : ℝ) :
    Packed N J Q t k (tone ξ β*u) (P*C) := by
  obtain ⟨η,Z,U,hZ,hu,he⟩ := hz
  let γ := fun i => PrimeVariance.phase (ξ*t) * β i
  have hγ : ∀ i, ‖γ i‖ ≤ P := fun i => by simpa [γ] using hβ i
  refine ⟨ξ+η,_,_,tail_weight hZ hγ,mul_le_mul_of_nonneg_left hu hp,?_⟩
  intro n hn i
  simp only [Pi.mul_apply,tone,he n hn,amp_num,γ]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,mul_add,phase_add,add_mul,phase_add]
  ring

end Expansion

end
end
end Sampling
