module

public import BilinearSampling.ReflectBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite combinations of individual blocks on an integer window -/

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

def tile (U : Finset ℤ) (ξ : ℝ) (F : ℤ → ℂ) :=
  trim U (fun n => phase (ξ*n) * F n)

inductive Shows (N J Q : ℝ) (p : Plan) (I : Finset ℤ) : (ℤ → ℂ) → ℝ → Prop
  | empty : Shows N J Q p I 0 0
  | term {F : ℤ → ℂ} {U : Finset ℤ} {C : ℝ} (ξ : ℝ)
      (hu : Window N U) (hf : Fits N J Q p F C) : Shows N J Q p I (tile U ξ F) C
  | add {F G : ℤ → ℂ} {C D : ℝ} (hf : Shows N J Q p I F C) (hg : Shows N J Q p I G D) :
      Shows N J Q p I (F + G) (C + D)
  | scale {F : ℤ → ℂ} {C : ℝ} (c : ℂ) (hf : Shows N J Q p I F C) :
      Shows N J Q p I (c • F) (‖c‖ * C)
  | extend {F G : ℤ → ℂ} {C D : ℝ} (hf : Shows N J Q p I F C)
      (he : ∀ n ∈ I, F n = G n) (hl : C ≤ D) : Shows N J Q p I G D

namespace Shows

theorem nonneg (hf : Shows N J Q p I F C) : 0 ≤ C := by
  induction hf with
  | empty => exact le_rfl
  | term _ _ he => exact he.1
  | scale _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | add _ _ h1 h2 => exact add_nonneg h1 h2
  | extend _ _ hc ih => exact ih.trans hc

theorem weaken (hf : Shows N J Q p I F C) (hc : C ≤ D) : Shows N J Q p I F D :=
  hf.extend (fun _ _ => rfl) hc

theorem agree (hf : Shows N J Q p I F C) (he : ∀ n ∈ I, F n = G n) :
    Shows N J Q p I G C := hf.extend he le_rfl

theorem sum (s : Finset α) (F : α → ℤ → ℂ) (u : α → ℝ)
    (h : ∀ j ∈ s, Shows N J Q p I (F j) (u j)) :
    Shows N J Q p I (∑ j ∈ s, F j) (∑ j ∈ s, u j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact .empty
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih (fun _ hx => h _ (mem_insert_of_mem hx)))

theorem sub (hf : Shows N J Q p I F C) (hg : Shows N J Q p I G D) :
    Shows N J Q p I (F-G) (C+D) := by
  simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg] using
    hf.add (hg.scale (-1))

theorem conjugate (hf : Shows N J Q p I F C) : Shows N J Q p I (bar F) C := by
  induction hf with
  | empty => rw [show bar 0 = 0 by ext; simp [bar]]; exact .empty
  | @term F U C ξ hu he =>
    refine (Shows.term (-ξ) hu he.bar).agree (fun n _ => ?_)
    by_cases hn : n ∈ U <;> simp [bar,tile,trim,hn,neg_mul]
  | add _ _ h1 h2 =>
    exact (h1.add h2).agree (fun _ _ => by simp [bar])
  | scale c _ ih =>
    refine (ih.scale (conj c)).extend (fun n _ => ?_) (by rw [Complex.norm_conj])
    simp [bar]
  | extend _ he hl ih => exact ih.extend (fun n hn => congrArg _ (he n hn)) hl

theorem modulate (hf : Shows N J Q p I F C) (ξ : ℝ) :
    Shows N J Q p I (fun n => phase (ξ*n) * F n) C := by
  induction hf with
  | empty =>
    exact Shows.empty.agree (fun _ _ => by simp)
  | term u hu he =>
    refine (Shows.term (ξ+u) hu he).agree (fun n _ => ?_)
    simp only [tile,trim,add_mul,phase_add,mul_assoc,mul_ite,mul_zero]
  | add _ _ h1 h2 => exact (h1.add h2).agree (fun _ _ => by simp [mul_add])
  | scale c _ ih => exact (ih.scale c).agree (fun _ _ => by simp [mul_left_comm])
  | extend _ he hl ih => exact ih.extend (fun n hn => by rw [he n hn]) hl

theorem restrict (hf : Shows N J Q p I F C) (hi : Window N I)
    (E : Finset ℤ) : Shows N J Q p E (trim I F) C := by
  induction hf with
  | empty => exact Shows.empty.agree (fun _ _ => by simp [trim])
  | @term F U C ξ hu hf =>
    refine (Shows.term ξ (intersect hi hu) hf).agree (fun n _ => ?_)
    simp only [tile,trim,mem_inter,← ite_and]
  | add _ _ h1 h2 =>
    refine (h1.add h2).agree (fun n _ => ?_)
    by_cases hn : n ∈ I <;> simp [trim,hn]
  | scale c _ ih =>
    refine (ih.scale c).agree (fun n _ => ?_)
    by_cases hn : n ∈ I <;> simp [trim,hn]
  | extend _ hx hl ih =>
    refine ih.extend (fun n _ => ?_) hl
    by_cases hn : n ∈ I <;> simp [trim,hn,hx]

end Shows
end Expansion

end
end
end Sampling
