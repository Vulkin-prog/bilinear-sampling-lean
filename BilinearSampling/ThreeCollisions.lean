module

public import BilinearSampling.PairedSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining equal slopes in the two-colour comparison -/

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

variable {c : ℤ}


theorem squared_product (h : Scales N J Q) (hx : ltwo N F ≤ 1) (hy : Uniform N G (J^4)) :
    ltwo N (F*G) ≤ J^4 := by
  have hn := zero_lt_one.trans_le h.large
  have he : (∑ n ∈ zone N, ‖F n‖^2)/N ≤ 1 := by
    simpa using (Real.sqrt_le_iff.mp hx).2
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h1 := mul_le_mul_of_nonneg_right he (sq_nonneg (J^4))
  rw [one_mul,div_mul_eq_mul_div,sum_mul] at h1
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun n hn' => ?_)) hn.le) h1
  rw [Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy n hn') 2)
    (sq_nonneg _)

theorem triple_moves (h : Scales N J Q)
    (ha : Slope J a) (hb : Slope J b) (hc : Slope J c)
    (hf : ltwo N F ≤ 1) (hg : ltwo N G ≤ 1)
    (hf' : Uniform N F (J^4)) (hg' : Uniform N G (J^4))
    (hv : ltwo N V ≤ √J) (hv' : Uniform N V (J^2))
    (hz : Tail N J Q 0 C Z) (hz' : C ≤ 1) :
    Fits N J Q .three (rowBlock Q a b F G (J^2*C) (Shift.factor c V * Z)).value 1 := by
  have hj := zero_lt_one.trans_le h.j
  have ht := hz.nonneg h
  refine ⟨zero_le_one,hj.le,⟨_,Or.inl ⟨le_rfl,Triple.make ha hb hc (by simp)
    hf hg hg' hv hv' hz hz'⟩,rfl⟩,?_⟩
  have he : J^4*J^2*C ≤ 1*J^6 :=
    (mul_le_mul_of_nonneg_left hz' (by positivity : 0 ≤ J^4*J^2)).trans_eq (by ring)
  by_cases h₁ : b = a
  · subst b
    exact Or.inl ⟨_,.some (F*G) V ha hc hz,
      ⟨J^4,J^2,.two (squared_product h hf hg'),hv',he⟩,merged_value ..⟩
  have hu : 1*(J^4*J^2)*C ≤ 1*J^6 := by simpa only [one_mul] using he
  by_cases h₂ : c = a
  · subst c
    refine Or.inl ⟨_,.some G (F*V) hb ha hz,
      ⟨1,J^4*J^2,.two hg,uniform_product hf' hv',hu⟩,?_⟩
    funext n
    simp only [rowBlock,Pi.mul_apply,Shift.factor]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  by_cases h₃ : c = b
  · subst c
    refine Or.inl ⟨_,.some F (G*V) ha hb hz,
      ⟨1,J^4*J^2,.two hf,uniform_product hg' hv',hu⟩,?_⟩
    funext n
    simp only [rowBlock,Pi.mul_apply,Shift.factor,mul_assoc]
  exact Or.inr ⟨le_rfl,_,Triple.make ha hb hc (fun _ => ⟨h₁,h₂,h₃⟩)
    hf hg hg' hv hv' hz hz',rfl⟩

theorem wholly_moving (h : Scales N J Q)
    (ha : Slope J a) (hb : Slope J b) (hc : Slope J c)
    (hf : Moving N F (J^4) 1) (hg : Moving N G (J^4) 1)
    (hv : Moving N V (J^2) (√J)) (hβ : ∀ i, ‖β i‖ ≤ 1) (t : ℤ) :
    Ready N J Q t .three
      (shift Q a F * (shift Q b G * (shift Q c V * liftWeight β))) 1 := by
  let W : Slice := fun _ q => amp β q
  let T := rowBlock Q a b (slide t F) (slide t G) (J^2*1) (Shift.factor c (slide t V)*W)
  have hz : Tail N J Q 0 1 W := .weight (w := amp β) (fun _ hr => amp_bound hβ hr)
  refine ⟨0,T.value,?_,triple_moves h ha hb hc (hf.two t) (hg.two t)
    (hf.uniform t) (hg.uniform t) (hv.two t) (hv.uniform t) hz le_rfl⟩
  let Z := Shift.factor a (slide t F) * (Shift.factor b (slide t G)*(Shift.factor c (slide t V)*W))
  refine evaluate_sum (Z := Z) ?_ _ (fun n => ?_)
  · intro n hn i
    simp only [Pi.mul_apply,(shift_slot t ha F (Q := Q)).repr n hn,
      (shift_slot t hb G (Q := Q)).repr n hn,(shift_slot t hc V (Q := Q)).repr n hn,
      Z,Shift.factor,W,liftWeight,amp_num,zero_mul,phase_zero,one_mul,Pi.one_apply,mul_one]
  · simp only [T,Z,rowBlock,Shift.factor,Pi.mul_apply,mul_assoc]

end Expansion

end
end
end Sampling
