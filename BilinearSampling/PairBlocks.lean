module

public import BilinearSampling.SingleBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplying two independent block expansions and pricing the square -/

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

def Billed (N J Q : ℝ) (p : Plan) (I : Finset ℤ) (F : ℤ → ℂ) (C : ℝ) : Prop :=
  Expression N J Q I p.orders F (p.bill J C)

namespace Billed

theorem extend (hf : Billed N J Q p I F C) (he : ∀ n ∈ I, F n = G n)
    (hc : C ≤ D) : Billed N J Q p I G D :=
  Expression.extend hf he (fun j _ => mul_le_mul_of_nonneg_right hc (p.nonneg J j))

theorem zero : Billed N J Q p I 0 0 :=
  Expression.empty.extend (fun _ _ => rfl) (fun _ _ => by simp [Plan.bill])

theorem add (hf : Billed N J Q p I F C) (hg : Billed N J Q p I G D) :
    Billed N J Q p I (F + G) (C + D) :=
  (Expression.add hf hg).extend (fun _ _ => rfl)
    (fun _ _ => by simp [Plan.bill,add_mul])

theorem scale (hf : Billed N J Q p I F C) (z : ℂ) :
    Billed N J Q p I (z • F) (‖z‖ * C) :=
  (Expression.scale z hf).extend (fun _ _ => rfl)
    (fun _ _ => by simp [Plan.bill,mul_assoc])

theorem tile_mul (h : Scales N J Q) (hu : Window N U) (he : Window N E)
    (ξ η : ℝ) (hf : Fits N J Q p F C) (hg : Fits N J Q p G D) :
    Billed N J Q p I (tile U ξ F * tile E η G) (C*D) := by
  obtain ⟨k,hk,X,Y,hx,hy,hc,heq⟩ := hf.pair h hg
  refine (Expression.term (ξ+η) hk (intersect hu he) hx hy hc).extend ?_ ?_
  · intro n _
    have hv : X.value n * Y.value n = F n * G n := congrFun heq n
    by_cases hn : n ∈ U <;> by_cases hn' : n ∈ E <;>
      simp [tile,trim,hn,hn',Shift.product,add_mul,phase_add,hv]
    ring
  · intro j _
    rw [feeAt]
    split_ifs with hj
    · exact le_of_eq (by rw [hj])
    · exact mul_nonneg (mul_nonneg hf.1 hg.1) (p.nonneg J _)

theorem tile_left (h : Scales N J Q) (hu : Window N U) (ξ : ℝ)
    (hf : Fits N J Q p F C) (hg : Shows N J Q p I G D) :
    Billed N J Q p I (tile U ξ F * G) (C*D) := by
  induction hg with
  | empty => rw [mul_zero,mul_zero]; exact zero
  | term η he hg => exact tile_mul h hu he ξ η hf hg
  | add _ _ h1 h2 => rw [mul_add,mul_add]; exact h1.add h2
  | scale c _ ih =>
    rw [mul_smul_comm,mul_left_comm C]
    exact ih.scale c
  | extend _ he hl ih =>
    exact ih.extend (fun n hn => by simp only [Pi.mul_apply,he n hn])
      (mul_le_mul_of_nonneg_left hl hf.1)

theorem product (h : Scales N J Q) (hf : Shows N J Q p I F C) (hg : Shows N J Q p I G D) :
    Billed N J Q p I (F*G) (C*D) := by
  induction hf with
  | empty => rw [zero_mul,zero_mul]; exact zero
  | term ξ hu hf => exact tile_left h hu ξ hf hg
  | add _ _ h1 h2 => rw [add_mul,add_mul]; exact h1.add h2
  | scale c _ ih =>
    rw [smul_mul_assoc,mul_assoc]
    exact ih.scale c
  | extend _ he hl ih =>
    exact ih.extend (fun n hn => by simp only [Pi.mul_apply,he n hn])
      (mul_le_mul_of_nonneg_right hl hg.nonneg)

end Billed

theorem square_array (h : Scales N J Q) {V : Rows Q}
    (hv : ∀ i, Shows N J Q p (periods (num i) ⌊J⌋₊) (fun n : ℤ => V i n) C) :
    Expands N J Q p.orders V (p.bill J (C^2)) := by
  intro i
  rw [sq]
  exact (Billed.product h (hv i) (hv i).conjugate).extend
    (fun n _ => by simp only [Pi.mul_apply,bar,energy,Complex.mul_conj,Complex.normSq_eq_norm_sq])
    le_rfl

end Expansion

end
end
end Sampling
