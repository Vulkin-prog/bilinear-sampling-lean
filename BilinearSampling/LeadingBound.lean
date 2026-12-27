module

public import BilinearSampling.LiftControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy estimates before the projection in the mixed-moment test -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open Shift Spectrum GridRows Sampling.Dual Variation

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {P D₀ W₀ B R₀ : ℝ} {e : Finset ℕ}

def major (J : ℝ) (w : Weights Q) (V : Rows Q) (F : ℕ → ℂ) (n : ℕ) :=
  lifted (mulSquare w V) n + (1/J^2)*(square F n*lifted w n)

theorem major_nn (hq : 0 ≤ Q) (hw : Dual.Positive w) (J : ℝ)
    (V : Rows Q) (F : ℕ → ℂ) (n : ℕ) :
    0 ≤ major J w V F n :=
  add_nonneg (lifted_nn hq (positive_mulSquare hw V) n)
    (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (lifted_nn hq hw _)))

theorem leading_bound (hq : 0 < Q) (hj : 0 < J) (hw : Dual.Positive w)
    (V : Rows Q) (F : ℕ → ℂ) (n : ℕ) :
    ‖leading J w V F n‖^2 ≤ 2 * (major J w V F n * lifted w n) := by
  have ha := weighted_average hq hw V n
  rw [leading,Pi.sub_apply]
  refine (sub_square _ _).trans (mul_le_mul_of_nonneg_left
    ((add_le_add ha le_rfl).trans_eq ?_) (by norm_num))
  rw [diag,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (lifted_nn hq.le hw n),
    Complex.norm_real,Real.norm_of_nonneg hj.le,major,square]
  ring

theorem Control.major_sup (hh : Control N s X w D₀ B R) (hq : 0 ≤ Q) (hj : 1 ≤ J)
    (hv : Bounded V C) (hf : ∀ n ∈ s, ‖F n‖ ≤ C) (hn : n ∈ s) (hx : (n:ℤ) ∈ X) :
    major J w V F n ≤ 2*C^2*B := by
  have hw := hh.density
  have hb := hh.bound n hn hx
  have hu := lifted_nn hq hw n
  have hd : 1/J^2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hj) (sq_nonneg J)
  have he := mulSquare_bound hq hw hv n
  have hs : square F n ≤ C^2 := pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
  have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg C)
  have h2 := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ square F n from sq_nonneg _) hu) hd
  refine (add_le_add (he.trans h1) (h2.trans ((mul_le_mul_of_nonneg_right hs hu).trans h1))).trans_eq ?_
  ring

theorem Control.major_mean (hh : Control N s X w D₀ B R) (h : GridRows.Range N J Q M)
    (hs : Span N s) (hf : Lives X F) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) (V : Rows Q) :
    mean N s (major J w V F) ≤
      2 * amount w V + (1/J^2) * (D₀*power N s F + C^2 * R) := by
  unfold major
  rw [mean_add,mean_mul]
  exact add_le_add (total_weighted h hs hh.density V)
    (mul_le_mul_of_nonneg_left (hh.diagonal hf hf') (by positivity))

theorem Control.leading_power (hh : Control N s X w D₀ B R)
    (h : GridRows.Range N J Q M) (hs : Span N s)
    (hf : Lives X F) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) (hv : Bounded V C) :
    power N s (mask X (leading J w V F)) ≤
      2 * (D₀ * (2 * amount w V + (1/J^2) * (D₀*power N s F + C^2 * R)) + 2*C^2*B*R) := by
  let u := fun n : ℕ => if (n:ℤ) ∈ X then major J w V F n else 0
  have hb := hh.sup
  have hu (n : ℕ) := major_nn h.qp.le hh.density J V F n
  have he := hh.integrate u (2*C^2*B) (by positivity)
    (fun n _ => by unfold u; split_ifs; exact hu n; exact le_rfl)
    (fun _ _ hn => ite_eq_right hn)
    (fun n hn => by
      unfold u
      split_ifs with hx
      · exact hh.major_sup h.qp.le h.j hv hf' hn hx
      · positivity)
  have hmean : mean N s u ≤ mean N s (major J w V F) :=
    mean_le h.np.le (fun n _ => by unfold u; split_ifs; exact le_rfl; exact hu n)
  have hv' : ∀ n ∈ s, square (mask X (leading J w V F)) n ≤ 2 * (u n * lifted w n) := by
    intro n _
    by_cases hx : (n:ℤ) ∈ X
    · simp only [u,square,mask,ite_eq_left hx]
      exact leading_bound h.qp h.jp hh.density V F n
    · simp [square,mask,u,hx]
  have hv'' := mean_le h.np.le hv'
  rw [mean_square,mean_mul] at hv''
  exact hv''.trans (mul_le_mul_of_nonneg_left
    (he.trans (add_le_add (mul_le_mul_of_nonneg_left
      (hmean.trans (hh.major_mean h hs hf hf' V)) hh.main) le_rfl)) (by norm_num))

end Mixed

end
end
end Sampling
