module

public import BilinearSampling.OuterCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An absolute phase budget for the projected part of a row product -/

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

theorem ramanujan_visible (p : Plan) (hj : 1 ≤ J) (hd : 0 < d) (x : ℕ) :
    Visible N J Q p s (fun n => ramanujan d ((n:ℤ)-x)) d := by
  let f := fun v : ℕ => conj (phase (x*((v:ℝ)/d))) • (fun n : ℕ => phase (((v:ℝ)/d)*n))
  have he (v : ℕ) : Visible N J Q p s (f v) 1 :=
    ((Visible.phase_only p hj s ((v:ℝ)/d)).scale _).extend (fun _ _ => rfl) (by simp)
  refine (Visible.sum (units d) f (fun _ => 1) (fun v _ => he v)).extend (fun n _ => ?_) ?_
  · simp [f,Spectrum.value hd,mul_comm (n:ℝ)]
  · simpa using (Nat.cast_le (α := ℝ)).mpr (unit_card d)

theorem cell_visible (h : GridRows.Range N J Q M) (p : Plan) (i : Moduli Q) (x : ℕ) :
    Visible N J Q p s (fun n => cell (Spectrum.low (num i) J) n x) (overhead N*J) := by
  let f := fun d n : ℕ => ramanujan d ((n:ℤ)-x)
  have he (d : ℕ) (hd : d ∈ Spectrum.low (num i) J) : Visible N J Q p s (f d) J :=
    (ramanujan_visible p h.j (Nat.pos_of_mem_divisors (low_sub _ _ hd)) x).extend
      (fun _ _ => rfl) (mem_filter.mp hd).2
  refine (Visible.sum _ f (fun _ => J) he).extend (fun n _ => by simp [cell,f]) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (low_sub ..))).trans
    (tau_le ((h.cap i).trans h.four))) h.jp.le

theorem proj_visible (h : GridRows.Range N J Q M) (p : Plan) (i : Moduli Q)
    (V : ZMod (num i) → ℂ) :
    Visible N J Q p s (fun n => proj J V n) (overhead N*J / Q * ∑ y, ‖V y‖) := by
  let f := fun y : ZMod (num i) => V y • (fun n : ℕ => cell (Spectrum.low (num i) J) n y.val)
  have he (y : ZMod (num i)) : Visible N J Q p s (f y) (‖V y‖ * (overhead N*J)) :=
    (cell_visible h p i y.val).scale (V y)
  have hv := (Visible.sum univ f _ (fun y _ => he y)).scale (num i:ℂ)⁻¹
  refine hv.extend (fun n _ => ?_) ?_
  · simp [proj,Spectrum.band,f,cell_at,-ZMod.val_natCast]
  · have ht := overhead_pos N
    have hj := h.jp
    rw [norm_inv,Complex.norm_natCast,← sum_mul,← div_eq_inv_mul,div_mul_eq_mul_div,
      mul_comm _ (overhead N*J)]
    exact div_le_div_of_nonneg_left (by positivity) h.qp (num_range h.qp.le i).1.le

theorem viewed_visible (h : GridRows.Range N J Q M) (p : Plan) (s : Finset ℕ) (V : Rows Q) :
    Visible N J Q p s (viewed J V) (overhead N * J * Variation.size V) := by
  let f := fun i : Moduli Q => fun n : ℕ => proj J (V i) n
  let u := fun i => overhead N*J / Q * ∑ y, ‖V i y‖
  have he := (Visible.sum univ f u (fun i _ => proj_visible (s := s) h p i (V i))).scale (Q:ℂ)⁻¹
  refine he.extend (fun n _ => ?_) ?_
  · simp [f,viewed,average]
  · rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg h.qp.le,Variation.size]
    unfold u
    rw [← mul_sum]
    exact le_of_eq (by ring)

end Expansion

end
end
end Sampling
