module

public import BilinearSampling.ProjectedPhase
public import BilinearSampling.UniformLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outside row operator and its projected term -/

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

theorem projected_cost (h : GridRows.Range N J Q M) (hs : Span N s)
    (hu : Window N I) (hn : ∀ n ∈ I, 0 ≤ n) (i : Moduli Q) (p : Plan) (A : ℕ → ℂ) :
    Shows N J Q p I (fun z : ℤ => projected Q J s A i z) (6*J*√(power N s A)) := by
  let f := fun d v : ℕ => (coin N s A d v * select Q d (num i)) •
    (fun z : ℤ => phase (((v:ℝ)/d)*z))
  have he (d v : ℕ) : Shows N J Q p I (f d v) ‖coin N s A d v‖ := by
    refine ((Shows.phase p h.j hu ((v:ℝ)/d)).scale _).weaken ?_
    rw [norm_mul,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (select_one h.qp.le d i)
  have hh := Shows.sum (upto J) (fun d => ∑ v ∈ units d, f d v)
    (fun d => ∑ v ∈ units d, ‖coin N s A d v‖)
    (fun d _ => Shows.sum (units d) (f d) _ (fun v _ => he d v))
  refine hh.extend (fun z hz => ?_) (coin_sum h hs A)
  have hr : (z:ZMod (num i)) = z.toNat := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (hn z hz)]
  have hs' : (z.toNat:ℝ) = z := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (hn z hz)]
  simp [hr,projection h,hs',f,mul_right_comm]

theorem Visible.array (ha : Visible N J Q p s A C) (h : GridRows.Range N J Q M)
    (hs : Span N s) (hi : Interval s) (i : Moduli Q) :
    Shows N J Q p (periods (num i) ⌊J⌋₊) (fun z : ℤ => T Q J s A i z)
      (11*C + 6*J*√(power N s A)) := by
  have hw := periods_window h.toScales (num_range h.qp.le i).2
  have hn : ∀ n ∈ periods (num i) ⌊J⌋₊, 0 ≤ n := fun _ he => (mem_Ioc.mp he).1.le
  exact ((ha.row h hs hi hw i).sub (projected_cost h hs hw hn i p A)).agree
    (fun _ _ => (T_apply ..).symm)

theorem Visible.expands (ha : Visible N J Q p s A C) (h : GridRows.Range N J Q M)
    (hs : Span N s) (hi : Interval s) (hu : 11*C + 6*J*√(power N s A) ≤ R) :
    Expands N J Q p.orders (T Q J s A) (p.bill J (R^2)) :=
  square_array h.toScales (fun i => (ha.array h hs hi i).weaken hu)

theorem Visible.sample (ha : Visible N J Q p s A C) (h : GridRows.Range N J Q M)
    (hs : Span N s) (hi : Interval s) (hn : 10 ≤ N) (a : Choices Q)
    (hu : 11*C + 6*J*√(power N s A) ≤ R) :
    GridRows.sample M a (T Q J s A) ≤ 176/J * power N s A +
      Repeated.loss N * (Q/M) * J^2 * total p.orders (p.bill J (R^2)) Q :=
  usable h.toScales hn h.mp hs p.valid a (ha.expands h hs hi hu)

end Expansion

end
end
end Sampling
