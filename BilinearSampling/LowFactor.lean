module

public import BilinearSampling.MovingNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalizing the phase part of each factor before multiplication -/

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

def projectedInput (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Input Q :=
  fun n i => projected Q J s A i n

def partialPhase (Q : ℝ) (z : ℂ) (d v : ℕ) : Input Q :=
  fun n i => z * phase (((v:ℝ)/d)*n) * select Q d (num i)

theorem partial_bundle (hq : 0 ≤ Q) (hp : 0 < P) (d v : ℕ) (z : ℂ) :
    Bundle N J Q s S D P (partialPhase Q z d v) (‖z‖/P) := by
  let w := fun i : Moduli Q => (P:ℂ) * select Q d (num i)
  have he (i : Moduli Q) : ‖w i‖ ≤ P := by
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le (select_one hq d i)
  have hf : Piece N J Q S D P (tone ((v:ℝ)/d) w) := .wave he
  refine ((Bundle.atom hf (s := s)).scale (z/(P:ℂ))).extend (fun n _ i => ?_) ?_
  · have hh := Complex.ofReal_ne_zero.mpr hp.ne'
    simp only [tone,partialPhase,w,Pi.smul_apply,smul_eq_mul]
    field_simp
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,mul_one]

theorem projected_bundle (h : GridRows.Range N J Q M) (hs : Span N s)
    (hp : 0 < P) (he : J * √(power N s A) ≤ C*P) :
    Bundle N J Q s S D P (projectedInput Q J s A) (6*C) := by
  let u := fun d v => partialPhase Q (coin N s A d v) d v
  let v := fun d v => ‖coin N s A d v‖ / P
  have hh (d : ℕ) : Bundle N J Q s S D P (∑ l ∈ units d, u d l)
      (∑ l ∈ units d, v d l) := Bundle.sum _ _ _
        (fun l _ => partial_bundle h.qp.le hp d l (coin N s A d l))
  refine (Bundle.sum (upto J) _ _ (fun d _ => hh d)).extend (fun n _ i => ?_) ?_
  · simp [projectedInput,projection h,u,partialPhase]
  · simp only [v,← sum_div]
    rw [div_le_iff₀ hp]
    exact (coin_sum h hs A).trans (by linarith)

theorem centered_bundle (h : GridRows.Range N J Q M) (hs : Span N s)
    (hc : 0 < C) (hp : 0 < P) (hS : 0 ≤ S)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ C*S) (he : √(power N s A) ≤ C*D)
    (he' : J*D ≤ P) :
    Bundle N J Q s S D P (centered Q J s A) (17*C) := by
  have hf := moving_ext h.np.le (mul_nonneg hc.le hS) ha he
  have ht : J*√(power N s A) ≤ C*P :=
    (mul_le_mul_of_nonneg_left he h.jp.le).trans (by
      rw [mul_left_comm J]; exact mul_le_mul_of_nonneg_left he' hc.le)
  exact ((other_bundle (P := P) h hs hc hf).sub (projected_bundle h hs hp ht)).extend
    (fun n hn i => (L_eq hn (num i) J A).symm) (by linarith)

end Expansion

end
end
end Sampling
