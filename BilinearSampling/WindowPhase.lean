module

public import BilinearSampling.TranslatedCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Phase factors and restrictions to colours preserve the block expansion -/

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

theorem Shows.phase (p : Plan) (hj : 1 ≤ J) (hi : Window N I) (ξ : ℝ) :
    Shows N J Q p I (fun n => PrimeVariance.phase (ξ*n)) 1 := by
  refine (Shows.term ξ hi (Fits.one hj p)).agree ?_
  intro n hn
  simp [tile,trim,hn]

namespace Visible

theorem unit (p : Plan) (hj : 1 ≤ J) (s : Finset ℕ) :
    Visible N J Q p s 1 1 := by
  refine ⟨zero_le_one,fun _ _ hi _ => ?_⟩
  exact (Shows.phase p hj hi 0).agree (fun _ _ => by simp)

theorem modulate (ha : Visible N J Q p s A C) (ξ : ℝ) :
    Visible N J Q p s (fun n => phase (ξ*n)*A n) C := by
  refine ⟨ha.1,fun t I hi hu => ?_⟩
  have he := ((ha.2 t I hi hu).modulate ξ).scale (phase (ξ*t))
  rw [phase_norm,one_mul] at he
  refine he.agree (fun z hz => ?_)
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [← Int.cast_natCast,cast_domain (hu z hz),
    Int.cast_add,mul_add,phase_add]
  ring

theorem phase_only (p : Plan) (hj : 1 ≤ J) (s : Finset ℕ) (ξ : ℝ) :
    Visible N J Q p s (fun n => phase (ξ*n)) 1 :=
  ((unit p hj s).modulate ξ).extend (fun _ _ => by simp) le_rfl

theorem colour {X : Set ℤ} (ha : Visible N J Q p s A C) (hx : Colour.Simple N X) :
    Visible N J Q p s (Variation.mask X A) ((3+2*log (120*N))*C) := by
  obtain ⟨l,c,ξ,hl,he,hc⟩ := hx
  let f := fun j : ZMod l => c j • (fun n : ℕ => phase (ξ j*n)*A n)
  have hh := Visible.sum univ f (fun j => ‖c j‖*C) fun j _ =>
    (ha.modulate (ξ j)).scale (c j)
  refine hh.extend (fun n _ => ?_) ?_
  · have hs := he (n:ℤ)
    push_cast at hs
    change (∑ j, f j) n = _
    simp [f,← mul_assoc,← sum_mul,← hs,Variation.mask]
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hc ha.1

end Visible

theorem colour_price (hn : 1 ≤ N) : 3 + 2*log (120*N) ≤ 64*overhead N := by
  have hp := zero_lt_one.trans_le hn
  have hv := log_le_log hp (show N ≤ max 1 (N^4) from
    (le_self_pow₀ hn (by decide : 4 ≠ 0)).trans (le_max_right ..))
  have hl := log_nonneg hn
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 120)
  rw [log_mul (by norm_num) hp.ne',overhead]
  have hw : (0:ℝ) ≤ ((range (⌊N^4⌋₊+1)).sup (fun q => q.divisors.card) : ℕ) := by positivity
  linarith

end Expansion

end
end
end Sampling
