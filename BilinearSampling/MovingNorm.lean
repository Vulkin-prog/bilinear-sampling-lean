module

public import BilinearSampling.SingleFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translation-invariant second-norm cost of a zero extension -/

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

theorem mass_extension (s : Finset ℕ) (A : ℕ → ℂ) :
    ∑ z ∈ domain s, ‖zeroExt s A z‖^2 = mass s A := by
  rw [domain,sum_image (show Set.InjOn (fun m : ℕ => (m:ℤ)) (s : Set ℕ) from fun _ _ _ _ he => by simpa using he)]
  exact sum_congr rfl fun n hn => by rw [zeroExt_at hn]

theorem mass_slide (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (t : ℤ) :
    ∑ z ∈ zone N, ‖slide t (zeroExt s A) z‖^2 ≤ mass s A := by
  let I := (zone N).image (fun n => n+t)
  have he : ∑ z ∈ zone N, ‖slide t (zeroExt s A) z‖^2 =
      ∑ z ∈ I, ‖zeroExt s A z‖^2 := by
    unfold I
    rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
    rfl
  rw [he,← mass_extension]
  have hh : ∑ z ∈ I ∩ domain s, ‖zeroExt s A z‖^2 =
      ∑ z ∈ I, ‖zeroExt s A z‖^2 := by
    refine sum_subset inter_subset_left ?_
    intro z hz h
    have hu : z ∉ domain s := fun he => h (mem_inter.mpr ⟨hz,he⟩)
    simp [zeroExt,hu]
  rw [← hh]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)

theorem moving_ext (hn : 0 ≤ N) (hs : 0 ≤ S) (ha : ∀ n ∈ s, ‖A n‖ ≤ S)
    (he : √(power N s A) ≤ D) : Moving N (zeroExt s A) S D := by
  constructor
  · intro n
    by_cases h : n ∈ domain s
    · rw [zeroExt,ite_eq_left h]; exact ha _ (mem_domain.mp h).2
    · rw [zeroExt,ite_eq_right h,norm_zero];exact hs
  · exact fun t => (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mass_slide N s A t) hn)).trans he

theorem Moving.normalize (hf : Moving N F (C*S) (C*D)) (hc : 0 < C) :
    Moving N (fun n => (C:ℂ)⁻¹ * F n) S D := by
  constructor
  · intro n
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    exact hf.sup n
  · intro t
    have he := (inv_mul_le_iff₀ hc).mpr (hf.two t)
    simp only [ltwo,slide,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,
      mul_pow,← mul_sum,mul_div_assoc,Real.sqrt_mul (sq_nonneg _),sqrt_sq (by positivity :
      0 ≤ C⁻¹)]
    exact he

theorem shift_bundle (hc : 0 < C) (ha : Slope J a)
    (hf : Moving N F (C*S) (C*D)) :
    Bundle N J Q s S D P (shift Q a F) C := by
  have he : Piece N J Q S D P
      (shift Q a (fun n => (C:ℂ)⁻¹ * F n)) := .move ha (hf.normalize hc)
  refine ((Bundle.atom he (s := s)).scale (C:ℂ)).extend (fun n _ i => ?_) ?_
  · have hh := Complex.ofReal_ne_zero.mpr hc.ne'
    simp [shift,hh]
  · rw [Complex.norm_real,Real.norm_of_nonneg hc.le,mul_one]

def other (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Input Q :=
  fun n i => off (num i) J s A n

def centered (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Input Q :=
  fun n i => GridRows.L (num i) J s A n

theorem other_bundle (h : GridRows.Range N J Q M) (hs : Span N s)
    (hc : 0 < C) (hf : Moving N (zeroExt s A) (C*S) (C*D)) :
    Bundle N J Q s S D P (other Q J s A) (11*C) := by
  let f := fun a => shift Q a (zeroExt s A)
  have hv := Bundle.sum (jumps J) f (fun _ => C) fun _ ha =>
    shift_bundle (Q := Q) (s := s) (P := P) hc (jump_slope ha) hf
  refine (hv.scale (J:ℂ)⁻¹).extend (fun n hn i => ?_) ?_
  · simp [f,shift,other,off_translate h hs i hn]
  · rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg h.jp.le,sum_const,nsmul_eq_mul,
      inv_mul_le_iff₀ h.jp]
    exact (mul_le_mul_of_nonneg_right (jump_count h.j) hc.le).trans_eq (by ring)

end Expansion

end
end
end Sampling
