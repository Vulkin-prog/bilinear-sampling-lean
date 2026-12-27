module

public import BilinearSampling.CubeScalar
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting reciprocal pulses along a product of rings -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def pulse (ψ : AddChar R ℂ) (a x : R) : ℂ :=
  if IsUnit x then ψ (a * Ring.inverse x) else 0

theorem pulse_norm [Fintype R] (ψ : AddChar R ℂ) (a x : R) : ‖pulse ψ a x‖ ≤ 1 := by
  unfold pulse
  split <;> simp [AddChar.norm_apply]

theorem primitive_of_injective {ψ : AddChar R ℂ} (h : Function.Injective ψ) :
    ψ.IsPrimitive := by
  intro a ha he
  apply ha
  apply h
  have hw := congrArg (fun φ : AddChar R ℂ => φ 1) he
  simpa only [AddChar.mulShift_apply, mul_one, one_apply, AddChar.map_zero_eq_one] using hw

theorem field_bound {K : Type*} [Field K] [Fintype K] {ψ : AddChar K ℂ}
    (hψ : Function.Injective ψ) {a : K} (ha : a ≠ 0) (k : ℕ) :
    ‖gowersMoment (k+1) (pulse ψ a)‖ ≤ 2^(k+3) / (Fintype.card K:ℝ) := by
  have he : pulse ψ a = spike ψ a := by
    funext x
    by_cases h : x = 0 <;> simp [pulse,spike,isUnit_iff_ne_zero,Ring.inverse_eq_inv,h]
  rw [he]
  exact spike_bound (primitive_of_injective hψ) ha k

def leftChar (e : R ≃+* S × T) (ψ : AddChar R ℂ) :=
  ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl S T))

def rightChar (e : R ≃+* S × T) (ψ : AddChar R ℂ) :=
  ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr S T))

theorem left_injective (e : R ≃+* S × T) {ψ : AddChar R ℂ} (hψ : Function.Injective ψ) :
    Function.Injective (leftChar e ψ) := by
  intro x y he
  exact congrArg Prod.fst (e.symm.injective (hψ (show ψ (e.symm (x,0)) = ψ (e.symm (y,0)) from he)))

theorem right_injective (e : R ≃+* S × T) {ψ : AddChar R ℂ} (hψ : Function.Injective ψ) :
    Function.Injective (rightChar e ψ) := by
  intro x y he
  exact congrArg Prod.snd (e.symm.injective (hψ (show ψ (e.symm (0,x)) = ψ (e.symm (0,y)) from he)))

theorem split_char (e : R ≃+* S × T) (ψ : AddChar R ℂ) (x : R) :
    ψ x = leftChar e ψ (e x).1 * rightChar e ψ (e x).2 := by
  change _ = ψ (e.symm ((e x).1,0)) * ψ (e.symm (0,(e x).2))
  rw [← AddChar.map_add_eq_mul, ← map_add]
  simp

theorem split_pulse (e : R ≃+* S × T) (ψ : AddChar R ℂ) (a x : R) :
    pulse ψ a x =
      pulse (leftChar e ψ) (e a).1 (e x).1 * pulse (rightChar e ψ) (e a).2 (e x).2 := by
  unfold pulse
  have hh : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 := by
    rw [← Prod.isUnit_iff]
    exact ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
  by_cases hx : IsUnit x
  · rw [ite_eq_left hx, ite_eq_left (hh.mp hx).1, ite_eq_left (hh.mp hx).2,
      split_char e ψ, map_mul, hx.map_ringInverse, Prod.fst_mul, Prod.snd_mul]
    rw [show (Ring.inverse (e x)).1 = Ring.inverse (e x).1 from
        (hx.map e).map_ringInverse (RingHom.fst S T),
      show (Ring.inverse (e x)).2 = Ring.inverse (e x).2 from
        (hx.map e).map_ringInverse (RingHom.snd S T)]
  · rw [ite_eq_right hx]
    split_ifs with h h' h'
    · exact (hx (hh.mpr ⟨h,h'⟩)).elim
    all_goals simp

theorem split_moment [Fintype R] [Fintype S] [Fintype T]
    (e : R ≃+* S × T) (ψ : AddChar R ℂ) (a k : ℕ) :
    gowersMoment k (pulse ψ a) =
      gowersMoment k (pulse (leftChar e ψ) a) * gowersMoment k (pulse (rightChar e ψ) a) := by
  rw [← moment_product, ← moment_quotient e.toAddMonoidHom e.surjective]
  congr 1
  funext x
  rw [split_pulse e ψ, map_natCast]
  rfl

end Poles

end
end
end Sampling
