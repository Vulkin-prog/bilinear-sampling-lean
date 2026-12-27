module

public import BilinearSampling.WindowSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonality on any subset of the divisors of a row modulus -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable [NeZero q] {V W : ZMod q → ℂ}

omit [NeZero q] in
theorem denominators (h : D ⊆ q.divisors) : Positive D :=
  fun _ hd => Nat.pos_of_mem_divisors (h hd)

theorem parseval (h : D ⊆ q.divisors) (f : ℝ → ℂ) :
    (∑ y : ZMod q, ‖wave D f y.val‖^2) =
      q * ∑ d ∈ D, ∑ v ∈ units d, ‖f ((v:ℝ)/d)‖^2 := by
  let : ∀ i, NeZero (index D i) := (denominators h).nz
  let b := index D
  have he := phase_orthogonal univ (Farey.freq b) q
    (fun u _ => Farey.freq_grid b u (Nat.mem_divisors.mp (h u.1.property)).1)
    (fun u _ v _ k he => by
      by_contra hn
      exact Farey.freq_ne b Subtype.val_injective hn k (sub_eq_zero.mpr he))
    (fun u => f (Farey.freq b u))
  rw [sum_val q (fun n => ‖wave D f n‖^2)]
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun n _ => by
      rw [show wave D f n = _ from (on_grid (D := D) (fun θ => f θ * phase (n*θ))).symm]
  · exact congrArg ((q:ℝ) * ·) (on_grid (D := D) (fun θ => ‖f θ‖^2))

theorem wave_energy (h : D ⊆ q.divisors) (s : Finset ℕ) (A : ℕ → ℂ) :
    (∑ y : ZMod q, ‖wave D (hat s A) y.val‖^2) = q * ∑ d ∈ D, slice s A d :=
  parseval h _

theorem single_period {x y : ℕ} (h : (x:ZMod q) = y) (v : ℕ) :
    phase (x*((v:ℝ)/q)) = phase (y*((v:ℝ)/q)) := by
  have he : ∀ n : ℕ, ZMod.stdAddChar ((n:ZMod q)*(v:ZMod q)) = phase (n*((v:ℝ)/q)) := by
    intro n
    simpa only [Int.cast_mul,Int.cast_natCast, mul_div_assoc] using
      phase_std (q := q) ((n:ℤ)*v)
  rw [← he, ← he,h]

theorem period {x y : ℕ} (h : (x:ZMod q) = y)
    (hd : d ∣ q) (v : ℕ) :
    phase (x*((v:ℝ)/d)) = phase (y*((v:ℝ)/d)) := by
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
  apply single_period
  exact (ZMod.cast_natCast hd x).symm.trans ((congrArg (ZMod.cast : ZMod q → ZMod d) h).trans
    (ZMod.cast_natCast hd y))

end Spectrum

end
end
end Sampling
