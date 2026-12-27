module

public import BilinearSampling.SelectionModes
public import BilinearSampling.ArrayRange
public import BilinearSampling.HarmonicFrequency
public import FreeNumerator.Free
public import FreeNumerator.UnitBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier expansion of the lifted sampling density -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Incidence

open Shift Spectrum GridRows Arc Selection
open FreeNumerator (Segment box freeMax denom Ksum recPhase l2)

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {X ε : ℝ} {β : ℕ → ℂ}

def regular (M Q : ℝ) (q : ℕ) (n : ℕ) : ℝ :=
  if n.Coprime q then Q/M * (segment M (2*M)).card / q else 0

def residualCount (M Q : ℝ) (u : (ZMod q₀)ˣ) (n : ℕ) :=
  Spectrum.density M Q u n - regular M Q q₀ n

def freq (u : (ZMod q₀)ˣ) (h : ZMod q₀) := (h * (-u).val).val

theorem denom_freq (u : (ZMod q₀)ˣ) (h : ZMod q₀) :
    denom q₀ (freq u h) = denom q₀ h.val := by
  have he : freq u h ≡ (-u).val.val * h.val [MOD q₀] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by
      simp only [freq, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm])
  have hc := ZMod.val_coe_unit_coprime (-u)
  unfold denom
  rw [Nat.gcd_comm q₀,he.gcd_eq,Nat.gcd_comm,hc.gcd_mul_left_cancel_right]

omit [NeZero q₀] in
theorem singleton (M Q : ℝ) (u : (ZMod q₀)ˣ) (n : ℕ) :
    (residualCount M Q u n:ℂ) =
    ((Q:ℂ)/M) * center M {(n:ℤ)} u (fun _ => 1) := by
  simp only [residualCount, Spectrum.density, regular, center, sampled, coprimeSum, sum_filter,
    sum_singleton, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Complex.ofReal_natCast, Int.cast_natCast, target, ZMod.isUnit_iff_coprime, mul_sub]
  congr 1
  · congr 1
    exact sum_congr rfl fun m _ => by
      by_cases he : u.val * (m:ZMod q₀)⁻¹ = n <;> simp [he, eq_comm (a := (n:ZMod q₀))]
  · split_ifs <;> ring

theorem expansion (M Q : ℝ) (u : (ZMod q₀)ˣ) (X : ℝ) (β : ℕ → ℂ) :
    ∑ n ∈ box X, β n * residualCount M Q u n =
      ((Q:ℂ)/M) * ∑ h ∈ univ.erase (0:ZMod q₀),
        coef (start q₀ M) (segment M (2*M)).card h *
          Ksum β q₀ (freq u h) (box X) := by
  simp only [singleton,center_fourier,response,sum_singleton,one_mul,Int.cast_natCast,
    ZMod.isUnit_iff_coprime,Ksum,recPhase,FreeNumerator.ch,dite_eq_right (NeZero.ne q₀),
    freq,ZMod.natCast_zmod_val,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Incidence

end
end
end Sampling
