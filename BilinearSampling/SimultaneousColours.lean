module

public import BilinearSampling.RandomArray
public import BilinearSampling.ColourPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single affine draw for all classes -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Colour

variable {N J Q M R C B : ℝ} {d q k n l P : ℕ} {D s : Finset ℕ}
  {A : ℕ → ℂ} {Ω : Type} [Fintype Ω]

open PrimeVariance Spectrum GridRows

variable {Y : Ω → ℕ → ℂ} [NeZero q]

theorem row_sub (q : ℕ) (J : ℝ) (s : Finset ℕ) (A B : ℕ → ℂ) :
    row q J s (A-B) = row q J s A - row q J s B := by
  funext y
  simp only [row, Pi.sub_apply,sum_sub_distrib,mul_sub]

theorem band_sub (D : Finset ℕ) (V W : ZMod q → ℂ) :
    band D (V-W) = band D V - band D W := by
  funext x
  simp only [Spectrum.band,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]

theorem T_sub (Q J : ℝ) (s : Finset ℕ) (A B : ℕ → ℂ) :
    T Q J s (A-B) = T Q J s A - T Q J s B := by
  funext i
  simp only [T,rows,Spectrum.residual,Pi.sub_apply,row_sub,band_sub]

theorem exposure_nn (h : GridRows.Range N J Q M) (A : ℕ → ℂ) (a : Choices Q) :
    0 ≤ exposure M J s A a :=
  div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ =>
    div_nonneg (mass_nn _ _) h.jp.le) h.mp.le) h.qp.le

def budget (k : ℕ) (N J : ℝ) := 16 * (k:ℝ)^2 * overhead N^3 / J

theorem allowance {e p : ℝ} (he : 0 ≤ e) (hj : 0 < J)
    (k : ℕ) (N : ℝ) :
    k * (2*(2*k/J * e + 4*overhead N^3 * (2*k) /J * p)) ≤ budget k N J * (p+e) := by
  have ht := one_le_pow₀ (overhead_one N) (n := 3)
  have hc : 0 ≤ (4*overhead N^3-1) * ((k:ℝ)^2 * e) / J :=
    div_nonneg (mul_nonneg (by linarith) (by positivity)) hj.le
  unfold budget
  simp only [div_eq_mul_inv] at *
  linarith

variable [Fact P.Prime]

theorem simultaneous (h : GridRows.Range N J Q M) (hs : Span N s)
    (hP : N < (P:ℝ)) (hk : 0 < k) (hp : k ≤ P)
    (A : ℕ → ℂ) (a : Choices Q) :
    ∃ w : ZMod P × ZMod P, ∀ i : Fin k,
      sample M a (T Q J s (restrict k i w A) - T Q J s A) ≤
        budget k N J * (power N s A + exposure M J s A a) := by
  let f := fun (i : Fin k) (w : ZMod P × ZMod P) =>
    sample M a (T Q J s (restrict k i w A) - T Q J s A)
  have he (i : Fin k) : (𝔼 w, f i w) ≤
      2 * (2*k/J * exposure M J s A a + 4*overhead N^3 * (2*k)/J * power N s A) := by
    have hu := class_orthogonal hs hP hk hp i.isLt
    simp only [f,← T_sub,restriction hk i.isLt]
    exact hu.sample h A a
  obtain ⟨w,hw⟩ := choose f (fun _ _ => sample_nn h.qp.le h.mp.le _ _) he
  exact ⟨w,fun i => (hw i).trans
    (allowance (exposure_nn h _ _) h.jp _ _)⟩

end Colour

end
end
end Sampling
