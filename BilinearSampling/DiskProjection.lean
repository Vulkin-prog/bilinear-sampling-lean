module

public import BilinearSampling.CapMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The disk truncation and the correlation with the second colour -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

def disk (R : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ R then z else (↑(R/‖z‖) : ℂ)*z

theorem disk_norm (hr : 0 ≤ R) (z : ℂ) : ‖disk R z‖ = min R ‖z‖ := by
  by_cases hh : ‖z‖ ≤ R
  · rw [disk,ite_eq_left hh,min_eq_right hh]
  have hz := hr.trans_lt (lt_of_not_ge hh)
  rw [disk,ite_eq_right hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (div_nonneg hr hz.le),div_mul_cancel₀ _ hz.ne',min_eq_left (le_of_not_ge hh)]

theorem disk_distance {z w : ℂ} (hw : ‖w‖ ≤ R) : ‖disk R z - w‖ ≤ ‖z-w‖ := by
  by_cases hh : ‖z‖ ≤ R
  · rw [disk,ite_eq_left hh]
  have hr := (norm_nonneg w).trans hw
  have hz := hr.trans_lt (lt_of_not_ge hh)
  have he : (z * conj w).re ≤ ‖z‖ * R :=
    (Complex.re_le_norm _).trans (by rw [norm_mul,RCLike.norm_conj];gcongr)
  have hnorm := disk_norm hr z
  rw [min_eq_left (le_of_not_ge hh)] at hnorm
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hnorm,Complex.sq_norm,
    Complex.normSq_sub,Complex.normSq_eq_norm_sq,disk,ite_eq_right hh,mul_assoc,Complex.re_ofReal_mul]
  have hs : 0 ≤ 1 - R/‖z‖ := sub_nonneg.mpr (div_le_one_of_le₀ (le_of_not_ge hh) hz.le)
  have ht := mul_le_mul_of_nonneg_left he hs
  rw [show (1-R/‖z‖)*(‖z‖*R) = ‖z‖*R-R^2 by field_simp] at ht
  rw [Complex.normSq_eq_norm_sq z]
  linarith [sq_nonneg (‖z‖-R)]

def clip (R : ℝ) (V : Rows Q) : Rows Q := fun i y => disk R (V i y)

theorem clip_bound (hr : 0 ≤ R) (V : Rows Q) : Bounded (clip R V) R := by
  intro i y
  rw [clip,disk_norm hr]
  exact min_le_left ..

theorem clip_point (hr : 0 ≤ R) (V : Rows Q) (i : Moduli Q) (y : ZMod (num i)) :
    ‖clip R V i y‖ ≤ ‖V i y‖ := by
  rw [clip,disk_norm hr]
  exact min_le_right ..

theorem clip_distance (h : GridRows.Range N J Q M) (u : Choices Q) (V : Rows Q)
    (hw : Bounded W R) : sample M u (clip R V-W) ≤ sample M u (V-W) :=
  SampleBounds.sample_mono h u (fun i y => disk_distance (hw i y))

theorem sample_polarization (M : ℝ) (u : Choices Q) (V W : Rows Q) :
    sample M u (V-W) = sample M u V + sample M u W - 2*(pairing M u V W).re := by
  simp only [sample,samplePower,Pi.sub_apply,pairing,← Complex.ofReal_mul,
    Complex.div_ofReal_re,Complex.re_sum,Complex.sq_norm,Complex.normSq_sub,
    sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_div,Spectrum.target]
  ring

end Mixed

namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

theorem sample_two (h : GridRows.Range N J Q M) (u : Choices Q) (V W : Rows Q) :
    sample M u V ≤ 2*(sample M u (V-W) + sample M u W) := by
  have he := SampleBounds.difference h u V 0 W
  rw [sub_zero,SampleBounds.flip M u 0 W,sub_zero] at he
  exact he

theorem clip_correlation (h : GridRows.Range N J Q M) (u : Choices Q) (V Z : Rows Q)
    (hw : Bounded W R) :
    sample M u W ≤ 4*‖pairing M u Z (clip R V)‖ +
      6*sample M u (Z-W) + 4*sample M u (V-W) := by
  have h1 := sample_two h u W Z
  rw [SampleBounds.flip M u W Z] at h1
  have h2 := SampleBounds.difference h u Z (clip R V) W
  have h3 := sample_polarization M u Z (clip R V)
  have h4 := Complex.re_le_norm (pairing M u Z (clip R V))
  linarith [clip_distance h u V hw,sample_nn h.qp.le h.mp.le u (clip R V)]

end Mixed

end
end
end Sampling
