module

public import BilinearSampling.SelectionModes
public import BilinearSampling.HarmonicFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of all nonprincipal sampling modes -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {q p h n : ℕ} [NeZero q] {Q σ : ℝ}

theorem saving_rpow (q h : ℕ) [NeZero q] (hσ : 0 ≤ σ) :
    (saving q h:ℝ)^(-σ) ≤ ((heavy q:ℝ)/q)^σ * (q.gcd h:ℝ)^σ := by
  have hs : (0:ℝ) < saving q h := Nat.cast_pos.mpr saving_pos
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, ← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hσ
  rw [inv_le_iff_one_le_mul₀ hs, ← mul_div_right_comm, mul_comm _ (saving q h:ℝ), ← mul_div_assoc, le_div_iff₀ hq, one_mul]
  exact_mod_cast saving_lower q h

end Poles
namespace Selection

open Arc Poles

variable {q d i : ℕ} [NeZero q] {M N J Q H σ : ℝ} {s : Finset ℤ}

theorem mode_bound (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hu : σ ≤ 1)
    (hb : ∀ h : ZMod q, h ≠ 0 →
      ‖response s (-a) B h‖ ≤ R * (saving q h.val:ℝ)^(-σ)) :
    ‖center M s a B‖ ≤ R * ((heavy q:ℝ)/q)^σ *
      (2 * ((q.divisors.card:ℝ) * (1 + log q))) := by
  rw [center_fourier]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (weighted_mass (start q M)
      (segment M (2*M)).card hu) (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun h hh => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((hb h (ne_of_mem_erase hh)).trans
    (mul_le_mul_of_nonneg_left (saving_rpow q h.val hσ) hR)) (norm_nonneg _)).trans_eq (by ring)

end Selection

namespace Selection

open Arc Poles

variable {q d i : ℕ} [NeZero q] {M N J Q H σ : ℝ} {s : Finset ℤ}

theorem phi_price (hq : (q:ℝ) ≤ N^4) :
    2 * ((q.divisors.card:ℝ) * (1 + log q)) ≤ overhead N ^ 2 := by
  have ht := tau_le hq
  have hh := fee_le hq
  have hm := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  unfold fee at hh
  rw [sq]
  calc
    _ = (q.divisors.card:ℝ) * (2 * (1 + log q)) := by ring
    _ ≤ _ := mul_le_mul ht (by linarith) (by positivity) (overhead_pos _).le

theorem vn_bound {P k : ℕ} [NeZero P] (hN : 1 ≤ N) (hs : Window N s)
    (hP : 10*N ≤ (P:ℝ)) (hp : 2*(P:ℝ) ≤ N^4) (hq : q ≤ P) (hk : 2 ≤ k)
    (M : ℝ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) (ξ : ℝ)
    {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ h : ZMod q, h ≠ 0 →
      ‖response s (-a) B h‖ ≤ R * gowersNorm k (K P s (-a) h.val ξ)) :
    ‖center M s a B‖ ≤ R * (2 * overhead N^4) * ((heavy q:ℝ)/q)^exponent k := by
  have hx : 0 ≤ exponent k := by unfold exponent; positivity
  have hu : exponent k ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hl : (q:ℝ) ≤ N^4 := (Nat.cast_le.mpr hq).trans (by linarith)
  refine (mode_bound M s a B (R := R * (2 * overhead N^2)) (by positivity) hx hu
    (fun h hn => (hb h hn).trans ((mul_le_mul_of_nonneg_left
    (inverse_finite hN hs hP hp hq hk (-a) h.val ξ) hR).trans_eq (mul_assoc _ _ _).symm))).trans ?_
  exact (mul_le_mul_of_nonneg_left (phi_price hl) (by positivity)).trans_eq (by ring)
end Selection

end
end
end Sampling
