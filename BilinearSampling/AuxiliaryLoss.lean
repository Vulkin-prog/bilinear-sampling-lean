module

public import BilinearSampling.ScaleCosts
public import BilinearSampling.CostAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing the logarithmic cost of the excluded terms -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


def rowBudget (N D : ℝ) (K : ℕ) := 4 * (overhead N)^(2*K) * D^2

theorem log_four (hn : Large N) : log (4*N^2) ≤ 4*log N := by
  rw [show 4*N^2 = (2*N)^2 by ring,log_pow]
  norm_num
  linarith [hn.log_two]

theorem auxiliary_cost {B : ℝ} (K : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {D R : ℝ}, 0 ≤ D → D ≤ log N ^ C → 0 ≤ R → R ≤ N^(-ε) →
    8*R*(rowBudget N D K)^2*log (4*N^2) ≤ (log N)^(-B) := by
  have hh : 0 < ε/4 := by positivity
  filter_upwards [large_atTop, absorb 512 (4*K) hh,log_below (4*C+1) hh,
    negative_power B (by positivity : 0 < ε/2)] with N hn ha hl hb
  intro D R hd hd' hr hr'
  have hp := hn.pos
  have hg := hn.lp
  have hv := overhead_pos N
  refine le_trans ?_ hb
  calc
    _ ≤ 8*N^(-ε)*(rowBudget N ((log N)^C) K)^2*(4*log N) := by
      have hw : 0 ≤ log (4*N^2) := log_nonneg (by nlinarith [hn.two])
      have hu := log_four hn
      unfold rowBudget
      gcongr
    _ = N^(-ε) * (512*overhead N^(4*K)) * (log N)^(4*C+1) := by
      rw [rpow_add hg,rpow_one, mul_comm 4 C,
        show C * 4 = C * ↑(4:ℕ) by norm_num,rpow_mul_natCast hg.le]
      unfold rowBudget
      rw [show 4*K = 2*K*2 by omega,pow_mul (overhead N)]
      ring
    _ ≤ N^(-ε) * N^(ε/4) * N^(ε/4) := by gcongr
    _ = _ := by
      rw [← rpow_add hp,← rpow_add hp]
      congr 1
      ring

end Descent

end
end
end Sampling
