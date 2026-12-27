module

public import BilinearSampling.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Identification of the full maximal prime error -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace PrimeApplication

open Descent Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}

variable {d₀ : ℕ} {B₀ : ℝ}


def ones : Descent.Weights := fun _ _ _ _ => 1

theorem ones_admissible (hn : Large N) (hm : 0 < M) (Y : ℝ) :
    Admissible Y M (log (2*N)^1) ones := by
  intro q hq hq' a
  have hc : 2 ≤ log (2*N) :=
    (show (2:ℝ) ≤ log N by linarith [hn.log]).trans (log_le_log hn.pos (by linarith [hn.pos]))
  simp only [ones,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,pow_one]
  exact (segment_count (by positivity)).trans
    ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_left hc hm.le))

def primeRow [NeZero q] (M N : ℝ) (a : (ZMod q)ˣ) :=
  ∑ m ∈ segment M (2*M) with m.Coprime q,
    (cuts (box N)).sup' (cuts_nonempty _) (deviation a m)

def primeError (Y M N : ℝ) := ∑ q ∈ upto Y, worst (fun _ _ => primeRow M N) q

variable [NeZero q]

theorem off_unit (hm : ¬m.Coprime q) (a : (ZMod q)ˣ) (N : ℝ) :
    rawPeak N 1 prime a m = 0 := by
  refine le_antisymm (peak_le fun t _ => ?_) (peak_nn _ _)
  have he := discrepancy_nonunit 1 1 t prime a hm
  simp only [discrepancy,Complex.ofReal_one,inv_one,one_mul] at he
  rw [he,norm_zero]

theorem prime_row_eq (hn : 0 ≤ N) (hq : (q:ℝ) ≤ N) (a : (ZMod q)ˣ) (M : ℝ) :
    Descent.weighted M N 1 prime ones a = primeRow M N a := by
  simp only [Descent.weighted,ones,norm_one,one_mul,primeRow]
  refine Eq.trans (sum_filter_of_ne (p := fun m => m.Coprime q) ?_).symm ?_
  · intro m _ hn'
    exact Classical.byContradiction fun hm => hn' (off_unit hm a N)
  refine sum_congr rfl fun m hm => ?_
  unfold rawPeak peak
  apply sup'_congr _ rfl
  exact fun t ht => exact_count hn hq a (mem_filter.mp hm).2 (mem_cuts.mp ht).1

theorem prime_error_eq (hn : 0 ≤ N) (hy : 0 ≤ Y) (hc : Y ≤ N) (M : ℝ) :
    bilinear Y M N 1 prime ones = primeError Y M N := by
  refine sum_congr rfl fun q hq => ?_
  have : NeZero q := ⟨(upto_pos hq).ne'⟩
  rw [worst_eq,worst_eq]
  exact congrArg best (funext fun a => prime_row_eq hn (((mem_upto hy).mp hq).2.trans hc) a M)

end PrimeApplication

end
end
end Sampling
