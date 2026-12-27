module

public import BilinearSampling.PrimeMask
import PrimeResidues.SmallTwists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unconditional Siegel–Walfisz input for the prime indicator -/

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


open Residues

private theorem to_slice (hn : 0 ≤ N) (ht : t ∈ cuts (box N)) :
    ∃ I : Set ℝ, I.OrdConnected ∧ primes t = PrimePairs.slice N I := by
  obtain ⟨hs,hi⟩ := mem_cuts.mp ht
  rcases t.eq_empty_or_nonempty with h|h
  · exact ⟨∅,Set.ordConnected_empty,by simp [primes,PrimePairs.slice,h]⟩
  let l := t.min' h
  let u := t.max' h
  refine ⟨Set.Icc (l:ℝ) (u:ℝ),Set.ordConnected_Icc,?_⟩
  ext p
  simp only [primes,mem_filter,PrimePairs.slice,Residues.Hyperbola.mem_primes
    (by positivity : 0 ≤ 4*N),Set.mem_Icc,Nat.cast_le]
  constructor
  · rintro ⟨hp,hp'⟩
    exact ⟨⟨hp',((FreeNumerator.mem_box hn).mp (hs hp)).2.trans (by linarith)⟩,
      min'_le _ _ hp,le_max' _ _ hp⟩
  · rintro ⟨⟨hp,_⟩,hl,hr⟩
    exact ⟨hi _ (min'_mem _ h) _ (max'_mem _ h) p hl hr,hp⟩

/-- Since p > N, at most one prime p in the long interval can divide
a positive integer not exceeding 2N. Thus the loss exponent κ is zero. -/
theorem prime_siegel : SiegelWalfisz (fun _ => prime) := by
  refine ⟨0,le_rfl,fun B C hb hc => ?_⟩
  obtain ⟨K,hK,hs⟩ := Distribution.small_twists hc hb
  refine ⟨K,hK,?_⟩
  filter_upwards [large_atTop,hs] with N hn hh
  intro s hs' hs'' l hl hl' χ _ hχ t ht
  obtain ⟨I,hi,he⟩ := to_slice hn.pos.le ht
  have hw := hh N (rpow_le_self_of_one_le hn.one (by norm_num)) I hi l χ hχ hl'
  rw [Distribution.enlarged, Distribution.primeNorm,← he] at hw
  refine (remove_one hn.pos.le hs' hs'' (mem_cuts.mp ht).1 χ).trans ?_
  refine ((add_le_add le_rfl hn.lo).trans hw).trans_eq ?_
  rw [rpow_zero,rpow_neg hn.lp.le]
  ring

end PrimeApplication

end
end
end Sampling
