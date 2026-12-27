module

public import BilinearSampling.ShortInterval
public import BilinearSampling.Overhead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inverse phase estimate, uniformly in the order of the norm -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


open Filter Poles Arc

variable {q P h k : ℕ} [NeZero q] [NeZero P] {N : ℝ} {s : Finset ℤ}

theorem interval_inverse (hN : 1 ≤ N) (hs : Arc.Window N s)
    (hP : 10*N ≤ (P:ℝ)) (hq : q ≤ P) (hk : 2 ≤ k)
    (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) :
    gowersNorm k (K P s a h ξ) ≤
      2 * fee (2*P) * (q.divisors.card:ℝ) * (saving q h:ℝ)^(-exponent k) := by
  obtain ⟨u,l,rfl,hl⟩ := hs.eq_block hN
  rw [K_eq]
  exact interval_bound hq (by exact_mod_cast (show (2:ℝ)*l ≤ P by linarith)) u a h ξ hk

theorem inverse_finite (hN : 1 ≤ N) (hs : Arc.Window N s)
    (hP : 10*N ≤ (P:ℝ)) (hp : 2*(P:ℝ) ≤ N^4) (hq : q ≤ P) (hk : 2 ≤ k)
    (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ) :
    gowersNorm k (K P s a h ξ) ≤
      2 * overhead N^2 * (saving q h:ℝ)^(-exponent k) := by
  refine (interval_inverse hN hs hP hq hk a h ξ).trans (mul_le_mul_of_nonneg_right ?_
    (by positivity))
  have hu : (q:ℝ) ≤ N^4 := (Nat.cast_le.mpr hq).trans (by linarith)
  have he : (↑(2*P:ℕ):ℝ) ≤ N^4 := by push_cast;exact hp
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (fee_le he) (tau_le hu)
    (Nat.cast_nonneg _) (overhead_pos N).le) (by norm_num)

/-- Lemma 5.1. The conclusion holds at every integer order at least two.
Neither primality of the ambient modulus nor a reduced range for h is required. -/
theorem lemma_5_1 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {P q k : ℕ} [NeZero P] [NeZero q] {s : Finset ℤ},
    10*N ≤ (P:ℝ) → (P:ℝ) ≤ 400*N → (q:ℝ) ≤ 2*N → 2 ≤ k →
    Arc.Window N s → ∀ (a : (ZMod q)ˣ) (h : ℕ) (ξ : ℝ),
      gowersNorm k (K P s a h ξ) ≤ N^ε * (saving q h:ℝ)^(-exponent k) := by
  filter_upwards [eventually_ge_atTop (10:ℝ), absorb 2 2 hε] with
    N hn hb P q k _ _ s hl hu hq hk hs a h ξ
  have hn' : 1 ≤ N := by linarith
  have he : 2*(P:ℝ) ≤ N^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hn 3
    rw [pow_succ]
    nlinarith
  have hp : q ≤ P := by exact_mod_cast (show (q:ℝ) ≤ P by linarith)
  exact (inverse_finite hn' hs hl he hp hk a h ξ).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))

end
end
end Sampling
