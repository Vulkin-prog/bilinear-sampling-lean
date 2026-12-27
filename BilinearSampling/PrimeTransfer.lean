module

public import BilinearSampling.LostTerms
public import BilinearSampling.AbsoluteRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting the class that maximizes the sampled error -/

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


variable [NeZero q]

def excluded (M N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (p : ℕ) :=
  (∑ m ∈ segment M (2*M), peak (box N) (lost p m (entry N D A a m))^2)/M

theorem excluded_mean (hr : 0 ≤ R) (hn : 0 < N) (hm : 0 < M) (ht : 1 ≤ T)
    (ht' : 4*M*N ≤ T)
    (h : ∀ m : ℕ, ∑ n ∈ box N, ‖entry N D A a m n‖ ≤ U) :
    ∑ p ∈ factors R, log p * excluded M N D A a p ≤ 2*U^2 * log T := by
  have hh (m : ℕ) (hm' : m ∈ segment M (2*M)) :
      ∑ p ∈ factors R, log p * peak (box N) (lost p m (entry N D A a m))^2 ≤
        U^2 * log T := by
    refine lost_charge hr (segment_pos hm') ht (fun n hn' => ?_) (h m)
    have h1 := ((mem_segment hm.le (by positivity)).mp hm').2
    have h2 := ((FreeNumerator.mem_box hn.le).mp hn').2
    refine ⟨segment_pos (show n ∈ segment N (2*N) from hn'),?_⟩
    rw [Nat.cast_mul]
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans
      (le_trans (le_of_eq (by ring)) ht')
  simp only [excluded,← mul_div_assoc,← sum_div,mul_sum]
  rw [div_le_iff₀ hm,sum_comm]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hl := log_nonneg ht
  exact (mul_le_mul_of_nonneg_right (segment_count (by positivity)) (by positivity)).trans_eq
    (by ring)

theorem one_lift [NeZero p] (hm : 0 < M) (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    byClass M (box N) A (scaled D N) a ≤
    2 * (E M N D A (q*p) + excluded M N D A a p) := by
  have he (m : ℕ) : entry N D A a m - masked p N D A a m = lost p m (entry N D A a m) := by
    ext n
    simp only [Pi.sub_apply,lost,masked]
    split <;> simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (lifted (r := p) hm N D A a) le_rfl) (by norm_num : (0:ℝ) ≤ 2))
  rw [byClass,excluded,← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun m _ => ?_) hm.le
  rw [← he]
  exact peak_split _ _ _

/-- The maximizing class is chosen once at level q, before averaging
over p. The new class may then depend on p. -/
theorem prime_transfer (hr : 0 < R)
    (hp : R/2 ≤ ∑ p ∈ factors R, log p) (hn : 0 < N) (hm : 0 < M) (ht : 1 ≤ T)
    (ht' : 4*M*N ≤ T)
    (h : ∀ a : (ZMod q)ˣ, ∀ m : ℕ, ∑ n ∈ box N, ‖entry N D A a m n‖ ≤ U) :
    R * E M N D A q ≤
      4 * (∑ p ∈ factors R, log p * E M N D A (q*p)) + 8*U^2*log T := by
  have he := E_nn hm.le N D A q
  obtain ⟨a,ha⟩ := best_at (fun a : (ZMod q)ˣ => byClass M (box N) A (scaled D N) a)
  have heq : E M N D A q = byClass M (box N) A (scaled D N) a :=
    (E_eq ..).trans ha
  have hg (p : ℕ) (hp' : p ∈ factors R) :
      log p * E M N D A q ≤ 2 * (log p * E M N D A (q*p) + log p * excluded M N D A a p) := by
    have hpr := ((mem_factors hr.le).mp hp').1
    have : NeZero p := ⟨hpr.pos.ne'⟩
    exact (mul_le_mul_of_nonneg_left (heq.le.trans (one_lift hm N D A a))
      (prime_log hpr)).trans_eq (by ring)
  have h1 := sum_le_sum hg
  rw [← sum_mul,← mul_sum,sum_add_distrib] at h1
  have h2 := (mul_le_mul_of_nonneg_right hp he).trans h1
  linarith [excluded_mean hr.le hn hm ht ht' (h a)]

end Descent

end
end
end Sampling
