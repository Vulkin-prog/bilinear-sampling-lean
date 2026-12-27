module

public import BilinearSampling.RemovedPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using the first colour to bound the diagonal on the large spectral subspace -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

namespace Third
variable (hc : Third N J Q M Λ ρ s u Y Z E F G A g B)
include h hc

variable (hroom : Room J Q (Q/M) Λ ρ⁻¹)
include hs hl hi hq hh hn hroom

theorem removed_mean :
    mean N s (fun n => square B n * field (T Q J s F) n) ≤ Λ^229/J^2 := by
  have ht := hl.pos
  have hj := h.jp
  have he := hc.first.local_weight (b := square B) h hs hl hi hq hh hn
    (by positivity) (fun _ _ => sq_nonneg _) (fun _ hn' => hc.large_sup h hs hl hn')
    (fun n _ hy => by rw [square,hc.cut.image_lives n (Set.disjoint_left.mp hc.outer hy),norm_zero];norm_num)
  rw [mean_square] at he
  have h1 : power N s B/J ≤ Λ^148/J^2 :=
    (div_le_div_of_nonneg_right (hc.removed_energy h hs hl hi hq hh hn hroom) hj.le).trans_eq (by ring)
  have h2 : Λ^89*J^11/J^20 ≤ Λ^148/J^2 := by
    refine le_trans (b := Λ^89/J^9) (le_of_eq (by field_simp)) ?_
    have := h.j
    have := hl.one
    gcongr <;> norm_num
  have h3 : 2*Λ^228 ≤ Λ^229 := hl.pay (by norm_num) _
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (pow_nonneg ht.le 80)).trans
    ((le_of_eq (by ring)).trans (div_le_div_of_nonneg_right h3 (sq_nonneg _))))

theorem removed_weight :
    ρ^2 * mean N s (fun n => square B n * lifted (double Q J s F G) n) ≤ Λ^249/J^2 := by
  have hr := hc.last.pos
  have ht := hl.pos
  have h1 (n : ℕ) :
      ρ^2*lifted (double Q J s F G) n ≤ Λ^20 * field (T Q J s F) n := by
    rw [field,lifted,lifted,← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) h.qp.le
    exact (mul_le_mul_of_nonneg_left (hc.second.double_dom h hs hl i n F)
      (sq_nonneg ρ)).trans_eq (by field_simp)
  have hm := mul_le_mul_of_nonneg_left (hc.removed_mean h hs hl hi hq hh hn hroom) (pow_nonneg ht.le 20)
  refine le_trans ?_ (hm.trans_eq (by ring : Λ^20*(Λ^229/J^2) = Λ^249/J^2))
  rw [← mean_mul,← mean_mul]
  refine mean_le h.np.le fun n _ => ?_
  rw [mul_left_comm,mul_left_comm (Λ^20)]
  exact mul_le_mul_of_nonneg_left (h1 n) (sq_nonneg _)

omit hroom in
theorem last_weight :
    ρ^2 * mean N s (fun n => square A n * lifted (double Q J s F G) n) ≤ Λ^489/J^2 := by
  have hr := hc.last.pos
  have ht := hl.pos
  have hm := mul_le_mul_of_nonneg_left
    (hc.first.double_mean h hs hl hi hq hh hn hc.second hc.pair) (pow_nonneg ht.le 14)
  refine le_trans ?_ (hm.trans_eq (by ring : Λ^14*(Λ^475/J^2) = Λ^489/J^2))
  rw [← mean_mul,← mean_mul]
  refine mean_le h.np.le fun n _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Mixed.lifted_nn h.qp.le (double_nn h s F G) n)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc.last.bound n) 2)
    (sq_nonneg ρ)).trans_eq (by field_simp)

end Third
end Three

end
end
end Sampling
