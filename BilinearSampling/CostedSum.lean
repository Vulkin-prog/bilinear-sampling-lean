module

public import BilinearSampling.RepeatedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite linear combinations with separate costs at each order -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Repeated

open Shift GridRows Spectrum Arc Poles Selection

variable {N J Q M R C : ℝ} {d q k n l : ℕ} [NeZero q] {D s : Finset ℕ}
  {A : ℕ → ℂ} {I U : Finset ℤ} {V : ZMod q → ℂ}

variable {K : Finset ℕ} {u v w : ℕ → ℝ} {F G : ℤ → ℂ}

def trim (U : Finset ℤ) (F : ℤ → ℂ) (n : ℤ) := if n ∈ U then F n else 0

def feeAt (k : ℕ) (C : ℝ) (j : ℕ) := if j = k then C else 0

/-- A finite expression on I. A comparison may use an arbitrary finite
set K of orders. Costs are normalized to two active columns. Each
missing averaging variable saves a factor J in the change of measure. -/
inductive Expression (N J Q : ℝ) (I : Finset ℤ) (K : Finset ℕ) :
    (ℤ → ℂ) → (ℕ → ℝ) → Prop
  | empty : Expression N J Q I K 0 0
  | term {k : ℕ} {X Y : Column} {U : Finset ℤ} {C : ℝ} (ξ : ℝ)
      (hk : k+3 ∈ K) (hU : Window N U) (hx : Admits N J Q k X) (hy : Admits N J Q k Y)
      (hc : Price N X Y (C * J^(1-X.width) * J^(1-Y.width))) :
      Expression N J Q I K (trim U (Shift.product X Y ξ)) (feeAt (k+3) C)
  | add {F G : ℤ → ℂ} {u v : ℕ → ℝ} (hf : Expression N J Q I K F u)
      (hg : Expression N J Q I K G v) : Expression N J Q I K (F+G) (u+v)
  | scale {F : ℤ → ℂ} {u : ℕ → ℝ} (c : ℂ) (hf : Expression N J Q I K F u) :
      Expression N J Q I K (c • F) (‖c‖ • u)
  | extend {F G : ℤ → ℂ} {u v : ℕ → ℝ} (hf : Expression N J Q I K F u)
      (he : ∀ n ∈ I, F n = G n) (hu : ∀ j ∈ K, u j ≤ v j) : Expression N J Q I K G v

theorem Expression.nonneg (h : Scales N J Q) (he : Expression N J Q I K F u)
    (hk : k ∈ K) : 0 ≤ u k := by
  induction he with
  | empty => exact le_rfl
  | term _ _ _ hx hy hc =>
    unfold feeAt
    split_ifs
    · have hj := zero_lt_one.trans_le h.j
      exact nonneg_of_mul_nonneg_left
        (nonneg_of_mul_nonneg_left (hc.nonneg h hx hy) (by positivity)) (by positivity)
    · exact le_rfl
  | add _ _ h g => exact add_nonneg h g
  | scale _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | extend _ _ hu ih => exact ih.trans (hu k hk)

theorem Expression.sum {ι : Type*} (s : Finset ι) (F : ι → ℤ → ℂ) (u : ι → ℕ → ℝ)
    (h : ∀ j ∈ s, Expression N J Q I K (F j) (u j)) :
    Expression N J Q I K (∑ j ∈ s, F j) (∑ j ∈ s, u j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact .empty
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih (fun _ hx => h _ (mem_insert_of_mem hx)))

theorem intersect (hi : Window N I) (hu : Window N U) : Window N (I ∩ U) := by
  constructor
  · exact fun _ hh => hi.size _ (mem_inter.mp hh).1
  · intro x hx y hy z h1 h2
    exact mem_inter.mpr ⟨hi.between _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 _ h1 h2,
      hu.between _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2 _ h1 h2⟩

omit [NeZero q] in
theorem center_trim (M : ℝ) (a : (ZMod q)ˣ) (I U : Finset ℤ) (F : ℤ → ℂ) :
    center M I a (trim U F) = center M (I ∩ U) a F := by
  have he (p : ℤ → Prop) [DecidablePred p] :
      (∑ n ∈ I with p n, trim U F n) = ∑ n ∈ I ∩ U with p n, F n := by
    unfold trim
    rw [← sum_filter]
    congr 1
    ext x
    simp [and_assoc,and_comm]
  unfold center sampled coprimeSum
  simp only [he]

end Repeated

end
end
end Sampling
