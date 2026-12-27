module

public import BilinearSampling.ClassTranslate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of reading an expansion on a long interval in a single row -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {p : Plan}

variable {x y z c i : ℤ}

/-- Representation after every outside translation. The window need
only lie inside the translated support. -/
def Visible (N J Q : ℝ) (p : Plan) (s : Finset ℕ) (A : ℕ → ℂ) (C : ℝ) :=
  0 ≤ C ∧ ∀ t : ℤ, ∀ I : Finset ℤ, Window N I → (∀ n ∈ I, n+t ∈ domain s) →
    Shows N J Q p I (fun n => A (n+t).toNat) C

namespace Visible

theorem extend (hv : Visible N J Q p s A C) (he : ∀ n ∈ s, A n = B n) (hc : C ≤ D) :
    Visible N J Q p s B D :=
  ⟨hv.1.trans hc,fun t I hi hu =>
    (hv.2 t I hi hu).extend (fun n hn => he _ (mem_domain.mp (hu n hn)).2) hc⟩

theorem add (ha : Visible N J Q p s A C) (hb : Visible N J Q p s B D) :
    Visible N J Q p s (A+B) (C+D) :=
  ⟨add_nonneg ha.1 hb.1,fun t I hi hu => (ha.2 t I hi hu).add (hb.2 t I hi hu)⟩

theorem sub (ha : Visible N J Q p s A C) (hb : Visible N J Q p s B D) :
    Visible N J Q p s (A-B) (C+D) :=
  ⟨add_nonneg ha.1 hb.1,fun t I hi hu => (ha.2 t I hi hu).sub (hb.2 t I hi hu)⟩

theorem scale (z : ℂ) (ha : Visible N J Q p s A C) :
    Visible N J Q p s (z • A) (‖z‖ * C) :=
  ⟨mul_nonneg (norm_nonneg _) ha.1,fun t I hi hu => (ha.2 t I hi hu).scale z⟩

theorem sum (u : Finset α) (F : α → ℕ → ℂ) (R : α → ℝ)
    (h : ∀ i ∈ u, Visible N J Q p s (F i) (R i)) :
    Visible N J Q p s (∑ i ∈ u, F i) (∑ i ∈ u, R i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).1,fun t I hi hu => ?_⟩
  exact (Shows.sum u (fun i n => F i (n+t).toNat) R
    (fun i he => (h i he).2 t I hi hu)).agree (fun _ _ => by simp)

theorem translate (ha : Visible N J Q p s A C) (hi : Interval s) (hu : Window N I) (t : ℤ) :
    Shows N J Q p I (fun n => zeroExt s A (n+t)) C := by
  let U := I.filter fun z => z+t ∈ domain s
  have hw := hi.cut hu t
  have hv := ha.2 t U hw fun _ h => (mem_filter.mp h).2
  refine (hv.restrict hw I).agree (fun n hn => ?_)
  simp only [trim,U,mem_filter,hn,true_and,zeroExt]

theorem row (ha : Visible N J Q p s A C) (h : GridRows.Range N J Q M) (hs : Span N s)
    (hi : Interval s) (hu : Window N I) (i : Moduli Q) :
    Shows N J Q p I (fun z : ℤ => rows Q J s A i z) (11*C) := by
  obtain ⟨c,hc⟩ := outer_align h hs i hu
  let f := fun a (z : ℤ) => zeroExt s A (z+(c+a)*num i)
  have he := Shows.sum (turns J) f (fun _ => C) (fun a _ =>
    ha.translate hi hu ((c+a)*num i))
  refine (he.scale (J:ℂ)⁻¹).extend (fun z hz => ?_) ?_
  · simpa [rows,f] using ((hc z hz).row A).symm
  · rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg h.jp.le,sum_const,nsmul_eq_mul,
      inv_mul_le_iff₀ h.jp]
    exact (mul_le_mul_of_nonneg_right (turn_count h.j) ha.1).trans_eq (by ring)

end Visible

end Expansion

end
end
end Sampling
