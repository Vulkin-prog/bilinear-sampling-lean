module

public import BilinearSampling.CostPlan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Invariance of the one-block prices under conjugation -/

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

def bar (F : ℤ → ℂ) (n : ℤ) := conj (F n)
def mirror (X : Column) : Column :=
  ⟨X.a,X.b,bar X.f,bar X.g,X.width,X.cost,bar X.value⟩

theorem uniform_bar (h : Uniform N F C) : Uniform N (bar F) C :=
  fun n hn => by rw [bar,Complex.norm_conj]; exact h n hn

theorem pay_bar (h : Pay N F C) : Pay N (bar F) C := by
  cases h with
  | sup he => exact .sup (uniform_bar he)
  | two he => exact .two (by simpa only [ltwo,bar,Complex.norm_conj] using he)

theorem tail_bar {u : Slice} (h : Tail N J Q k C u) :
    Tail N J Q k C (fun n r => conj (u n r)) := by
  induction h with
  | weight hw => exact .weight (fun r hr => by rw [Complex.norm_conj]; exact hw r hr)
  | more ha hf _ ih =>
    simp only [Pi.mul_apply,map_mul]
    exact .more ha (uniform_bar hf) ih

theorem admit_bar (h : Admits N J Q k X) : Admits N J Q k (mirror X) := by
  cases h with
  | none =>
    have he : bar 1 = 1 := by funext n; simp [bar]
    rw [show mirror blank = blank by simp [blank,mirror,he]]
    exact .none
  | @some a b u C f g ha hb hu =>
    have he : mirror (rowBlock Q a b f g C u) =
        rowBlock Q a b (bar f) (bar g) C (fun n r => conj (u n r)) := by
      simp only [mirror,rowBlock]
      unfold bar
      simp only [map_mul,map_inv₀,Complex.conj_ofReal,map_sum]
    rw [he]
    exact .some _ _ ha hb (tail_bar hu)

theorem Represents.mirror {u : Column → ℝ → Prop}
    (ho : ∀ X c, u X c → u (Expansion.mirror X) c)
    (h : Represents N J Q k u F C) : Represents N J Q k u (bar F) C := by
  obtain ⟨X,hx,he,rfl⟩ := h
  exact ⟨_,admit_bar hx,ho _ _ he,rfl⟩

theorem triple_bar {o : Bool} (h : Triple N J Q o X) : Triple N J Q o (mirror X) := by
  cases h with
  | @make a b c f g u W C ha hb hc hs hf hg hg' hu hu' hw hw' =>
    have he : mirror (rowBlock Q a b f g (J^2*C) (Shift.factor c u*W)) =
        rowBlock Q a b (bar f) (bar g) (J^2*C)
          (Shift.factor c (bar u) * fun n r => conj (W n r)) := by
      simp only [mirror,rowBlock]
      unfold bar
      simp only [map_mul,map_inv₀,Complex.conj_ofReal,map_sum,Pi.mul_apply,Shift.factor]
    rw [he]
    exact .make ha hb hc hs (by simpa only [ltwo,bar,Complex.norm_conj] using hf)
      (by simpa only [ltwo,bar,Complex.norm_conj] using hg) (uniform_bar hg')
      (by simpa only [ltwo,bar,Complex.norm_conj] using hu) (uniform_bar hu') (tail_bar hw) hw'

theorem Fits.bar (h : Fits N J Q p F C) : Fits N J Q p (Expansion.bar F) C := by
  have hs : ∀ X c, SimpleCost N X c → SimpleCost N (mirror X) c := by
    rintro X c ⟨x,y,hf,hg,he⟩
    exact ⟨x,y,pay_bar hf,uniform_bar hg,he⟩
  have ht : ∀ X c, FirstCost N X c → FirstCost N (mirror X) c := by
    rintro X c ⟨hn,x,y,hf,hg,he⟩
    exact ⟨hn,x,y,pay_bar hf,pay_bar hg,he⟩
  have hu : ∀ X c, SecondCost N X c → SecondCost N (mirror X) c := by
    rintro X c ⟨x,y,z,hf,hg,hh,he⟩
    exact ⟨x,y,z,pay_bar hf,pay_bar hg,uniform_bar hh,he⟩
  refine ⟨h.1,?_⟩
  cases p
  · exact Represents.mirror hs h.2
  · obtain ⟨he,hf⟩ := h.2
    exact ⟨he.mirror hu,hf.imp (Represents.mirror hs) (Represents.mirror ht)⟩

  · have hu' : ∀ X c, Relative N J X c → Relative N J (mirror X) c :=
      fun X _ he => hs X _ he
    obtain ⟨hj,hh⟩ := h.2
    exact ⟨hj,hh.imp (Represents.mirror hu') (And.imp_right (Represents.mirror hu'))⟩

  · obtain ⟨hj,⟨X,hx,hX⟩,hl⟩ := h.2
    refine ⟨hj,⟨mirror X,?_,by rw [← hX];rfl⟩,?_⟩
    · rcases hx with ⟨he,hx⟩|⟨he,hx⟩
      · exact Or.inl ⟨he,triple_bar hx⟩
      · exact Or.inr ⟨admit_bar he,hu _ _ hx⟩
    · rcases hl with h1|⟨he,Y,hy,ey⟩
      · exact Or.inl (h1.mirror hs)
      · exact Or.inr ⟨he,mirror Y,triple_bar hy,by rw [← ey];rfl⟩

end Expansion

end
end
end Sampling
