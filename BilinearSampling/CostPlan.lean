module

public import BilinearSampling.CostArray
public import BilinearSampling.TripleControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single-block bounds and the order used to compare each pair -/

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

/-- The first three rules use order k+3, orders 3 and 4, or orders 5 and 6.
In the last case R bounds each of the four normalized moving factors.
The final rule is the three-position refinement for Section 9. -/
inductive Plan
  | fixed (k : ℕ)
  | paired
  | graded (R : ℝ)
  | three
  deriving DecidableEq

def Plan.orders : Plan → Finset ℕ
  | .fixed k => {k+3}
  | .paired => {3,4}
  | .graded _ => {5,6}
  | .three => {3,4}

def Plan.rate (p : Plan) (J : ℝ) (k : ℕ) :=
  match p with
  | .fixed _ => (1:ℝ)
  | .paired => if k = 3 then J^20 else J^6
  | .graded R => if k = 5 then J^14 else J^10 * R^4
  | .three => if k = 3 then J^12 else J^4*√J

def Plan.bill (p : Plan) (J C : ℝ) : ℕ → ℝ := fun k => C * p.rate J k

variable {p : Plan}

theorem Plan.valid (p : Plan) : ∀ i ∈ p.orders, 3 ≤ i := by
  intro i hi
  cases p <;> simp only [orders,mem_insert,mem_singleton] at hi <;> omega

theorem Plan.nonneg (p : Plan) (J : ℝ) (k : ℕ) : 0 ≤ p.rate J k := by
  cases p
  · exact zero_le_one
  all_goals simp only [rate]; split_ifs <;> positivity

def SimpleCost (N : ℝ) (X : Column) (C : ℝ) : Prop :=
  ∃ x y, Pay N X.f x ∧ Uniform N X.g y ∧ x*y*X.cost ≤ C

def FirstCost (N : ℝ) (X : Column) (C : ℝ) : Prop :=
  X.b ≠ X.a ∧ ∃ x y, Pay N X.f x ∧ Pay N X.g y ∧ x*y*X.cost ≤ C

def SecondCost (N : ℝ) (X : Column) (C : ℝ) : Prop :=
  ∃ x y z, Pay N X.f x ∧ Pay N X.g y ∧ Uniform N X.g z ∧ x*√(y*z)*X.cost ≤ C

def Represents (N J Q : ℝ) (k : ℕ) (u : Column → ℝ → Prop)
    (F : ℤ → ℂ) (C : ℝ) : Prop :=
  ∃ X : Column, Admits N J Q k X ∧ u X C ∧ X.value = F

def Relative (N J : ℝ) (X : Column) (C : ℝ) : Prop :=
  SimpleCost N X (C*|J|^(1-X.width))

theorem Relative.mono {X : Column} {A B : ℝ}
    (ha : Relative N J X A) (he : A ≤ B) : Relative N J X B := by
  obtain ⟨x,y,hx,hy,hc⟩ := ha
  exact ⟨x,y,hx,hy,hc.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

/-- A paired block can always be used second. When it cannot be used first,
its value must also have a representation with only two shifted positions. -/
def Fits (N J Q : ℝ) (p : Plan) (F : ℤ → ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ match p with
  | .fixed k => Represents N J Q k (SimpleCost N) F C
  | .paired => Represents N J Q 1 (SecondCost N) F (C*J^4) ∧
    (Represents N J Q 0 (SimpleCost N) F (C*J^10) ∨
     Represents N J Q 1 (FirstCost N) F (C*J^2))
  | .graded R => 0 ≤ J ∧ (Represents N J Q 2 (Relative N J) F (C*J^7) ∨
    R^4 ≤ J^4 ∧ Represents N J Q 3 (Relative N J) F (C*J^3*R^4))
  | .three => 0 ≤ J ∧ (∃ X, Companion N J Q X C ∧ X.value = F) ∧
    (Represents N J Q 0 (SimpleCost N) F (C*J^6) ∨ (1 ≤ C ∧ ∃ X, Triple N J Q true X ∧ X.value = F))

theorem simple_price (h : Scales N J Q) (hx : Admits N J Q k X) (hy : Admits N J Q k Y)
    (h1 : SimpleCost N X C) (h2 : SimpleCost N Y D) : Price N X Y (C*D) := by
  obtain ⟨x,y,hf,hg,hc⟩ := h1
  obtain ⟨u,v,hh,hi,hd⟩ := h2
  have he := mul_nonneg (mul_nonneg (hh.nonneg h.large) (hi.nonneg h.large)) (hy.nonneg h)
  have he' := mul_nonneg (mul_nonneg (hf.nonneg h.large) (hg.nonneg h.large)) (hx.nonneg h)
  refine ⟨x,u,y*v,hf,hh,.sup hg hi,?_⟩
  exact le_trans (le_of_eq (by ring)) (mul_le_mul hc hd he (he'.trans hc))

theorem relative_price (h : Scales N J Q) (hx : Admits N J Q k X) (hy : Admits N J Q k Y)
    (h1 : Relative N J X C) (h2 : Relative N J Y D) :
    Price N X Y (C*D*J^(1-X.width)*J^(1-Y.width)) := by
  have he := simple_price h hx hy h1 h2
  rw [abs_of_pos (zero_lt_one.trans_le h.j)] at he
  rwa [show C*D*J^(1-X.width)*J^(1-Y.width) =
    C*J^(1-X.width)*(D*J^(1-Y.width)) by ring]

theorem full_price (h : Scales N J Q) (hx : Admits N J Q k X) (hy : Admits N J Q k Y)
    (hc : Price N X Y C) : Price N X Y (C*J^(1-X.width)*J^(1-Y.width)) := by
  have hn := hc.nonneg h hx hy
  obtain ⟨x,y,z,ha,hb,hg,he⟩ := hc
  have hm := le_mul_of_one_le_right hn (one_le_pow₀ (n := 1-X.width) h.j)
  exact ⟨x,y,z,ha,hb,hg,he.trans (hm.trans
    (le_mul_of_one_le_right (hn.trans hm) (one_le_pow₀ h.j)))⟩

theorem short_lift (h : Scales N J Q) (hv : Represents N J Q 2 (Relative N J) F C) :
    Represents N J Q 3 (Relative N J) F C := by
  obtain ⟨X,hx,hv,he⟩ := hv
  refine ⟨X,?_,hv,he⟩
  cases hx with
  | none => exact .none
  | some _ _ ha hb ht => exact .some _ _ ha hb (ht.pad h.j)

theorem mixed_price (h : Scales N J Q) (hx : Admits N J Q 1 X) (hy : Admits N J Q 1 Y)
    (h1 : FirstCost N X C) (h2 : SecondCost N Y D) : Price N X Y (C*D) := by
  obtain ⟨hne,x,y,hf,hg,hc⟩ := h1
  obtain ⟨u,v,z,hh,hi,hz,hd⟩ := h2
  have he := mul_nonneg (mul_nonneg (hh.nonneg h.large) (sqrt_nonneg (v*z))) (hy.nonneg h)
  have he' := mul_nonneg (mul_nonneg (hf.nonneg h.large) (hg.nonneg h.large)) (hx.nonneg h)
  refine ⟨x,u,y*√(v*z),hf,hh,.mixed hne hg hi hz,?_⟩
  exact le_trans (le_of_eq (by ring)) (mul_le_mul hc hd he (he'.trans hc))

end Expansion

namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {p : Plan}

theorem Fits.one (hj : 1 ≤ J) (p : Plan) : Fits N J Q p 1 1 := by
  have hp : Pay N (1:ℤ → ℂ) 1 := .sup (fun _ _ => by simp)
  have hu : Uniform N (1:ℤ → ℂ) 1 := fun _ _ => by simp
  have hc : ∀ {C : ℝ}, 1 ≤ C → SimpleCost N blank C := by
    intro C he
    exact ⟨1,1,hp,hu,by simpa [blank]⟩
  refine ⟨zero_le_one,?_⟩
  cases p
  · exact ⟨blank,.none,hc le_rfl,rfl⟩
  · refine ⟨⟨blank,.none,⟨1,1,1,hp,hp,hu,?_⟩,rfl⟩,
      Or.inl ⟨blank,.none,hc (by simpa using one_le_pow₀ (n := 10) hj),rfl⟩⟩
    simpa [blank] using one_le_pow₀ (n := 4) hj

  · have hh := zero_lt_one.trans_le hj
    refine ⟨hh.le,Or.inl ⟨blank,.none,hc ?_,rfl⟩⟩
    rw [abs_of_pos hh,one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj) (one_le_pow₀ hj)

  · have hh := zero_lt_one.trans_le hj
    refine ⟨hh.le,⟨blank,Or.inr ⟨.none,1,1,1,hp,hp,hu,?_⟩,rfl⟩,
      Or.inl ⟨blank,.none,hc (by simpa using one_le_pow₀ (n := 6) hj),rfl⟩⟩
    simpa [blank] using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 3) hj)
      (Real.one_le_sqrt.mpr hj)

theorem rated_full (h : Scales N J Q)
    (hc : Rated N Q k X Y C) : Rated N Q k X Y (C*J^(1-X.width)*J^(1-Y.width)) := by
  have hm := le_mul_of_one_le_right hc.1 (one_le_pow₀ (n := 1-X.width) h.j)
  exact hc.weaken (hm.trans (le_mul_of_one_le_right (hc.1.trans hm) (one_le_pow₀ h.j)))

theorem Fits.pair (h : Scales N J Q) (hf : Fits N J Q p F C) (hg : Fits N J Q p G D) :
    ∃ k, k+3 ∈ p.orders ∧ ∃ X Y : Column, Admits N J Q k X ∧ Admits N J Q k Y ∧
      Rated N Q k X Y (p.bill J (C*D) (k+3)*J^(1-X.width)*J^(1-Y.width)) ∧ X.value * Y.value = F * G := by
  cases p with
  | fixed k =>
    obtain ⟨X,hx,hx',ex⟩ := hf.2
    obtain ⟨Y,hy,hy',ey⟩ := hg.2
    refine ⟨k,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
    simpa only [Plan.bill,Plan.rate,mul_one] using (full_price h hx hy (simple_price h hx hy hx' hy')).rated h hx hy
  | paired =>
    obtain ⟨hx2,hx1⟩ := hf.2
    obtain ⟨hy2,hy1⟩ := hg.2
    rcases hx1 with hv|⟨X,hx,hx',ex⟩
    · rcases hy1 with hw|⟨Y,hy,hy',ey⟩
      · obtain ⟨X,hx,hx',ex⟩ := hv
        obtain ⟨Y,hy,hy',ey⟩ := hw
        refine ⟨0,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
        rw [show Plan.paired.bill J (C*D) (0+3) = C*J^10 * (D*J^10) by
          simp [Plan.bill,Plan.rate];ring]
        exact (full_price h hx hy (simple_price h hx hy hx' hy')).rated h hx hy
      · obtain ⟨X,hx,hx',ex⟩ := hx2
        refine ⟨1,by simp [Plan.orders],Y,X,hy,hx,?_,by rw [ex,ey,mul_comm]⟩
        rw [show Plan.paired.bill J (C*D) (1+3) = D*J^2 * (C*J^4) by
          simp [Plan.bill,Plan.rate];ring]
        exact (full_price h hy hx (mixed_price h hy hx hy' hx')).rated h hy hx
    · obtain ⟨Y,hy,hy',ey⟩ := hy2
      refine ⟨1,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
      rw [show Plan.paired.bill J (C*D) (1+3) = C*J^2 * (D*J^4) by
        simp [Plan.bill,Plan.rate];ring]
      exact (full_price h hx hy (mixed_price h hx hy hx' hy')).rated h hx hy

  | graded R =>
    obtain ⟨_,hf'⟩ := hf.2
    obtain ⟨_,hg'⟩ := hg.2
    have hu : Represents N J Q 3 (Relative N J) G (D*J^7) := by
      rcases hg' with hl|⟨hu,X,hx,hb,he⟩
      · exact short_lift h hl
      · have hj := zero_lt_one.trans_le h.j
        have hd := hg.1
        exact ⟨X,hx,hb.mono ((mul_le_mul_of_nonneg_left hu
          (by positivity : 0 ≤ D*J^3)).trans_eq (by ring)),he⟩
    rcases hf' with hl|⟨_,X,hx,hx',ex⟩
    · rcases hg' with hr|⟨_,Y,hy,hy',ey⟩
      · obtain ⟨X,hx,hx',ex⟩ := hl
        obtain ⟨Y,hy,hy',ey⟩ := hr
        refine ⟨2,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
        rw [show (Plan.graded R).bill J (C*D) (2+3) = C*J^7 * (D*J^7) by
          simp [Plan.bill,Plan.rate];ring]
        exact (relative_price h hx hy hx' hy').rated h hx hy
      · obtain ⟨X,hx,hx',ex⟩ := short_lift h hl
        refine ⟨3,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
        rw [show (Plan.graded R).bill J (C*D) (3+3) = C*J^7 * (D*J^3*R^4) by
          simp [Plan.bill,Plan.rate];ring]
        exact (relative_price h hx hy hx' hy').rated h hx hy
    · obtain ⟨Y,hy,hy',ey⟩ := hu
      refine ⟨3,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
      rw [show (Plan.graded R).bill J (C*D) (3+3) = C*J^3*R^4 * (D*J^7) by
        simp [Plan.bill,Plan.rate];ring]
      exact (relative_price h hx hy hx' hy').rated h hx hy

  | three =>
    obtain ⟨_,⟨U,hu,hU⟩,hf'⟩ := hf.2
    obtain ⟨_,⟨V,hv,hV⟩,hg'⟩ := hg.2
    rcases hf' with hl|⟨hc,X,hx,ex⟩
    · rcases hg' with hr|⟨hd,Y,hy,ey⟩
      · obtain ⟨X,hx,hx',ex⟩ := hl
        obtain ⟨Y,hy,hy',ey⟩ := hr
        refine ⟨0,by simp [Plan.orders],X,Y,hx,hy,?_,by rw [ex,ey]⟩
        rw [show Plan.three.bill J (C*D) (0+3) = C*J^6 * (D*J^6) by
          simp [Plan.bill,Plan.rate];ring]
        exact rated_full h ((simple_price h hx hy hx' hy').rated h hx hy)
      · refine ⟨1,by simp [Plan.orders],Y,U,hy.admits,hu.admits h,?_,by rw [ey,hU,mul_comm]⟩
        rw [show Plan.three.bill J (C*D) (1+3) = D*C*(J^4*√J) by
          simp [Plan.bill,Plan.rate,mul_comm C D]]
        exact rated_full h (hy.rated h hu hd hf.1)
    · refine ⟨1,by simp [Plan.orders],X,V,hx.admits,hv.admits h,?_,by rw [ex,hV]⟩
      rw [show Plan.three.bill J (C*D) (1+3) = C*D*(J^4*√J) by simp [Plan.bill,Plan.rate]]
      exact rated_full h (hx.rated h hv hc hg.1)

end Expansion

end
end
end Sampling
