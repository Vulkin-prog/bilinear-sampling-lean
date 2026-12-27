module

public import BilinearSampling.RemovedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy and sample of the part removed by the spectral projection -/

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
include hs hi hl hh hq hn hroom

theorem removed_energy : power N s B ≤ Λ^148/J := by
  have ht := hl.pos
  have hj := h.jp
  have he := hc.tested_power h hs hl hi hq hh hn hroom
  have hp := power_nn h.np.le s B
  rcases le_or_gt (power N s B) (1/J) with hz|hz
  · exact hz.trans (div_le_div_of_nonneg_right (one_le_pow₀ hl.one) hj.le)
  have hc' : 1/J^2 ≤ power N s B/J := by
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right hz.le hj.le
  have hs' : 2*Λ^147 ≤ Λ^148 := hl.pay (by norm_num) _
  apply le_of_mul_le_mul_right _ ((one_div_pos.mpr hj).trans hz)
  calc
    _ ≤ Λ^147*(power N s B/J+1/J^2) := by rwa [← sq]
    _ ≤ Λ^147*(power N s B/J+power N s B/J) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hc') (by positivity)
    _ = 2*Λ^147/J*power N s B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs' hj.le) hp

theorem removed_sample : sample M u (T Q J s B) ≤ Λ^150/J^2 := by
  have ht := hl.pos
  have hj := h.jp
  have hv := hc.graded_sample h hs hl hi hq hh hn hroom
  have hc' := hc.removed_energy h hs hl hi hq hh hn hroom
  have he : 178*Λ^148 ≤ Λ^150 := (hl.pay (by norm_num) 148).trans (hl.asc (by decide))
  have hb := div_le_div_of_nonneg_right (hl.asc (by decide : 102 ≤ 148)) (sq_nonneg J)
  exact hv.trans ((add_le_add (mul_le_mul_of_nonneg_left hc' (by positivity :
    0 ≤ 177/J)) hb).trans (le_trans (le_of_eq (by ring))
      (div_le_div_of_nonneg_right he (sq_nonneg _))))

end Third
end Three

namespace Three

open GridRows Spectrum Variation Three Expansion Sampling.Dual

variable {N J Q M Λ ρ : ℝ} {F : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {p : Colour.Painting 3}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hp : Trio N J Q M Λ ρ s u F p)

include h hp in
theorem Trio.spectral :
    let w := double Q J s (p.part 0 F) (p.part 1 F)
    Third N J Q M Λ ρ s u (p.group 0) (p.group 1) (p.group 2)
      (p.part 0 F) (p.part 1 F) (p.part 2 F)
        (Spectral.source h s (p.group 2) w (p.part 2 F))
        (Spectral.removed h s (p.group 2) w (p.part 2 F)) :=
  ⟨hp.part 0,hp.part 1,hp.part 2,groups_disjoint hp.toGood (by decide),
    groups_disjoint hp.toGood (by decide),groups_disjoint hp.toGood (by decide),
    Spectral.cut h s _ (hp.part 2).lives⟩

end Three

open GridRows Spectrum Variation Three Expansion Sampling.Dual

variable {N J Q M Λ ρ : ℝ} {F : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {p : Colour.Painting 3}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hp : Trio N J Q M Λ ρ s u F p)

include h hs hi hl hn hq hh hp in
/-- The large part is the actual orthogonal projection onto
the eigenspaces of absolute eigenvalue strictly greater than 1/J³. -/
theorem removed_with_room (hr : Room J Q (Q/M) Λ ρ⁻¹) :
    let w := Three.double Q J s (p.part 0 F) (p.part 1 F)
    let G := Spectral.removed h s (p.group 2) w (p.part 2 F)
    power N s G ≤ Λ^148/J ∧ sample M u (T Q J s G) ≤ Λ^150/J^2 :=
  ⟨(hp.spectral h).removed_energy h hs hl hi hq hh hn hr,
    (hp.spectral h).removed_sample h hs hl hi hq hh hn hr⟩

include h hs hi hl hn hh hp in
/-- Lemma 11.2, with a sufficient level of 1216 in place of 1472
without any further restriction on the normalization. -/
theorem lemma_11_2 (hq : J^1216 ≤ Q) :
    let w := Three.double Q J s (p.part 0 F) (p.part 1 F)
    let G := Spectral.removed h s (p.group 2) w (p.part 2 F)
    power N s G ≤ Λ^148/J ∧ sample M u (T Q J s G) ≤ Λ^150/J^2 :=
  removed_with_room h hs hi hl hn
    ((pow_le_pow_right₀ h.j (by decide : 1024 ≤ 1216)).trans hq) hh hp (Or.inl hq)

end
end
end Sampling
