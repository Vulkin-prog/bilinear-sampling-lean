module

public import BilinearSampling.GradedFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two costs for the five factors, including every projected term -/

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

variable {f g x y z u v w : Input Q}
variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}


theorem graded_five_terms (h : Scales N J Q) (hβ : ∀ i, ‖β i‖ ≤ 1) (hr : R ≤ J)
    (hv : Piece N J Q S (J^3) (J^4) v) (hx : Piece N J Q R 1 J x)
    (hy : Piece N J Q R 1 J y) (hz : Piece N J Q R 1 J z) (hu : Piece N J Q R 1 J u)
    (s : Finset ℕ) :
    Visible N J Q (.graded R) s (avg (v*(x*(y*(z*(u*liftWeight β)))))) 2 := by
  have hj := zero_lt_one.trans_le h.j
  cases hv with
  | @move a F ha hf =>
    cases hx with
    | @wave ξ γ hw =>
      have ht := one_projection h hβ ha hf hw
        hy hz hu hr hj.le (by ring) ξ s
      convert ht using 2
      ac_rfl
    | @move ax Fx hax hfx =>
      cases hy with
      | @wave ξ γ hw =>
        have ht := one_projection h hβ ha hf hw
          (.move hax hfx) hz hu hr hj.le (by ring) ξ s
        convert ht using 2
        ac_rfl
      | @move ay Fy hay hfy =>
        cases hz with
        | @wave ξ γ hw =>
          have ht := one_projection h hβ ha hf hw
            (.move hax hfx) (.move hay hfy) hu hr hj.le (by ring) ξ s
          convert ht using 2
          ac_rfl
        | @move az Fz haz hfz =>
          cases hu with
          | @wave ξ γ hw =>
            have ht := one_projection h hβ ha hf hw
              (.move hax hfx) (.move hay hfy) (.move haz hfz) hr hj.le (by ring) ξ s
            exact ht
          | @move au Fu hau hfu =>
            exact fully_shifted h hβ ha hf hax hfx hay hfy haz hfz hau hfu hr s
  | @wave ξ γ hw =>
    cases hx with
    | @move c H h₀ he =>
      have ht := one_projection h hβ h₀ he hw
        hy hz hu hr (by positivity) (by ring) ξ s
      convert ht using 2
      ac_rfl
    | @wave ξx γx hx' =>
      cases hy with
      | @move c H h₀ he =>
        have ht := one_projection h hβ h₀ he hw
          (.wave (ξ := ξx) hx') hz hu hr (by positivity) (by ring) ξ s
        convert ht using 2
        ac_rfl
      | @wave ξy γy hy' =>
        cases hz with
        | @move c H h₀ he =>
          have ht := one_projection h hβ h₀ he hw
            (.wave (ξ := ξx) hx') (.wave (ξ := ξy) hy') hu hr (by positivity) (by ring) ξ s
          convert ht using 2
          ac_rfl
        | @wave ξz γz hz' =>
          cases hu with
          | @move c H h₀ he =>
            have ht := one_projection h hβ h₀ he hw
              (.wave (ξ := ξx) hx') (.wave (ξ := ξy) hy') (.wave (ξ := ξz) hz') hr (by positivity) (by ring) ξ s
            convert ht using 2
            ac_rfl
          | @wave ξu γu hu' =>
            have he := (((((Pure.weight hβ).prefix hu' ξu).prefix hz' ξz).prefix hy' ξy).prefix
              hx' ξx).prefix hw ξ
            rw [show J^4*(J*(J*(J*(J*1)))) = J^8 by ring] at he
            exact he.graded h R s

theorem graded_five (h : Scales N J Q) (hβ : ∀ i, ‖β i‖ ≤ 1) (hr : R ≤ J)
    (hv : Bundle N J Q s S (J^3) (J^4) v D)
    (hx : Bundle N J Q s R 1 J x C) (hy : Bundle N J Q s R 1 J y C) :
    Visible N J Q (.graded R) s (avg (v*(x*(dual x*(y*(dual y*liftWeight β))))))
      (D*(C*(C*(C*(C*2))))) :=
  hv.five hx hx.conjugate hy hy.conjugate (liftWeight β) (by norm_num)
    (fun _ _ _ _ _ h₀ h₁ h₂ h₃ h₄ => graded_five_terms h hβ hr h₀ h₁ h₂ h₃ h₄ s)

end Expansion

end
end
end Sampling
