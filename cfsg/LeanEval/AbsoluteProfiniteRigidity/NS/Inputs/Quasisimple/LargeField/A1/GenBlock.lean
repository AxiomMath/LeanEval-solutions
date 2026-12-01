module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Generic one-parameter block cover (`lf-A1-gen`)

`elt : K → G` additive, torus `h(lam)` acting by `lam²`, and `𝒜` acting by `elt c ↦ elt (μ φ c)`:
then `range elt` is `StdCover`ed by `2 + 2` slots when `|K| > 6` (`sur_a`, `c = 2`).
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.A1

open NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.E

theorem gen_prod {K G : Type} [Field K] [Group G] (elt : K → G)
    (hadd : ∀ c c', elt (c + c') = elt c * elt c') (hzero : elt 0 = 1) :
    ∀ {n : ℕ} (f : Fin n → K), prodFin (fun i => elt (f i)) = elt (∑ i, f i)
  | 0, f => by simp [prodFin, hzero]
  | n + 1, f => by
    have ih := gen_prod elt hadd hzero (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, hadd] at ih ⊢
    rw [ih]

theorem gen_block {K G : Type} [Field K] [Finite K] [Group G] (elt : K → G)
    (hadd : ∀ c c', elt (c + c') = elt c * elt c') (hzero : elt 0 = 1)
    (htor : ∀ lam : Kˣ, ∃ h : G, ∀ c, h * elt c * h⁻¹ = elt ((lam : K) ^ 2 * c))
    (𝒜 : Set (MulAut G))
    (hact : ∀ γ ∈ 𝒜, ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ c, γ (elt c) = elt (μ * φ c))
    (hK : 2 * (2 + 1) < Nat.card K) : StdCover (Set.range elt) 𝒜 (2 + 2) := by
  intro γ hγ
  have hact' := fun l : Fin (2 + 2) => hact (γ l) (hγ l)
  choose μ hμ φ hφ using hact'
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 2 + 2) (c := 2) (by omega) hK φ μ hμ
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  choose h hh using fun l => htor (Units.mk0 (lam l) (hne l))
  refine ⟨h, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨s, hs⟩ := hsur y
  refine ⟨fun l => elt (s l), fun _ => Set.mem_univ _, ?_⟩
  have key : ∀ l, twComm (MulAut.conj (h l) * γ l) (elt (s l)) =
      elt (μ l * (lam l) ^ 2 * φ l (s l) - s l) := by
    intro l
    have hneg : (elt (s l))⁻¹ = elt (-s l) := by
      rw [inv_eq_iff_mul_eq_one, ← hadd, add_neg_cancel, hzero]
    unfold twComm
    rw [MulAut.mul_apply, hφ, MulAut.conj_apply, hh, hneg, ← hadd]
    congr 1
    simp only [Units.val_mk0]
    ring
  simp only [key]
  rw [gen_prod elt hadd hzero]
  congr 1

end NikolovSegal.Quasisimple.LargeField.A1
