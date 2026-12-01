module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Torus
public import CFSG.LieType.Steinberg.TwistedD4.RankOne
public import CFSG.LieType.Steinberg.CentralExt.TrialityTorus
public import CFSG.ClassicalInvolution.ModelFacts.G2D4TD4Tori

/-!
# ³D₄(3) route P: the short `SL₂` and `z` after base change

In `D₄(L)` (`f : K →+* L`): the outer simple-root `SL₂`s `psi a` (`a ∈ {0, 1, 3}`) commute
pairwise; `psiS f A = psi₀(fA) psi₁(fσA) psi₃(fσ²A)` is a homomorphism and
`bcA f (slShort A) = psiS f A` (`bcA_slShort`); `z = tt₀(-1)` is `torusElement (nd 2) (-1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LieType.Steinberg.TwistedD4 CFSG.LeanEval.Ore.TrialityD4Core.UW

variable {K L : Type} [Field K] [Field L]

local notation "𝕃" => CFSG.LieType.CurtisTits.rankOne (rootGroup (rootOperatorFamily d4) L)

theorem psi_mem_of {τ : Tag} (i : Fin τ.rank) (H : Subgroup (adjointGroup τ L))
    (hu : ∀ c, xPar (rootOperatorFamily τ) (Pi.single i 1) c ∈ H)
    (hv : ∀ c, xPar (rootOperatorFamily τ) (-Pi.single i 1) c ∈ H)
    (A : Matrix.SpecialLinearGroup (Fin 2) L) : psi τ L i A ∈ H := by
  have hle : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) L)) ≤ H.comap (psi τ L i) := by
    rw [← CFSG.LocalAnalysis.ComponentInitial.sl2_closure_upper_lower, Subgroup.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine Subgroup.mem_comap.2 ?_
      rw [show CFSG.LocalAnalysis.ComponentInitial.sl2Upper L c = uSL c from rfl, psi_uSL]
      exact hu c
    · refine Subgroup.mem_comap.2 ?_
      rw [show CFSG.LocalAnalysis.ComponentInitial.sl2Lower L c = vSL c from rfl, psi_vSL]
      exact hv c
  exact hle (Subgroup.mem_top A)

theorem psi_mem_rankOne (a : Fin d4.rank) (A : Matrix.SpecialLinearGroup (Fin 2) L) :
    psi d4 L a A ∈ 𝕃 a :=
  psi_mem_of a _ (fun c => (le_sup_left : _ ≤ 𝕃 a) (xPar_mem (isRoot_single d4 a) c))
    (fun c => (le_sup_right : _ ≤ 𝕃 a) (xPar_mem (isRoot_neg_single d4 a) c)) A

theorem psi_commute {a b : Fin d4.rank} (ha : a ≠ nd 2) (hb : b ≠ nd 2) (hab : a ≠ b)
    (A B : Matrix.SpecialLinearGroup (Fin 2) L) : Commute (psi d4 L a A) (psi d4 L b B) :=
  commute_rankOne_outer ha hb hab (psi_mem_rankOne a A) (psi_mem_rankOne b B)

theorem n0 : nd 0 ≠ nd 2 := by decide
theorem n1 : nd 1 ≠ nd 2 := by decide
theorem n3 : nd 3 ≠ nd 2 := by decide

/-- the base-changed short `SL₂` -/
@[expose] def psiS (σ : K →+* K) (f : K →+* L) :
    Matrix.SpecialLinearGroup (Fin 2) K →* adjointGroup d4 L where
  toFun A := psi d4 L (nd 0) (Matrix.SpecialLinearGroup.map f A) *
    psi d4 L (nd 1) (Matrix.SpecialLinearGroup.map (f.comp σ) A) *
    psi d4 L (nd 3) (Matrix.SpecialLinearGroup.map (f.comp (σ.comp σ)) A)
  map_one' := by simp
  map_mul' A B := by
    simp only [map_mul]
    set a0 := psi d4 L (nd 0) (Matrix.SpecialLinearGroup.map f A)
    set b0 := psi d4 L (nd 0) (Matrix.SpecialLinearGroup.map f B)
    set a1 := psi d4 L (nd 1) (Matrix.SpecialLinearGroup.map (f.comp σ) A)
    set b1 := psi d4 L (nd 1) (Matrix.SpecialLinearGroup.map (f.comp σ) B)
    set a3 := psi d4 L (nd 3) (Matrix.SpecialLinearGroup.map (f.comp (σ.comp σ)) A)
    set b3 := psi d4 L (nd 3) (Matrix.SpecialLinearGroup.map (f.comp (σ.comp σ)) B)
    have c01 : Commute b0 a1 := psi_commute n0 n1 (by decide) _ _
    have c03 : Commute b0 a3 := psi_commute n0 n3 (by decide) _ _
    have c13 : Commute b1 a3 := psi_commute n1 n3 (by decide) _ _
    calc a0 * b0 * (a1 * b1) * (a3 * b3) = a0 * (b0 * a1) * b1 * a3 * b3 := by group
      _ = a0 * a1 * (b0 * b1) * a3 * b3 := by rw [c01.eq]; group
      _ = a0 * a1 * b0 * (b1 * a3) * b3 := by group
      _ = a0 * a1 * (b0 * a3) * b1 * b3 := by rw [c13.eq]; group
      _ = a0 * a1 * a3 * (b0 * b1 * b3) := by rw [c03.eq]; group

theorem psiS_apply (σ : K →+* K) (f : K →+* L) (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    psiS σ f A = psi d4 L (nd 0) (Matrix.SpecialLinearGroup.map f A) *
      psi d4 L (nd 1) (Matrix.SpecialLinearGroup.map (f.comp σ) A) *
      psi d4 L (nd 3) (Matrix.SpecialLinearGroup.map (f.comp (σ.comp σ)) A) := rfl

variable {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c) (f : K →+* L)

/-- **The short `SL₂` after base change.** -/
theorem bcA_slShort (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    bcA f ((slShort σ hσ A : twistedGroup σ) : adjointGroup d4 K) = psiS σ f A := by
  have h : (bcA f).comp ((twistedGroup σ).subtype.comp (slShort σ hσ)) = psiS σ f := by
    refine sl2_hom_ext (fun c => ?_) (fun c => ?_)
    · simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [show (uSL c : Matrix.SpecialLinearGroup (Fin 2) K) = sl2Upper c from rfl, slShort_upper,
        psiS_apply, xOuter, map_mul, map_mul, bcA_xPar, bcA_xPar, bcA_xPar,
        show sl2Upper c = (uSL c : Matrix.SpecialLinearGroup (Fin 2) K) from rfl,
        map_uSL, map_uSL, map_uSL, psi_uSL, psi_uSL, psi_uSL, one_smul, one_smul, one_smul]
      rfl
    · simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [show (vSL c : Matrix.SpecialLinearGroup (Fin 2) K) = sl2Lower c from rfl, slShort_lower,
        psiS_apply, xOuter, map_mul, map_mul, bcA_xPar, bcA_xPar, bcA_xPar,
        show sl2Lower c = (vSL c : Matrix.SpecialLinearGroup (Fin 2) K) from rfl,
        map_vSL, map_vSL, map_vSL, psi_vSL, psi_vSL, psi_vSL, neg_one_smul, neg_one_smul,
        neg_one_smul]
      rfl
  exact DFunLike.congr_fun h A

/-- `tt₀(-1)` in the adjoint group -/
theorem coe_slLong_HSL_neg_one :
    ((slLong σ hσ (HSL (-1)) : twistedGroup σ) : adjointGroup d4 K) =
      torusElement d4 K (nd 2) (-1) := by
  rw [slLong_val, CFSG.ClassicalInvolution.G2D4Models.slLongE_HSL]
  congr 1

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
