module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Construction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.KerAuxA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.KerAuxB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Spread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.SpreadPic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.FunctionField

set_option maxSynthPendingDepth 3

/-!
# The generic line of a family over an open of `ℙⁿ⁺¹` (leaves A and B of `neron_specialization_Pn`)

For `j : U ⟶ ℙⁿ⁺¹_k` and `π : T ⟶ U` as in `SettingPn`, projecting `𝔸ⁿ⁺¹ → 𝔸ⁿ` and passing to the
generic point of `𝔸ⁿ` (`k₁ = k(𝔸ⁿ)`) gives a family `π₁ : T₁ ⟶ U₁` over an open `U₁ ⊊ ℙ¹_{k₁}`
satisfying the hypotheses of `Neron.neron_specialization`.  `ρ : T₁ ⟶ T` is the projection.

* **Leaf A** (`genericLine`): the data, with `Neron.Setting k₁ U₁ T₁ j₁ π₁` and `k₁` finitely
  generated over `ℚ`.
* **Leaf B** (`genericLine_ker_torsion`): `Pic T ⟶ Pic T₁` has torsion kernel.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {U T : Scheme.{u}}

/-- Generic line data: a field `K` finitely generated over `ℚ` and a family `π₁ : T₁ ⟶ U₁` of
curves over an open `U₁ ⊊ ℙ¹_K`, with a map `ρ : T₁ ⟶ T`. -/
structure GenericLine (k : Type u) [Field k] (n : ℕ) {U T : Scheme.{u}} (j : U ⟶ Pn k (n + 1))
    (π : T ⟶ U) where
  K : Type u
  [field : Field K]
  [charZero : CharZero K]
  essFiniteType : Algebra.EssFiniteType ℚ K
  U1 : Scheme.{u}
  T1 : Scheme.{u}
  j1 : U1 ⟶ P1 K
  π1 : T1 ⟶ U1
  ρ : T1 ⟶ T
  setting : Setting K U1 T1 j1 π1

attribute [instance] GenericLine.field GenericLine.charZero


/-- **Leaf A.** The generic line of `π` (with `K = Frac k[x₁,…,x_n]`). -/
def genericLine [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ} (hn : 1 ≤ n)
    {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π) :
    GenericLine k n j π :=
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  { K := FractionRing (MvPolynomial (Fin n) k)
    essFiniteType := essFiniteType_fractionRing k n hk
    U1 := gU1 k n j
    T1 := gT1 k n j π
    j1 := gj1 k n j
    π1 := pullback.snd π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      (gU0 k n j).ι)
    ρ := pullback.fst π (pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) ≫
      (gU0 k n j).ι)
    setting := gsetting k n j π h.fam le_rfl }

/-- **Leaf B.** The kernel of `Pic T ⟶ Pic T₁` (the generic fibre) is torsion. -/
theorem genericLine_ker_torsion [CharZero k] (hk : Algebra.EssFiniteType ℚ k) {n : ℕ}
    (hn : 1 ≤ n) {j : U ⟶ Pn k (n + 1)} {π : T ⟶ U} (h : SettingPn k (n + 1) U T j π)
    (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∀ x : T.picardGroup, pullbackPicardHom (genericLine hk hn h).ρ x = 0 → IsOfFinAddOrder x := by
  classical
  intro x hx
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  have hne : Nonempty (gU1 k n j) := (genericLine hk hn h).setting.nonempty
  have hf := h.fam
  haveI := quasiCompact_gq k n j π hf
  haveI := quasiSeparated_gq k n j π hf
  obtain ⟨hh, hh0, hv⟩ := exists_open_pic_vanish (MvPolynomial (Fin n) k) (gq k n j π)
    (gρ0 k n j π) _ (isPullback_gρ0 k n j π)
    (pullbackPicardHom (pullback.fst π (gU0 k n j).ι) x) (by
      rw [← pullbackPicardHom_comp_apply, gρ0_fst]; exact hx)
  obtain ⟨V', hV', hr⟩ := exists_open_of_basic k n j π hne hh hh0
  exact pic_restrict_of_range (by omega : 1 ≤ n + 1) h hPic
    ((gq k n j π ⁻¹ᵁ (PrimeSpectrum.basicOpen hh :
      (Spec (CommRingCat.of (MvPolynomial (Fin n) k))).Opens)).ι ≫
        pullback.fst π (gU0 k n j).ι) V' hr x (by
      rw [pullbackPicardHom_comp_apply]; exact hv)

end KLOS.Ji

end
