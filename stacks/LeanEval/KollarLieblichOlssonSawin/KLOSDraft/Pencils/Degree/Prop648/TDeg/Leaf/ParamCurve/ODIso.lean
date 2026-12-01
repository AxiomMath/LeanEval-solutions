module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Ramification
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.ODPullback
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Morphism

set_option maxSynthPendingDepth 3

/-!
# The fibre divisor is the pullback of the closed point (book 6.1.7, 6.2.6)

On `U = X \ B`, for a vertical prime divisor `y` over the closed point `t` of `Γ`,
`Δ_y|_U = g^*[t]`, hence `𝒪(mΔ_y)|_U ≅ g^*𝒪_Γ(m [t])`.  The local generators are
`h` (a local generator of `𝒪_Γ(m t)` at `g x`) and `ι h`, because
`ord_Z (ι h) = e_Z · ord_{g Z} h` (`ord_ι_eq_of_closed`) and `Δ_y = Σ e_Z [Z]` over `Z ↦ t`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

variable (hX : NPVar X k f) {F : PencilField f} (hF : F.IsPencil f)
variable (M : Model f F)

include hX hF in
/-- **Fibre divisor = pullback of the closed point (book 6.1.7).**  Let `g : U → Γ` be as in
`exists_morphism_off_base`, `y` a vertical prime divisor and `t` the closed point with
`ι 𝒪_{Γ,t} = F ∩ 𝒪_{X,y}`.  Then `𝒪_X(mΔ_y)|_U ≅ g^* 𝒪_Γ(m [t])`. -/
theorem OD_pullback_iso
    (g : (Uopen hX F hF).toScheme ⟶ M.Γ) (hg : IsExtension hX hF M g)
    {y : CodimOne X} (hy : pVertical f F y) (t : CodimOne M.Γ)
    (ht : placeRing f M t.1 = pRing f F y.1) (m : ℕ)
    (hloc : Div.IsLocPrincipal (m • fibreDivP f F y))
    (hΓ : Div.IsLocPrincipal (Pi.single t (m : ℤ) : Div M.Γ)) :
    haveI := OD_isInvertibleModule hloc
    haveI := OD_isInvertibleModule hΓ
    Nonempty ((Scheme.Modules.pullback (Uopen hX F hF).ι).obj (OD (m • fibreDivP f F y)) ≅
      (Scheme.Modules.pullback g).obj (OD (Pi.single t (m : ℤ) : Div M.Γ))) := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  refine OD_pullback_iso_of_localGenerators (Uopen hX F hF) g M.ιRing hg3
    (m • fibreDivP f F y) (Pi.single t (m : ℤ)) hΓ ?_ ?_
  swap
  · -- `g` is dominant: it sends the generic point to the generic point
    letI := KLOS.functionFieldAlgebra f
    intro V hV
    have hη := genericPoint_mem_Uopen hX hF
    set w₀ : (Uopen hX F hF).toScheme := ⟨genericPoint X, hη⟩ with hw₀
    have hring : pRing f F ((Uopen hX F hF).ι w₀) = F.toSubalgebra.toSubring := by
      ext a
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro ha; exact ⟨ha, Pencils.mem_Ox_generic a⟩
    have hgen : g w₀ = genericPoint M.Γ :=
      placeRing_injective hX hF M ((hg2 w₀).trans (hring.trans (placeRing_generic hX hF M).symm))
    have hgenV : genericPoint M.Γ ∈ V :=
      ((genericPoint_spec M.Γ).mem_open_set_iff V.isOpen).mpr (by simpa using hV)
    exact ⟨(Uopen hX F hF).ι w₀, w₀, (show g w₀ ∈ V from hgen ▸ hgenV), rfl⟩
  letI := KLOS.functionFieldAlgebra f
  intro x hx
  obtain ⟨V, hτV, h, hh0, hV⟩ := hΓ (g ⟨x, hx⟩)
  have hy0 : pRing f F y.1 ≠ F.toSubalgebra.toSubring := hy
  refine ⟨V, (Uopen hX F hF).ι ''ᵁ (g ⁻¹ᵁ V), h, hτV, ⟨⟨x, hx⟩, hτV, rfl⟩, hh0, ?_, hV, ?_⟩
  · rintro w ⟨w', hw', rfl⟩
    exact ⟨w'.2, hw'⟩
  · intro Z hZ
    obtain ⟨w', hw', hw'Z⟩ := hZ
    have hZU : Z.1 ∈ Uopen hX F hF := hw'Z ▸ w'.2
    have hgw : g ⟨Z.1, hZU⟩ ∈ V := by
      have : (⟨Z.1, hZU⟩ : (Uopen hX F hF).toScheme) = w' := Subtype.ext hw'Z.symm
      rw [this]; exact hw'
    have hσ : placeRing f M (g ⟨Z.1, hZU⟩) = pRing f F Z.1 := hg2 ⟨Z.1, hZU⟩
    by_cases hgen : g ⟨Z.1, hZU⟩ = genericPoint M.Γ
    · -- horizontal
      have hZF : pRing f F Z.1 = F.toSubalgebra.toSubring := by
        rw [← hσ, hgen]; exact placeRing_generic hX hF M
      rw [ord_ι_eq_zero_of_horizontal M hZF hh0]
      have : fibreDivP f F y Z = 0 := by
        unfold fibreDivP fibreDiv
        rw [if_neg]
        rintro ⟨-, hZy⟩
        exact hy0 (hZy.symm.trans hZF)
      simp [this]
    · have hs1 : Order.coheight (g ⟨Z.1, hZU⟩) = 1 := coheight_eq_one_of_ne_generic hX hF M hgen
      let s : CodimOne M.Γ := ⟨g ⟨Z.1, hZU⟩, hs1⟩
      have hsZ : placeRing f M s.1 = pRing f F Z.1 := hσ
      obtain ⟨he, hord⟩ := ord_ι_eq_of_closed M hsZ
      have hVs := hV s hgw
      have hordh : M.Γ.ord h s.1 = - (Pi.single t (m : ℤ) : Div M.Γ) s := by omega
      rw [hord h hh0, hordh]
      have hiff : pRing f F Z.1 = pRing f F y.1 ↔ s = t := by
        constructor
        · intro hZy
          exact Subtype.ext (placeRing_injective hX hF M (hsZ.trans (hZy.trans ht.symm)))
        · intro hst
          rw [← hsZ, hst, ht]
      by_cases hst : s = t
      · have hZy : pRing f F Z.1 = pRing f F y.1 := hiff.2 hst
        have hvZ : pVertical f F Z := fun hv => hy0 (hZy ▸ hv)
        have : fibreDivP f F y Z = (fibreMult F Z : ℤ) := by
          unfold fibreDivP fibreDiv
          rw [if_pos ⟨hvZ, hZy⟩]
        subst hst
        simp [this]
        ring
      · have hZy : ¬ pRing f F Z.1 = pRing f F y.1 := fun h' => hst (hiff.1 h')
        have : fibreDivP f F y Z = 0 := by
          unfold fibreDivP fibreDiv
          rw [if_neg]
          rintro ⟨-, h'⟩
          exact hZy h'
        simp [this, Pi.single_eq_of_ne hst]

end KLOS.Pencil.ParamCurve

end
