module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.SectionCompat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible

set_option maxSynthPendingDepth 3

/-!
# Transfer of the divisor condition along `ι`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Opposite

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X Γ : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Γ] [IsLocallyNoetherian Γ] [IsNormal Γ]

/-- The common-local-generator hypothesis of `OD_pullback_iso_of_localGenerators`. -/
def LocalGens (U : X.Opens) (g : U.toScheme ⟶ Γ) (ιf : Γ.functionField →+* X.functionField)
    (EX : Div X) (EΓ : Div Γ) : Prop :=
  ∀ (x : X) (hx : x ∈ U), ∃ (V : Γ.Opens) (W : X.Opens) (h : Γ.functionField),
    g ⟨x, hx⟩ ∈ V ∧ x ∈ W ∧ h ≠ 0 ∧
    (∀ (w : X) (hw : w ∈ W), ∃ hwU : w ∈ U, g ⟨w, hwU⟩ ∈ V) ∧
    (∀ Z : CodimOne Γ, Z.1 ∈ V → EΓ Z + Γ.ord h Z.1 = 0) ∧
    (∀ Z : CodimOne X, Z.1 ∈ W → EX Z + X.ord (ιf h) Z.1 = 0)

theorem odCond_transfer (U : X.Opens) (g : U.toScheme ⟶ Γ) (ιf : Γ.functionField →+* X.functionField)
    (hcompat : ∀ w : U.toScheme,
      ∃ ρ : Γ.presheaf.stalk (g w) ⟶ X.presheaf.stalk (U.ι w),
        (∀ a, algebraMap (X.presheaf.stalk (U.ι w)) X.functionField (ρ.hom a) =
          ιf (algebraMap (Γ.presheaf.stalk (g w)) Γ.functionField a)) ∧
        ∀ hx : U.ι w ∈ U, U.fromSpecStalkOfMem (U.ι w) hx ≫ g = Spec.map ρ ≫ Γ.fromSpecStalk (g w))
    (EX : Div X) (EΓ : Div Γ) (hloc : LocalGens U g ιf EX EΓ)
    (hdom : ∀ V : Γ.Opens, (V : Set Γ).Nonempty → (U.ι ''ᵁ (g ⁻¹ᵁ V) : Set X).Nonempty)
    (V : Γ.Opens) (h : Γ.functionField) (hh : ODCond EΓ V h) :
    ODCond EX (U.ι ''ᵁ (g ⁻¹ᵁ V)) (ιf h) := by
  by_cases h0 : h = 0
  · left; simp [h0]
  right
  have hV : (V : Set Γ).Nonempty := hh.nonempty h0
  refine ⟨hdom V hV, fun Z' hZ' => ?_⟩
  obtain ⟨w', hw', hw'Z⟩ := hZ'
  have hxU : Z'.1 ∈ U := hw'Z ▸ w'.2
  have hw'eq : w' = ⟨Z'.1, hxU⟩ := Subtype.ext hw'Z
  obtain ⟨Vx, Wx, hx, hgV, hxW, hx0, -, hΓ, hX⟩ := hloc Z'.1 hxU
  subst hw'eq
  set s : Γ := g ⟨Z'.1, hxU⟩ with hs
  have hsV : s ∈ V := hw'
  have hh' := (hh.resolve_left h0).2
  set c : Γ.functionField := h * hx⁻¹ with hc
  have hc0 : c ≠ 0 := mul_ne_zero h0 (inv_ne_zero hx0)
  have hcrange : c ∈ (algebraMap (Γ.presheaf.stalk s) Γ.functionField).range := by
    refine Scheme.mem_range_algebraMap_stalk_of_forall_coheight_eq_one s fun y hy hys => ?_
    rw [Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy hc0]
    have hyV : y ∈ V := hys.mem_open V.isOpen hsV
    have hyVx : y ∈ Vx := hys.mem_open Vx.isOpen hgV
    have h1 := hh' ⟨y, hy⟩ hyV
    have h2 := hΓ ⟨y, hy⟩ hyVx
    rw [hc, Scheme.ord_mul h0 (inv_ne_zero hx0), ord_inv hx0]
    simp only at h1 h2
    omega
  obtain ⟨a', ha'⟩ := hcrange
  obtain ⟨ρ, hρ1, hρ2⟩ := hcompat ⟨Z'.1, hxU⟩
  have hιc : ιf c ∈ (algebraMap (X.presheaf.stalk Z'.1) X.functionField).range :=
    ⟨ρ.hom a', (hρ1 a').trans (congrArg ιf ha')⟩
  have hιc0 : ιf c ≠ 0 := by simpa using hc0
  have hord := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord Z'.2 hιc0).1 hιc
  have hιx0 : ιf hx ≠ 0 := by simpa using hx0
  have hιh : ιf h = ιf c * ιf hx := by
    rw [← map_mul, hc, inv_mul_cancel_right₀ hx0]
  have h3 := hX Z' hxW
  rw [hιh, Scheme.ord_mul hιc0 hιx0]
  omega

end KLOS.Pencil.ParamCurve

end
