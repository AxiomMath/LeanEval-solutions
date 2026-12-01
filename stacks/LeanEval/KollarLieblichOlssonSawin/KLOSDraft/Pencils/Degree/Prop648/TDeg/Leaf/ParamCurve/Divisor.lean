module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Map
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Local
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic

set_option maxSynthPendingDepth 3

/-!
# Fibre divisors are pullbacks of closed points of `Γ` (book 6.1.7, 6.2.6)

On `U = X \ B`, for a vertical prime divisor `y` over the closed point `t` of `Γ`,
`Δ_y|_U = g^*[t]`, hence `𝒪(mΔ_y)|_U ≅ g^*𝒪_Γ(m [t])`; restricting to a curve missing `B`
gives the compatibility used by `TDeg.PencilCurve`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

/-- The fibre divisor `Δ` of the place below the vertical prime divisor `y`. -/
abbrev fibreDivP (f : X ⟶ Spec (.of k)) (F : PencilField f) (y : CodimOne X) : Div X :=
  @fibreDiv X _ _ k _ (functionFieldAlgebra f) F y

theorem ord_pow' {Γ : Scheme.{u}} [IsIntegral Γ] [IsLocallyNoetherian Γ] {g : Γ.functionField}
    (hg : g ≠ 0) (n : ℕ) (y : Γ) : Γ.ord (g ^ n) y = n * Γ.ord g y := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ord_one y
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hg) hg, ih]; push_cast; ring

/-- On a regular proper curve every multiple of a closed point is locally principal (the stalks
are DVRs; near `t` use `π^{-m}` for a uniformizer `π` at `t`, away from `t` use `1`).

(The corresponding statement for *arbitrary* `E : Div Γ` is false: `Div` allows infinite support,
and a locally principal divisor has locally finite support.) -/
theorem isLocPrincipal_single {Γ : Scheme.{u}} [IsIntegral Γ] [IsLocallyNoetherian Γ]
    [IsNormal Γ] [CompactSpace Γ] (hdim : topologicalKrullDim Γ = 1) (t : CodimOne Γ) (m : ℕ) :
    Div.IsLocPrincipal (Pi.single t (m : ℤ) : Div Γ) := by
  have hclz : ∀ Z : CodimOne Γ, IsClosed ({Z.1} : Set Γ) := fun Z => by
    have hne : Z.1 ≠ genericPoint Γ := by
      intro h
      have h2 := Z.2
      rw [h] at h2
      letI := specializationOrder Γ
      simp [show genericPoint Γ = (⊤ : Γ) from rfl, Order.coheight_top] at h2
    exact Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint Γ hdim
      hne
  haveI := isDVR_stalk_of_coheight_one t.2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Γ.presheaf.stalk t.1)
  set π' : Γ.functionField := algebraMap (Γ.presheaf.stalk t.1) Γ.functionField π with hπ'
  have hπ0 : π' ≠ 0 := by
    simpa [hπ'] using hπ.ne_zero
  have hord : Γ.ord π' t.1 = 1 := Stacks.BombieriStepanov.ord_algebraMap_irreducible t.2 hπ
  have hfin : {Z : CodimOne Γ | Γ.ord π' Z.1 ≠ 0}.Finite :=
    IsPrincipal.finite_support (X := Γ) (D := fun Z => Γ.ord π' Z.1) ⟨π', hπ0, fun _ => rfl⟩
  intro x
  by_cases hx : x = t.1
  · let S : Set (CodimOne Γ) := {Z | Z ≠ t ∧ Γ.ord π' Z.1 ≠ 0}
    have hSfin : S.Finite := hfin.subset fun Z hZ => hZ.2
    have hTcl : IsClosed (⋃ Z ∈ S, ({Z.1} : Set Γ)) :=
      hSfin.isClosed_biUnion fun Z _ => hclz Z
    refine ⟨⟨(⋃ Z ∈ S, ({Z.1} : Set Γ))ᶜ, hTcl.isOpen_compl⟩, ?_, (π' ^ m)⁻¹,
      inv_ne_zero (pow_ne_zero m hπ0), fun Z hZ => ?_⟩
    · subst hx
      show t.1 ∉ ⋃ Z ∈ S, ({Z.1} : Set Γ)
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, not_exists]
      intro Z hZ h
      exact hZ.1 (Subtype.ext h.symm)
    · have hZ' : Z.1 ∉ ⋃ Z ∈ S, ({Z.1} : Set Γ) := hZ
      rw [ord_inv (pow_ne_zero m hπ0), ord_pow' hπ0]
      by_cases hZt : Z = t
      · subst hZt
        simp [hord]
      · have : Γ.ord π' Z.1 = 0 := by
          by_contra hne
          exact hZ' (Set.mem_iUnion₂.2 ⟨Z, ⟨hZt, hne⟩, rfl⟩)
        simp [Pi.single_eq_of_ne hZt, this]
  · refine ⟨⟨{t.1}ᶜ, (hclz t).isOpen_compl⟩, hx, 1, one_ne_zero, fun Z hZ => ?_⟩
    have hZt : Z ≠ t := fun h => hZ (by rw [h]; rfl)
    simp [Pi.single_eq_of_ne hZt, ord_one]

end KLOS.Pencil.ParamCurve

end
