module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.GeomKer
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Sep
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential

set_option maxSynthPendingDepth 3

/-!
# Variant of `exists_comp_of_geomKer_le` with `ψ₂` merely separable (helper for L-P6)
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

theorem exists_comp_of_geomKer_le_sep {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (ψ₁ : Isogeny A.toAffine B.toAffine) (ψ₂ : Isogeny A.toAffine C.toAffine)
    (h₁ : Nat.Coprime ψ₁.degree p)
    (s₂ : Algebra.IsSeparable ψ₂.fieldPullback.fieldRange A.toAffine.FunctionField)
    (h : geomKer ψ₁ ≤ geomKer ψ₂) :
    ∃ θ : Isogeny B.toAffine C.toAffine, θ.comp ψ₁ = ψ₂ := by
  classical
  let ι := algebraMap F (AlgebraicClosure F)
  haveI : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap ι.injective p
  have s₁ : Algebra.IsSeparable ψ₁.fieldPullback.fieldRange A.toAffine.FunctionField :=
    (inseparableDegree_eq_one_iff_isSeparable ψ₁).1 (inseparableDegree_eq_one_of_coprime ψ₁ h₁)
  haveI := isSeparable_map ψ₁ ι
  haveI := isSeparable_map ψ₂ ι
  have hcard : Nat.card (ψ₁.map ι).ker = (ψ₁.map ι).degree :=
    Isogeny.card_ker_eq_degree (ψ₁.map ι)
  have hk : (ψ₁.map ι).ker ≤ (ψ₂.map ι).ker := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := (WeierstrassCurve.Affine.Point.equivBaseChangeSelf _).surjective Q
    rw [← mem_geomKer_iff ψ₁ P] at hQ
    rw [← mem_geomKer_iff ψ₂ P]
    exact h hQ
  obtain ⟨χ, hχ, huniq⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard (ψ₂.map ι)).2 hk
  let χ' : Isogeny (B⁄(AlgebraicClosure F)).toAffine (C⁄(AlgebraicClosure F)).toAffine := χ
  let ψ₁m : Isogeny (A⁄(AlgebraicClosure F)).toAffine (B⁄(AlgebraicClosure F)).toAffine :=
    ψ₁.map ι
  let ψ₂m : Isogeny (A⁄(AlgebraicClosure F)).toAffine (C⁄(AlgebraicClosure F)).toAffine :=
    ψ₂.map ι
  have hχ' : χ'.comp ψ₁m = ψ₂m := hχ
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, χ'.galoisConj B C σ = χ' := by
    intro σ
    refine huniq _ ?_
    have h3 : (χ'.comp ψ₁m).galoisConj A C σ = ψ₂m.galoisConj A C σ := by rw [hχ']
    rw [Isogeny.galoisConj_comp, Isogeny.galoisConj_map_algebraMap A B ψ₁ σ,
      Isogeny.galoisConj_map_algebraMap A C ψ₂ σ] at h3
    exact h3
  obtain ⟨θ, hθ, -⟩ := (existsUnique_map_eq_iff_galoisFixed B C χ').2 hfix
  refine ⟨θ, ?_⟩
  obtain ⟨u, -, huu⟩ := (existsUnique_map_eq_iff_galoisFixed A C (ψ₂.map ι)).2
    (fun σ => Isogeny.galoisConj_map_algebraMap A C ψ₂ σ)
  have e1 : (θ.comp ψ₁).map ι = ψ₂.map ι := by rw [Isogeny.comp_map, hθ]; exact hχ'
  exact (huu _ e1).trans (huu _ rfl).symm

/-- A nonzero separable morphism killing `geomKer φ` factors through `φ`. -/
theorem factor_of_sep {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (hφ : Nat.Coprime φ.degree p)
    (β : Hom A.toAffine C.toAffine) (hβ0 : β ≠ 0)
    (hs : Algebra.IsSeparable (Hom.toIsogeny hβ0).fieldPullback.fieldRange
      A.toAffine.FunctionField)
    (hk : ∀ P ∈ geomKer φ, act β P = 0) :
    ∃ g : Hom B.toAffine C.toAffine, β = g.comp (Hom.ofIsogeny φ) := by
  have hle : geomKer φ ≤ geomKer (Hom.toIsogeny hβ0) := by
    intro P hP
    show act (Hom.ofIsogeny (Hom.toIsogeny hβ0)) P = 0
    rw [Hom.ofIsogeny_toIsogeny hβ0]
    exact hk P hP
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le_sep φ (Hom.toIsogeny hβ0) hφ hs hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, Hom.ofIsogeny_toIsogeny]

theorem act_sub {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (f g : Hom A.toAffine B.toAffine) (P : GeomPt A) : act (f - g) P = act f P - act g P := by
  show (Hom.pointMapHom ((f - g).map _)) P = (Hom.pointMapHom (f.map _)) P - (Hom.pointMapHom (g.map _)) P
  rw [Hom.map_sub, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.sub_pointMap]

theorem act_zsmul {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (n : ℤ) (f : Hom A.toAffine B.toAffine) (P : GeomPt A) : act (n • f) P = n • act f P := by
  show (Hom.pointMapHom ((n • f).map _)) P = n • (Hom.pointMapHom (f.map _)) P
  rw [Hom.map_zsmul, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.zsmul_pointMap]

theorem act_id (A : WeierstrassCurve F) [A.IsElliptic] (P : GeomPt A) :
    act (Hom.id A.toAffine) P = P := by
  show (Hom.pointMapHom ((Hom.id A.toAffine).map _)) P = P
  rw [Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]

theorem act_comp {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic] [C.IsElliptic]
    (g : Hom B.toAffine C.toAffine) (f : Hom A.toAffine B.toAffine) (P : GeomPt A) :
    act (g.comp f) P = act g (act f P) := by
  show (Hom.pointMapHom ((g.comp f).map _)) P = (Hom.pointMapHom (g.map _)) ((Hom.pointMapHom (f.map _)) P)
  rw [Hom.comp_map, Hom.pointMapHom_apply, Hom.pointMapHom_apply, Hom.pointMapHom_apply,
    Hom.comp_pointMap]

/-- every endomorphism killing `geomKer φ` and `N`-torsion-compatible factors through `φ`. -/
theorem factor_end {p : ℕ} [Fact p.Prime] [CharP F p]
    {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (φ : Isogeny A.toAffine B.toAffine) (hφ : Nat.Coprime φ.degree p)
    (N : ℕ) (hN : (N : F) ≠ 0) (hNk : ∀ P ∈ geomKer φ, N • P = 0)
    (β : Hom A.toAffine A.toAffine) (hk : ∀ P ∈ geomKer φ, act β P = 0) :
    ∃ g : Hom B.toAffine A.toAffine, β = g.comp (Hom.ofIsogeny φ) := by
  by_cases hβ : β.pullbackDifferential (WeierstrassCurve.Affine.invariantDifferential A.toAffine) = 0
  · have hs : (((-(N : ℤ) : ℤ)) : F) ≠ 0 := by simpa using hN
    have key : ∀ r : ℤ, ∃ g : Hom B.toAffine A.toAffine,
        r • β - (-(N : ℤ)) • Hom.id A.toAffine = g.comp (Hom.ofIsogeny φ) := fun r => by
      have hg0 := Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero hβ r (-(N : ℤ)) hs
      haveI := (Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero
        hβ r (-(N : ℤ)) hg0).2 hs
      refine factor_of_sep (p := p) φ hφ _ hg0 inferInstance (fun P hP => ?_)
      rw [act_sub, act_zsmul, act_zsmul, act_id, hk P hP]
      have := hNk P hP
      simp [natCast_zsmul, this]
    obtain ⟨g₁, h₁⟩ := key 1
    obtain ⟨g₂, h₂⟩ := key 0
    refine ⟨g₁ - g₂, ?_⟩
    rw [Hom.sub_comp, ← h₁, ← h₂]
    simp
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      exact hβ (by simp)
    haveI : Algebra.IsSeparable (Hom.toIsogeny hβ0).fieldPullback.fieldRange
        A.toAffine.FunctionField := by
      rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
        Hom.ofIsogeny_toIsogeny]
      exact hβ
    exact factor_of_sep (p := p) φ hφ β hβ0 inferInstance hk

end RamanujanPetersson.Waterhouse
