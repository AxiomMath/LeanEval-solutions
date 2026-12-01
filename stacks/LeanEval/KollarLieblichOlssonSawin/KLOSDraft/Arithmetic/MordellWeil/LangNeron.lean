module

public import StacksCore.FieldTheory.AlgebraicClosure
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeronPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.JacobianSurjection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Jacobian

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron: the transcendence-degree induction step (EXTERNAL node)

Mordell–Weil for a field `K` finitely generated over `ℚ` is proved by induction on
`trdeg_ℚ K`: the number-field case is the height/weak Mordell–Weil argument of
`Nodes.lean`, and the passage from a field `F` to a function field `K/F` of transcendence degree
one is the Lang–Néron theorem (Lang, *Fundamentals of Diophantine Geometry*, Ch. 6; Conrad,
*Chow's `K/k`-image and `K/k`-trace, and the Lang–Néron theorem*).  The Lang–Néron step is `KLOS.Descent.E123.mw_of_langNeron_of_nodes` (`Descent/E123MW.lean`); here
`PicardFG`, `fg_pts_of_picardFG` and `exists_regular_subfield` live; the latter is the field-theoretic reduction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil

/-- `Pic⁰` is finitely generated for every pointed smooth projective geometrically irreducible
curve over `L` (the conclusion of `picardDegreeZero_fg_of_pointed`). -/
def PicardFG (L : Type u) [Field L] : Prop :=
  ∀ (C : Scheme.{u}) (f : C ⟶ Spec (.of L)) [IsCurve L f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety L f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of L) ⟶ C) (_ : σ ≫ f = 𝟙 _),
    AddGroup.FG (picardDegreeZero L f hdim)

/-- Quasi-sections on points, in the `Pts` formulation (from `KLOS.AV.exists_quasi_section_points`). -/
theorem exists_quasi_section_pts {L : Type u} [Field L] [CharZero L]
    {J B : Over (Spec (.of L))} [GrpObj J] [IsCommMonObj J] [IsAbelianVariety L J]
    [GrpObj B] [IsCommMonObj B] [IsAbelianVariety L B] (f : J ⟶ B) [IsMonHom f]
    (hs : Function.Surjective f.left) :
    ∃ m : ℕ, 0 < m ∧ ∀ b : Weak.Pts B L, ∃ j : Weak.Pts J L,
      Additive.ofMul (j.toMul ≫ f) = m • b := by
  obtain ⟨m, hm, h⟩ := KLOS.AV.exists_quasi_section_points f hs
  refine ⟨m, hm, fun b => ?_⟩
  obtain ⟨j, hj⟩ := h b.toMul
  exact ⟨Additive.ofMul j, congrArg Additive.ofMul hj⟩

open MonoidalCategory in
/-- `B(F)` is finitely generated for every abelian variety `B/F` (`F` of characteristic `0`),
granted `Pic⁰` of pointed curves over `F` is finitely generated: `B` is a quotient of a Jacobian
(`exists_jacobian_surjection`) with a quasi-section, so `m • B(F) ⊆ J(F) = Pic⁰(Γ)`. -/
theorem fg_pts_of_picardFG (F : Type u) [Field F] [CharZero F] (hF : PicardFG F)
    (B : Over (Spec (.of F))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety F B] :
    AddGroup.FG (Weak.Pts B F) := by
  haveI : Infinite F := CharZero.infinite F
  obtain ⟨Γ, g, _, _, _, _, _, hdim, σ, hσ, J, _, _, _, φ, hφ, hs, ⟨e⟩⟩ :=
    exists_jacobian_surjection F B
  haveI := hφ
  have h1 : AddGroup.FG (Additive (𝟙_ (Over (Spec (.of F))) ⟶ J)) :=
    LN.addGroup_fg_of_equiv e.symm (hF Γ g hdim σ hσ)
  have h2 : AddGroup.FG (Weak.Pts J F) :=
    LN.addGroup_fg_of_equiv (Weak.ptsHomEquiv F J).symm h1
  obtain ⟨m, hm, hq⟩ := exists_quasi_section_pts φ hs
  exact LN.fg_pts_of_quasi_section φ m hm hq h2

/-- (RS, field theory) **A regular subfield of corank one.**  A field `K` finitely generated over
`ℚ` of transcendence degree `d + 1` contains a subfield `F`, finitely generated over `ℚ` of
transcendence degree `d` and algebraically closed in `K`, such that `K/F` is finitely generated of
transcendence degree one.

Proof: pick a transcendence basis `x₀, …, x_d` of `K/ℚ`, let `F₀ = ℚ(x₀, …, x_{d-1})` and `F` the
algebraic closure of `F₀` in `K`; `F/F₀` is finite since `K/F₀` is finitely generated of
transcendence degree one (the relative algebraic closure in a finitely generated extension is
finite), so `F` is f.g. over `ℚ` of transcendence degree `d`. -/
theorem exists_regular_subfield (K : Type u) [Field K] [CharZero K]
    (hK : Algebra.EssFiniteType ℚ K) (d : ℕ) (hd : Algebra.trdeg ℚ K = (d + 1 : ℕ)) :
    ∃ F : Subfield K, algebraicClosure F K = ⊥ ∧ Algebra.EssFiniteType ℚ F ∧
      Algebra.trdeg ℚ F = d ∧ Algebra.EssFiniteType F K ∧ Algebra.trdeg F K = 1 := by
  open IntermediateField in
  (
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' ℚ K
    have hcard : Cardinal.mk ι = (d + 1 : ℕ) := by
      have := hx.cardinalMk_eq_trdeg
      rw [hd] at this; exact this
    haveI : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
    obtain ⟨i0⟩ : Nonempty ι := by
      rw [← Cardinal.mk_ne_zero_iff, hcard]; simp
    set S : Set ι := {i0}ᶜ with hSdef
    have hS : Cardinal.mk S = d := by
      have h1 : Cardinal.mk (insert i0 S : Set ι) = Cardinal.mk S + 1 :=
        Cardinal.mk_insert (by simp [hSdef])
      have h2 : (insert i0 S : Set ι) = Set.univ := by
        ext i; by_cases h : i = i0 <;> simp [hSdef, h]
      rw [h2, Cardinal.mk_univ, hcard] at h1
      have : ((d + 1 : ℕ) : Cardinal) = (d : Cardinal) + 1 := by push_cast; rfl
      rw [this] at h1
      have h3 : (d : Cardinal) + (1 : ℕ) = Cardinal.mk S + (1 : ℕ) := by simpa using h1
      exact ((Cardinal.add_nat_inj 1).mp h3).symm
    let F₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (x '' S)
    let E : IntermediateField F₀ K := algebraicClosure F₀ K
    let G : IntermediateField ℚ K := E.restrictScalars ℚ
    have h1 : algebraicClosure G.toSubfield K = ⊥ := by
      have h := algebraicClosure.algebraicClosure_eq_bot F₀ K
      ext z
      have : z ∈ algebraicClosure G.toSubfield K ↔ z ∈ algebraicClosure E K := Iff.rfl
      rw [this, h]; exact Iff.rfl
    -- x i0 is transcendental over G
    have htr : Transcendental G (x i0) := by
      intro hal
      have hz : x i0 ∈ algebraicClosure G.toSubfield K := (mem_algebraicClosure_iff).2 hal
      rw [h1] at hz
      obtain ⟨g, hg⟩ := mem_bot.1 hz
      have hgE : x i0 ∈ E := by rw [← hg]; exact g.2
      have hF₀ : IsAlgebraic F₀ (x i0) := (mem_algebraicClosure_iff).1 hgE
      have : Transcendental F₀ (x i0) :=
        IntermediateField.transcendental_adjoin_iff.2 (hx.1.transcendental_adjoin (by simp [hSdef]))
      exact this hF₀
    have hmem : ∀ s : S, x s ∈ G := fun s =>
      (mem_algebraicClosure_iff (F := F₀) (E := K)).2
        (isAlgebraic_algebraMap (⟨x s, subset_adjoin ℚ _ ⟨s, s.2, rfl⟩⟩ : F₀))
    have hind : AlgebraicIndependent ℚ (fun s : S => (⟨x s, hmem s⟩ : G)) :=
      AlgebraicIndependent.of_comp G.val (hx.1.comp Subtype.val Subtype.val_injective)
    have hGfin : Algebra.EssFiniteType ℚ G := by
      haveI : Algebra.EssFiniteType F₀ K := Algebra.EssFiniteType.of_comp ℚ F₀ K
      haveI : FiniteDimensional F₀ E := finiteDimensional_algebraicClosure_of_essFiniteType F₀ K
      have hF₀ : Algebra.EssFiniteType ℚ F₀ :=
        IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))
      have : Algebra.EssFiniteType ℚ E := Algebra.EssFiniteType.comp ℚ F₀ E
      let φ : E →ₐ[ℚ] G :=
        { toFun := fun z => ⟨z.1, z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun r => Subtype.ext (by simp) }
      exact Algebra.EssFiniteType.of_surjective φ (fun g => ⟨⟨g.1, g.2⟩, Subtype.ext rfl⟩)
    have hGK : Algebra.EssFiniteType G K := Algebra.EssFiniteType.of_comp ℚ G K
    have hadd := trdeg_add_eq ℚ G (A := K)
    haveI : Algebra.Transcendental G K := ⟨⟨x i0, htr⟩⟩
    have hpos : 0 < Algebra.trdeg G K := trdeg_pos G K
    have hge : (d : Cardinal) ≤ Algebra.trdeg ℚ G := by
      have := hind.cardinalMk_le_trdeg
      simpa [hS] using this
    rw [hd] at hadd
    have hlt : Algebra.trdeg ℚ G < Cardinal.aleph0 := by
      refine lt_of_le_of_lt ?_ (Cardinal.natCast_lt_aleph0 (n := d + 1))
      rw [← hadd]; exact le_self_add
    have hlt2 : Algebra.trdeg G K < Cardinal.aleph0 := by
      refine lt_of_le_of_lt ?_ (Cardinal.natCast_lt_aleph0 (n := d + 1))
      rw [← hadd]; exact le_add_self
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt2
    rw [hm, hn] at hadd
    rw [hm] at hge
    rw [hn] at hpos
    have hadd' : m + n = d + 1 := by exact_mod_cast hadd
    have hge' : d ≤ m := by exact_mod_cast hge
    have hpos' : 0 < n := by exact_mod_cast hpos
    refine ⟨G.toSubfield, h1, hGfin, ?_, hGK, ?_⟩
    · show Algebra.trdeg ℚ G = d
      rw [hm]; congr 1; omega
    · show Algebra.trdeg G K = 1
      rw [hn]; congr 1; omega
  )


end KLOS.MordellWeil

end
