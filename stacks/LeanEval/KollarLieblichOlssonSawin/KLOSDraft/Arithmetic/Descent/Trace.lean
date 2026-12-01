module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSum

set_option maxSynthPendingDepth 3

/-!
# D5a: existence of the Chow trace (see `blueprint/B-descent.md`, §6)

See `TraceCore.lean` for the definitions of constant pairs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-! ### Inputs from the theory of abelian varieties (not in the tree)

These four statements are the geometric content of the Chow trace (Conrad, *Chow's K/k-image and
K/k-trace, and the Lang–Néron theorem*, §6); they need homomorphisms/images/quotients of abelian
schemes and Poincaré reducibility. -/

/-- The dimension of a constant pair is bounded (by the relative dimension of `𝒥 → U`): a finite
generic kernel forces `dim B ≤ dim` of the generic fibre of `𝒥`. -/
theorem CPair.dim_bound (U : Over (Spec (.of k))) (𝒥 : Over U.left) [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    [IsIntegral U.left] :
    ∃ N : ℕ, ∀ p : CPair U 𝒥, Stacks.Groupoids.abelianVarietyDimension p.B ≤ N :=
  ⟨Stacks.Groupoids.abelianVarietyDimension (genFib U 𝒥), fun p =>
    exists_dim_bound 𝒥 p.B p.τ p.isConst⟩

/-- A pair factoring through another (up to isogeny) has smaller or equal dimension. -/
theorem CPair.Le.dim_le {U : Over (Spec (.of k))} {𝒥 : Over U.left} [GrpObj 𝒥]
    [IsAbelianScheme 𝒥] [IsIntegral U.left] {p q : CPair U 𝒥} (h : p.Le q) :
    Stacks.Groupoids.abelianVarietyDimension p.B ≤ Stacks.Groupoids.abelianVarietyDimension q.B :=
  exists_dim_le 𝒥 p q h

/-- If `p ⪯ q` and `dim q ≤ dim p` then `q ⪯ p` (an isogeny has an inverse up to a multiple).
(`TraceSum.lean`.) -/
theorem CPair.Le.symm_of_dim_le [CharZero k] {U : Over (Spec (.of k))} [LocallyOfFiniteType U.hom]
    [IsIntegral U.left] {𝒥 : Over U.left} [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    {p q : CPair U 𝒥} (h : p.Le q)
    (hd : Stacks.Groupoids.abelianVarietyDimension q.B ≤
      Stacks.Groupoids.abelianVarietyDimension p.B) : q.Le p :=
  CPair.Le.symm_of_dim_le' h hd

/-- The sum of two constant pairs (Conrad §6; `TraceSum.lean`, modulo Poincaré reducibility in the
form `KLOS.AV.exists_poincare_factor`). -/
theorem CPair.exists_sum [IsAlgClosed k] [CharZero k] {U : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] [IsSeparated U.hom] [IsIntegral U.left] {𝒥 : Over U.left}
    [GrpObj 𝒥] [IsAbelianScheme 𝒥] (p q : CPair U 𝒥) :
    ∃ s : CPair U 𝒥, p.Le s ∧ q.Le s :=
  CPair.exists_sum' p q

/-- The zero pair `(0, 0)`. -/
theorem CPair.nonempty (U : Over (Spec (.of k))) (𝒥 : Over U.left) [GrpObj 𝒥] [IsAbelianScheme 𝒥]
    [IsIntegral U.left] : Nonempty (CPair U 𝒥) := by
  open CartesianMonoidalCategory MonoidalCategory in
  let τ : constOver U (𝟙_ (Over (Spec (.of k)))) ⟶ 𝒥 := toUnit _ ≫ η[𝒥]
  have h1 : (𝟙_ (Over (Spec (.of k)))).hom = 𝟙 (Spec (.of k)) := rfl
  haveI : IsAbelianVariety k (𝟙_ (Over (Spec (.of k)))) := by
    have hg : GeometricallyIntegral (𝟙 (Spec (.of k))) :=
      ⟨fun K _ y Z fst snd h => by
        haveI : IsIso snd := h.isIso_snd_of_isIso
        haveI : IsOpenImmersion snd := inferInstance
        haveI : Nonempty Z := ⟨(inv snd) (Classical.arbitrary _)⟩
        exact isIntegral_of_isOpenImmersion snd⟩
    have hp : IsProper (𝟙 (Spec (.of k))) := inferInstance
    have hi : IsIntegral (Spec (.of k)) := inferInstance
    have hv : IsProperVariety k (𝟙 (Spec (.of k))) := {}
    exact @IsAbelianVariety.mk k _ _ _ hv hg
  haveI : IsSeparated 𝒥.hom := inferInstance
  haveI : IsClosedImmersion η[𝒥].left := KLOS.Descent.isClosedImmersion_unit 𝒥
  have hiso : IsIso (toUnit (constOver U (𝟙_ (Over (Spec (.of k)))))).left := by
    show IsIso (pullback.snd _ _)
    haveI : IsIso (𝟙_ (Over (Spec (.of k)))).hom := inferInstanceAs (IsIso (𝟙 _))
    infer_instance
  haveI : IsClosedImmersion τ.left := by
    show IsClosedImmersion ((toUnit (constOver U (𝟙_ (Over (Spec (.of k)))))).left ≫ η[𝒥].left)
    infer_instance
  haveI : Nonempty U.left := inferInstance
  refine ⟨⟨𝟙_ _, τ, ⟨inferInstance, inferInstance, ⟨⊤, ⟨⟨(Classical.arbitrary U.left), trivial⟩⟩, ?_⟩⟩⟩⟩
  infer_instance

/-- **D5a. Existence of the Chow trace** of an abelian scheme `𝒥 → U` over an algebraically closed
field of characteristic zero. -/
theorem exists_chow_trace [IsAlgClosed k] [CharZero k] (U : Over (Spec (.of k)))
    [IsIntegral U.left] [LocallyOfFiniteType U.hom] [IsSeparated U.hom] (𝒥 : Over U.left)
    [GrpObj 𝒥] [IsAbelianScheme 𝒥] :
    ∃ (B : Over (Spec (.of k))) (_ : GrpObj B) (τ : constOver U B ⟶ 𝒥),
      IsMaxConstantPair U 𝒥 B τ := by
  haveI := CPair.nonempty U 𝒥
  choose s hs₁ hs₂ using fun p q : CPair U 𝒥 => CPair.exists_sum p q
  obtain ⟨m, hm⟩ := exists_top_of_dim (P := CPair U 𝒥) CPair.Le CPair.Le.trans
    (fun p => Stacks.Groupoids.abelianVarietyDimension p.B) (CPair.dim_bound U 𝒥)
    (fun _ _ h => CPair.Le.dim_le h) (fun _ _ h hd => CPair.Le.symm_of_dim_le h hd) s hs₁ hs₂
  refine ⟨m.B, inferInstance, m.τ, m.isConst, fun B' _ τ' hc => ?_⟩
  obtain ⟨n, h, hn, hh, e⟩ := hm ⟨B', τ', hc⟩
  exact ⟨n, h, hn, hh, e⟩

end KLOS.Descent

end
