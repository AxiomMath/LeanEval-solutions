module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.LeafA
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.PencilLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBaseReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBaseConn

set_option maxSynthPendingDepth 3

/-!
# `PicBase`: the `W`-level data of a `GraphModel` and its `Pic = Cl` input  (book 8.4.7 step (d))

`W = graphOver L s₀ s₁ gS Uo` is isomorphic to `T_K` (`GraphModel.e`).  All the `Pic`-computations
are done on `W`; `πW = e⁻¹ ≫ π₁ : W ⟶ V` and `ψW u = ψ u ≫ e : C_{par u} ⟶ W` are the transported
projection and fibre inclusions.  The three leaves below say that `W` is an integral locally
noetherian scheme with factorial local rings (so `c₁ : Pic W ≃ Cl W`, Stacks 0BE9).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- The transported projection `π₁ : W ⟶ V`. -/
def GraphModel.πW (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    graphOver L s₀ s₁ gS P.Uo ⟶ V.toScheme :=
  P.e.inv ≫ P.π₁

/-- The transported fibre inclusion `C_{par u} ⟶ W`. -/
def GraphModel.ψW (P : GraphModel L s₀ s₁ gS r p V G J B hG) (u) :
    pencilMember L s₀ s₁ (P.par u) gS ⟶ graphOver L s₀ s₁ gS P.Uo :=
  P.ψ u ≫ P.e.hom

theorem GraphModel.πW_ι (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    P.πW ≫ V.ι = graphOverToS L s₀ s₁ gS P.Uo := by
  rw [GraphModel.πW, Category.assoc, P.π₁_e, Iso.inv_hom_id_assoc]

theorem GraphModel.π₁_eq (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    P.π₁ = P.e.hom ≫ P.πW := by
  simp [GraphModel.πW]

/-- `W` is reduced: smooth over the reduced `𝔸¹_K`. -/
theorem GraphModel.isReduced_W (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    IsReduced (graphOver L s₀ s₁ gS P.Uo) := by
  haveI := P.smooth_W
  haveI := SmoothOfRelativeDimension.smooth 1 (graphOverToLine L s₀ s₁ gS P.Uo)
  exact smooth_over_line_isReduced (graphOverToLine L s₀ s₁ gS P.Uo)

/-- `W` is irreducible: `T_K → U_K` is smooth (hence flat, l.f.p., open) with geometrically connected
fibres, which are smooth over a field and connected, hence irreducible; `U_K ≅ U₀ ⊂ 𝔸¹_K` is irreducible
(`Stacks 004Z`/`00I6`: `irreducibleSpace_of_isOpenMap_dense_irreducible_fibres`). -/
theorem GraphModel.irreducible_W (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    IrreducibleSpace (graphOver L s₀ s₁ gS P.Uo) := by
  letI := P.instField
  letI := P.instAlg
  haveI := P.smooth_W
  haveI := SmoothOfRelativeDimension.smooth 1 (graphOverToLine L s₀ s₁ gS P.Uo)
  haveI : ConnectedSpace (graphOver L s₀ s₁ gS P.Uo) :=
    (P.e.hom.homeomorph.connectedSpace_iff).mp (connectedSpace_baseChangeK P.setting K)
  exact smooth_over_line_irreducible (graphOverToLine L s₀ s₁ gS P.Uo)

/-- `W` is integral. -/
theorem GraphModel.isIntegral_W (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    IsIntegral (graphOver L s₀ s₁ gS P.Uo) := by
  haveI := P.isReduced_W
  haveI := P.irreducible_W
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- `W` is locally noetherian (smooth, hence locally of finite type, over `U₀ ⊂ 𝔸¹_K`). -/
theorem GraphModel.isLocallyNoetherian_W (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo) := by
  haveI : LocallyOfFiniteType (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) := inferInstance
  haveI : IsLocallyNoetherian 𝔸(PUnit.{u+1}; Spec (.of K)) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))
  haveI := P.smooth_W
  haveI := SmoothOfRelativeDimension.smooth 1 (graphOverToLine L s₀ s₁ gS P.Uo)
  exact LocallyOfFiniteType.isLocallyNoetherian (graphOverToLine L s₀ s₁ gS P.Uo)

/-- **EXTERNAL**: a scheme smooth over a regular scheme (here `𝔸¹_K`) is regular; stated for `W`. -/
theorem GraphModel.regular_W (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (x : graphOver L s₀ s₁ gS P.Uo) :
    IsRegularLocalRing ((graphOver L s₀ s₁ gS P.Uo).presheaf.stalk x) := by
  haveI := P.smooth_W
  haveI := SmoothOfRelativeDimension.smooth 1 (graphOverToLine L s₀ s₁ gS P.Uo)
  exact ((isRegular_iff_regular_stalks _).mp
    (smooth_over_line_isRegular (graphOverToLine L s₀ s₁ gS P.Uo))).2 x

/-- `W` is regular (smooth over the regular `U₀`), so all its local rings are factorial. -/
theorem GraphModel.ufd_W (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    ∀ x : graphOver L s₀ s₁ gS P.Uo,
      UniqueFactorizationMonoid ((graphOver L s₀ s₁ gS P.Uo).presheaf.stalk x) := fun x =>
  haveI := P.regular_W x
  haveI : IsDomain ((graphOver L s₀ s₁ gS P.Uo).presheaf.stalk x) :=
    isDomain_of_isRegularLocalRing_aux _ _ (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
  KLOS.Abh.PL.uniqueFactorizationMonoid_of_isRegularLocalRing _

theorem isRegularLocalRing_of_isField {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (h : IsField R) : IsRegularLocalRing R := by
  letI := h.toField
  constructor
  have : IsLocalRing.maximalIdeal R = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  rw [this, ringKrullDim_eq_zero_of_field]
  simp

/-- `V` (the regular locus of the integral noetherian `S`) is an integral scheme: it contains the
generic point of `S`, whose stalk is a field. -/
theorem isIntegral_regularLocus [IsIntegral S] [IsLocallyNoetherian S]
    (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)}) :
    IsIntegral V.toScheme := by
  have : genericPoint S ∈ V := by
    rw [← SetLike.mem_coe, hV]
    haveI : IsNoetherianRing (S.presheaf.stalk (genericPoint S)) := inferInstance
    exact isRegularLocalRing_of_isField (Field.toIsField ↑(S.presheaf.stalk (genericPoint S)))
  haveI : Nonempty V.toScheme := ⟨⟨_, this⟩⟩
  infer_instance

end

section Aux

variable {A C ι : Type*} [AddCommGroup A] [AddCommGroup C]

theorem eq_sum_of_map_eq (c : A →+ C) (hinj : Function.Injective c) (s : Finset ι) (a : A)
    (m : ι → ℕ) (E : ι → A) (z : ι → C) (hE : ∀ i, c (E i) = z i)
    (h : c a = ∑ i ∈ s, (m i : ℤ) • z i) : a = ∑ i ∈ s, m i • E i := by
  apply hinj
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, natCast_zsmul, hE]

theorem map_add_sum_eq_zero (c : A →+ C) (hinj : Function.Injective c) (s : Finset ι) (a : A)
    (n : ι → ℤ) (E : ι → A) (z : ι → C) (hE : ∀ i, c (E i) = z i) :
    a + ∑ i ∈ s, n i • E i = 0 ↔ c a + ∑ i ∈ s, n i • z i = 0 := by
  have : c (a + ∑ i ∈ s, n i • E i) = c a + ∑ i ∈ s, n i • z i := by
    rw [map_add, map_sum]; simp only [map_zsmul, hE]
  rw [← this, ← map_zero c]
  exact hinj.eq_iff.symm

end Aux

end KLOS.Lsim

end
