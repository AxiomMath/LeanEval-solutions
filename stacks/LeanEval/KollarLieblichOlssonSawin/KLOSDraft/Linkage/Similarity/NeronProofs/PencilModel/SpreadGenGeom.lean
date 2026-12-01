module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGenField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSteinPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormNonbase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormPencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadTwoAux2
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic

set_option maxSynthPendingDepth 3

/-!
# Sub-lemmas of `generic_geomConn`: the geometry of the closed fibres of `Γ ⟶ 𝔸¹_K`

Notation: `P ∈ K[t]` monic irreducible, `z_P = polyPoint P` the corresponding closed point of
`𝔸¹_K`, `Γ_{z} = graphFibre z` the (non-geometric) fibre of `graphToLine` over it.

Overview of the proof of `generic_geomConn` (see `SpreadGenWire.lean` for the assembly):

1. (`exists_stein_data`, proved) if some geometric generic fibre is disconnected there is a
   primitive `g ∈ K[t][y]`, irreducible over `K(t)`, of `y`-degree `≥ 2` and of positive `t`-degree,
   such that for all but finitely many `P`, if `g` has a root modulo `P` then `Γ_{z_P}` is
   disconnected.
2. (`infinite_monic_irreducible_roots`, proved in `SpreadGenField.lean`) there are infinitely many
   such `P`.  Hence `Γ_{z_P}` is disconnected for infinitely many `P`
   (`infinite_disconnected_fibres`, proved from 1 and 2).
3. (`exists_form_of_closedPoint`, proved) for every `P` the set `π₁(Γ_{z_P})` is the closed set
   `pencilFormZero g_P` of an irreducible binary form `g_P`, not containing the generic point of `S`.
4. (`exists_two_codimOne_of_disconnected`, proved) if `Γ_{z_P}` is disconnected then
   `π₁(Γ_{z_P})` contains two distinct codimension-one points of `S`.
5. (`isMinPt_and_not_irreducible`, proved) these are minimal points of `pencilFormZero g_P`, which
   is therefore reducible.
6. (`graphToS_injOn`, proved) `π₁` is injective off the base points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Polynomial

universe u

namespace KLOS.Lsim

/-! ### Closed points of `𝔸¹_K` and their fibres -/

section Points

variable {K : Type u} [Field K]

/-- The closed point `(P)` of `𝔸¹_K = Spec K[t]` attached to an irreducible polynomial `P`. -/
def polyPoint (P : K[X]) (hP : Irreducible P) : Line K :=
  (lineIso K).inv.base
    (show PrimeSpectrum K[X] from
      ⟨Ideal.span {P}, (Ideal.span_singleton_prime hP.ne_zero).2 hP.prime⟩)

/-- Distinct monic irreducible polynomials give distinct points of `𝔸¹_K`. -/
theorem polyPoint_injective {P P' : K[X]} (hm : P.Monic) (hm' : P'.Monic)
    (hP : Irreducible P) (hP' : Irreducible P') (h : polyPoint P hP = polyPoint P' hP') :
    P = P' := by
  have hinj : Function.Injective (lineIso K).inv.base := by
    intro a b hab
    have := congrArg (lineIso K).hom.base hab
    simpa [← Scheme.Hom.comp_apply] using this
  have h1 := hinj h
  have h2 : Ideal.span {P} = Ideal.span {P'} := congrArg (fun q : PrimeSpectrum K[X] => q.asIdeal) h1
  exact eq_of_monic_of_associated hm hm' (Ideal.span_singleton_eq_span_singleton.1 h2)

/-- The point `polyPoint P` of `𝔸¹_K` is closed. -/
theorem isClosed_polyPoint {P : K[X]} (hP : Irreducible P) :
    IsClosed ({polyPoint P hP} : Set (Line K)) := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  have h1 : IsClosed ({(⟨Ideal.span {P}, hmax.isPrime⟩ : PrimeSpectrum K[X])} :
      Set (PrimeSpectrum K[X])) := by
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    exact hmax
  have h2 := (lineIso K).inv.isClosedEmbedding.isClosedMap _ h1
  have e : ({polyPoint P hP} : Set (Line K)) = (lineIso K).inv.base ''
      {(⟨Ideal.span {P}, hmax.isPrime⟩ : PrimeSpectrum K[X])} := (Set.image_singleton).symm
  rw [e]
  exact h2

/-- `P` vanishes at the point `polyPoint P` of `𝔸¹_K = Spec K[X]`, and only there. -/
theorem polyPoint_spec {P : K[X]} (hP : Irreducible P) :
    (∀ y : Spec (CommRingCat.of K[X]), P ∈ (y : PrimeSpectrum K[X]).asIdeal →
      y = (lineIso K).hom.base (polyPoint P hP)) ∧
    P ∈ (((lineIso K).hom.base (polyPoint P hP) : Spec (CommRingCat.of K[X])) :
      PrimeSpectrum K[X]).asIdeal := by
  have hmax : (Ideal.span {P}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP
  have e : (lineIso K).hom.base (polyPoint P hP) =
      (⟨Ideal.span {P}, hmax.isPrime⟩ : PrimeSpectrum K[X]) := by
    have := congrArg (fun g => g.base (⟨Ideal.span {P}, hmax.isPrime⟩ : PrimeSpectrum K[X]))
      (lineIso K).inv_hom_id
    exact this
  rw [e]
  refine ⟨fun y hy => ?_, Ideal.subset_span rfl⟩
  have h : Ideal.span {P} ≤ (y : PrimeSpectrum K[X]).asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).2 hy
  exact PrimeSpectrum.ext (hmax.eq_of_le (y : PrimeSpectrum K[X]).isPrime.ne_top h).symm

end Points

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- The fibre of `Γ ⟶ 𝔸¹_K` over the point `z` of `𝔸¹_K` (a scheme over `κ(z)`). -/
abbrev graphFibre (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) (z : Line K) :
    Scheme.{u} :=
  pullback (graphToLine L s₀ s₁ gS) ((Line K).fromSpecResidueField z)

/-! ### `π₁` is injective off the base points -/

/-- **`π₁ : Γ ⟶ S` is injective off the base points** (equivalently, a non-base point of `S` lies in
exactly one member of the pencil, and at most one point of `Γ` lies over it): over the open
`s₁ ≠ 0` the projection is an isomorphism, and a point of `Γ` over a point where `s₁` vanishes
lies over a base point. -/
theorem graphToS_injOn {w w' : graphZ L s₀ s₁}
    (h : (graphToS L s₀ s₁).base w = (graphToS L s₀ s₁).base w')
    (hx : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₀ ∩ zeroSetOf L s₁) : w = w' := by
  have h1 : (graphToS L s₀ s₁).base w ∉ zeroSetOf L s₁ :=
    fun h1 => hx ⟨graphToS_mem_zeroSetOf_zero w h1, h1⟩
  let U : S.Opens := ⟨Stacks.Ample.nonvanishingLocus L s₁,
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus S L s₁⟩
  have hU : ∀ x ∈ U, x ∉ zeroSetOf L s₁ := fun x hx hx' => hx' hx
  obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁) U hU
  have hmem : ∀ v : graphZ L s₀ s₁, (graphToS L s₀ s₁).base v ∉ zeroSetOf L s₁ →
      v ∈ graphToS L s₀ s₁ ⁻¹ᵁ U := fun v hv => by
    show (graphToS L s₀ s₁).base v ∈ U
    simpa [U, zeroSetOf] using hv
  have hw : w' ∈ graphToS L s₀ s₁ ⁻¹ᵁ U := hmem w' (h ▸ h1)
  let a : (graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme := ⟨w, hmem w h1⟩
  let a' : (graphToS L s₀ s₁ ⁻¹ᵁ U).toScheme := ⟨w', hw⟩
  have hga : U.ι.base (g'.base a) = (graphToS L s₀ s₁).base w := by
    exact (congrArg (fun f => f.base a) hcomm).symm
  have hga' : U.ι.base (g'.base a') = (graphToS L s₀ s₁).base w' := by
    exact (congrArg (fun f => f.base a') hcomm).symm
  have hUinj : Function.Injective U.ι.base := U.ι.isOpenEmbedding.injective
  haveI := hg'
  have hgi : Function.Injective g'.base := (Scheme.Hom.isOpenEmbedding g').injective
  have : a = a' := hgi (hUinj (hga.trans (h.trans hga'.symm)))
  exact congrArg Subtype.val this

/-! ### Minimal points of the member -/

/-- Two distinct codimension-one points of `S` in a closed set `M` which does not contain the
generic point of `S` are minimal points of `M`, and `M` is reducible. -/
theorem isMinPt_and_not_irreducible [IrreducibleSpace S] [IsLocallyNoetherian S] {M : Set S}
    (hM : IsClosed M) (hgen : ∀ z ∈ M, closure ({z} : Set S) ≠ Set.univ) {y₁ y₂ : CodimOne S}
    (h₁ : y₁.1 ∈ M) (h₂ : y₂.1 ∈ M) (hne : y₁ ≠ y₂) :
    IsMinPt M y₁.1 ∧ IsMinPt M y₂.1 ∧ ¬ IsIrreducible M := by
  have hmin : ∀ y : CodimOne S, y.1 ∈ M → IsMinPt M y.1 := by
    intro y hy
    refine ⟨hy, fun z hz hzy => ?_⟩
    by_contra hne'
    have hdim : ringKrullDim (S.presheaf.stalk y.1) = 1 := by
      rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
      exact_mod_cast y.2
    have hz0 := isMinPt_univ_of_specializes_of_ne hdim hzy hne'
    have hzg : z = genericPoint S := (hz0.2 _ trivial (genericPoint_specializes z)).symm
    exact hgen z hz (by rw [hzg]; exact (genericPoint_spec S).def)
  refine ⟨hmin y₁ h₁, hmin y₂ h₂, fun hirr => ?_⟩
  have hη := hirr.isGenericPoint_genericPoint_closure
  rw [hM.closure_eq] at hη
  have hηM : hirr.genericPoint ∈ M := hη.mem
  have e1 := (hmin y₁ h₁).2 _ hηM (hη.specializes h₁)
  have e2 := (hmin y₂ h₂).2 _ hηM (hη.specializes h₂)
  exact hne (Subtype.ext (e1.symm.trans e2))

/-! ### The proved geometric inputs -/

/-- **Stein factorisation data** (steps (1)–(4) of the proof of `generic_geomConn`).  Suppose some
geometric generic fibre of `Γ ⟶ 𝔸¹_K` is disconnected.  Then there is a primitive polynomial
`g ∈ K[t][y]`, irreducible over `K(t)`, of `y`-degree `≥ 2` and with positive `t`-degree
(`¬ ∃ g₀ ∈ K[y], g = g₀`), and a finite set `F` of polynomials, such that for every irreducible
`P ∉ F`, if `g` has a root modulo `P` then the fibre `Γ_{z_P}` is disconnected.

Math.  `Γ` is integral (a Cartier divisor in `𝔸¹_S`, birational to `S`), proper and flat over
`𝔸¹_K`, with `K(Γ) = K(S) ∋ t = -s₀/s₁`.  `E = H⁰(Γ_η, 𝒪)` is a finite field extension of `K(t)`
inside `K(S)`; as `char K = 0`, `Γ_η` is geometrically connected iff `E = K(t)`, so `d = [E : K(t)] ≥ 2`
and `E = K(t)[y]/(g)`, `g ∈ K[t][y]` primitive irreducible of degree `d`.  If `g` had `t`-degree `0`
then `K[y]/(g)` would be a proper finite extension of `K` inside `K(S)`, contradicting
`NPVar.algClosed`.  Let `Q = Spec π_*𝒪_Γ` (finite over `𝔸¹_K`, `Γ ⟶ Q` surjective); over the open set
where the leading coefficient and the discriminant of `g` are invertible it is `K[t][y]/(g)`,
finite étale of degree `d`.  For `P` outside the (finite) complement `F` and with a root `a` of `g`
modulo `P`, `Q_{z_P} = κ(z_P)[y]/(g)` has the factor `(y - a)` coprime to the cofactor of degree
`d - 1 ≥ 1`, so is a product of `≥ 2` fields, and its image `Γ_{z_P}` is disconnected. -/
theorem exists_stein_data (H : PencilHyp gS L s₀ s₁ r p V G J B)
    (hdisc : ∃ (E : Type u) (_ : Field E) (y : Spec (.of E) ⟶ Line K),
      (∀ x, y.base x = genericPoint (Line K)) ∧
        ¬ ConnectedSpace (pullback (graphToLine L s₀ s₁ gS) y : Scheme.{u})) :
    ∃ g : K[X][X], g.IsPrimitive ∧ 2 ≤ g.natDegree ∧
      Irreducible (g.map (algebraMap K[X] (RatFunc K))) ∧ (¬ ∃ g₀ : K[X], g = g₀.map C) ∧
      ∃ F : Finset K[X], ∀ (P : K[X]) (hP : Irreducible P), P.Monic → P ∉ F →
        (∃ a : K[X], P ∣ g.eval a) →
        ¬ ConnectedSpace (graphFibre L s₀ s₁ gS (polyPoint P hP)) := by
  obtain ⟨E, _, y, -, hy⟩ := hdisc
  have hy' : ¬ ConnectedSpace (pullback (graphToSpecPoly L s₀ s₁ gS) (y ≫ (lineIso K).hom) :
      Scheme.{u}) :=
    fun h => hy ((connectedSpace_pullback_comp_iso (graphToLine L s₀ s₁ gS) (lineIso K) y).1 h)
  obtain ⟨g, hg, hdeg, hirr, hnc, F, hF⟩ := exists_stein_data_graph H ⟨E, ‹_›, _, hy'⟩
  refine ⟨g, hg, hdeg, hirr, hnc, F, fun P hP hm hPF hroot => ?_⟩
  have hpt : (lineIso K).hom (polyPoint P hP) = closedPt P hP := by
    exact (Scheme.homeoOfIso (lineIso K)).apply_symm_apply _
  have := hF P hP hm hPF hroot
  rw [← hpt, connectedSpace_fiber_comp_iso] at this
  exact this

/-- **Infinitely many closed fibres of `Γ ⟶ 𝔸¹_K` are disconnected** if one geometric generic fibre
is (from `exists_stein_data` and the field-theoretic `infinite_monic_irreducible_roots`). -/
theorem infinite_disconnected_fibres (H : PencilHyp gS L s₀ s₁ r p V G J B)
    (hdisc : ∃ (E : Type u) (_ : Field E) (y : Spec (.of E) ⟶ Line K),
      (∀ x, y.base x = genericPoint (Line K)) ∧
        ¬ ConnectedSpace (pullback (graphToLine L s₀ s₁ gS) y : Scheme.{u})) :
    {P : K[X] | P.Monic ∧ ∃ hP : Irreducible P,
      ¬ ConnectedSpace (graphFibre L s₀ s₁ gS (polyPoint P hP))}.Infinite := by
  haveI := H.hS.charZero
  haveI : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  obtain ⟨g, hg, -, -, hnc, F, hF⟩ := exists_stein_data H hdisc
  refine ((infinite_monic_irreducible_roots g hg hnc).diff F.finite_toSet).mono ?_
  rintro P ⟨⟨hm, hirr, a, ha⟩, hPF⟩
  exact ⟨hm, hirr, hF P hirr hm (by simpa using hPF) ⟨a, ha⟩⟩

/-- **The image of a closed fibre is a member of the pencil** (step (5)).  For every irreducible `P`
the image `π₁(Γ_{z_P})` is the closed set `pencilFormZero g_P` of an irreducible binary form `g_P`
(the homogenisation `Y^{deg P} P(X/Y)` of `P`), and it does not contain the generic point of `S`.

Math.  Over a non-base point `x`, a point of `Γ` over `x` is the pair `(x, t = -s₀/s₁)`, with residue
field `κ(x)(t)`; it lies over `z_P` iff `P(t) = 0` in `κ(x)`, i.e. `g_P(s₀, -s₁)(x) = 0`.  Over a base
point both sides hold (the fibre of `Γ` over a base point is the whole line, and `g_P` is homogeneous of
positive degree).  Closedness: `Γ_z ⟶ S ×_K κ(z)` is a closed immersion and `S ×_K κ(z) ⟶ S` is finite
(`κ(z)/K` is finite).  The generic point `η` of `S` is not in the image: otherwise `t = -s₀/s₁ ∈ K(S)`
is a root of `P`, hence algebraic over `K`, hence in `K` (`NPVar.algClosed`) and the pencil would
be degenerate (`s₀ + t s₁ = 0`), contradicting `hBirr`/`hG`. -/
theorem exists_form_of_closedPoint (H : PencilHyp gS L s₀ s₁ r p V G J B) (P : K[X])
    (hP : Irreducible P) :
    ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      IsClosed (pencilFormZero L s₀ s₁ gS g) ∧
      (∀ z ∈ pencilFormZero L s₀ s₁ gS g, closure ({z} : Set S) ≠ Set.univ) ∧
      ∀ x : S, x ∈ pencilFormZero L s₀ s₁ gS g ↔
        ∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPoint P hP ∧
          (graphToS L s₀ s₁).base w = x := by
  obtain ⟨g, hg, hirr, hdeg⟩ := exists_homogenization P hP
  have hP0 : P ≠ 0 := hP.ne_zero
  -- the unit data at a point where `s₁` does not vanish
  have unitData : ∀ x : S, x ∉ zeroSetOf L s₁ → ∃ (e : _) (a b t : S.presheaf.stalk x),
      Stacks.Divisors.IsStalkBasis L x e ∧ (L.presheaf.Γgerm x).hom s₀ = a • e ∧
        (L.presheaf.Γgerm x).hom s₁ = b • e ∧ t * (-b) = a ∧ b ≠ 0 := by
    intro x h1
    obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
    have hbm : b ∉ IsLocalRing.maximalIdeal (S.presheaf.stalk x) :=
      fun h => h1 ((mem_zeroSetOf_iff_of_basis s₁ x e he b hb).2 h)
    have hbu : IsUnit b := by simpa using hbm
    refine ⟨e, a, b, -a * ↑(hbu.unit⁻¹), he, ha, hb, ?_, hbu.ne_zero⟩
    have : b * ↑(hbu.unit⁻¹) = 1 := hbu.mul_val_inv
    calc -a * ↑(hbu.unit⁻¹) * -b = a * (b * ↑(hbu.unit⁻¹)) := by ring
      _ = a := by rw [this, mul_one]
  have key : ∀ x : S, x ∈ pencilFormZero L s₀ s₁ gS g ↔
      ∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPoint P hP ∧
        (graphToS L s₀ s₁).base w = x := by
    intro x
    by_cases h1 : x ∈ zeroSetOf L s₁
    · by_cases h0 : x ∈ zeroSetOf L s₀
      · exact ⟨fun _ => exists_point_of_mem_base P hP h0 h1,
          fun _ => mem_pencilFormZero_of_mem_base hg h0 h1⟩
      · refine ⟨fun h => absurd h (notMem_pencilFormZero_of_mem_one_notMem_zero hP0 hg h1 h0), ?_⟩
        rintro ⟨w, -, hw⟩
        subst hw
        exact absurd (graphToS_mem_zeroSetOf_zero w h1) h0
    · obtain ⟨e, a, b, t, he, ha, hb, ht, -⟩ := unitData x h1
      rw [mem_pencilFormZero_iff_eval_mem hg h1 e he a b ha hb t ht]
      exact (exists_point_iff_eval_mem P hP h1 e he a b ha hb t ht).symm
  refine ⟨g, hdeg ▸ hg.homog, hirr, isClosed_pencilFormZero hP0 hg, ?_, key⟩
  intro z hz hcl
  by_cases h1 : z ∈ zeroSetOf L s₁
  · by_cases h0 : z ∈ zeroSetOf L s₀
    · -- `z` is a base point, hence a closed point
      have hz' : z ∈ Set.range p := H.hbase ▸ (⟨h0, h1⟩ : z ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁)
      obtain ⟨i, rfl⟩ := hz'
      have hsub : ∀ a b : S, a = b := by
        intro a b
        have ha : a ∈ closure ({p i} : Set S) := by rw [hcl]; trivial
        have hb : b ∈ closure ({p i} : Set S) := by rw [hcl]; trivial
        rw [(H.hpc i).closure_eq] at ha hb
        exact (Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm
      haveI : Subsingleton S := ⟨hsub⟩
      haveI : DiscreteTopology S := Subsingleton.discreteTopology
      have h0' : topologicalKrullDim S ≤ 0 := topologicalKrullDim_zero_of_discreteTopology S
      rw [H.hdim] at h0'
      norm_num at h0'
    · exact notMem_pencilFormZero_of_mem_one_notMem_zero hP0 hg h1 h0 hz
  · obtain ⟨e, a, b, t, he, ha, hb, ht, hb0⟩ := unitData z h1
    have hroot := (mem_pencilFormZero_iff_eval_mem hg h1 e he a b ha hb t ht).1 hz
    obtain ⟨c, hc⟩ := exists_const_of_root H hP0 hcl e he a b ha hb t ht hroot hb0
    exact false_of_generic_mem_pencil H c z hcl hc

/-- **A disconnected closed fibre has two distinct codimension-one points in its image** (step (5)).

Math.  `Γ ⟶ 𝔸¹_K` is flat (`Γ` integral, `𝔸¹_K` a regular curve, dominant) with `Γ` of pure
dimension `2`, so every irreducible component of `Γ_z` has dimension `1`.  The fibre of `Γ_z` over
a base point `p_i` is the single point `(p_i, z)` (zero-dimensional), so every component of `Γ_z`
has a generic point `w` over a non-base point.  If `Γ_z` is disconnected, take the generic points
`w₁, w₂` of components lying in two different connected components.  Then `π₁(w_i)` has codimension
one in `S` (it lies in the proper closed set `π₁(Γ_z)` of dimension `≤ 1` and is not the generic point),
and `π₁(w₁) ≠ π₁(w₂)` since `π₁` is injective off the base points (`graphToS_injOn`) and
`w₁ ≠ w₂`. -/
theorem exists_two_codimOne_of_disconnected (H : PencilHyp gS L s₀ s₁ r p V G J B) (P : K[X])
    (hP : Irreducible P) (hd : ¬ ConnectedSpace (graphFibre L s₀ s₁ gS (polyPoint P hP))) :
    ∃ y₁ y₂ : CodimOne S, y₁ ≠ y₂ ∧
      (∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPoint P hP ∧
        (graphToS L s₀ s₁).base w = y₁.1) ∧
      (∃ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPoint P hP ∧
        (graphToS L s₀ s₁).base w = y₂.1) := by
  have hz := isClosed_polyPoint hP
  haveI := noetherianSpace_graphZ H
  have hgen : ∀ w : graphZ L s₀ s₁, (graphToLine L s₀ s₁ gS).base w = polyPoint P hP →
      closure ({(graphToS L s₀ s₁).base w} : Set S) ≠ Set.univ := by
    obtain ⟨g, -, -, -, hg, hiff⟩ := exists_form_of_closedPoint H P hP
    intro w hw
    exact hg _ ((hiff _).2 ⟨w, hw, rfl⟩)
  obtain ⟨w₁, w₂, h₁, h₂, hne⟩ := exists_two_isMinPt_of_not_connected
    (graphToLine L s₀ s₁ gS) (polyPoint P hP) hz (fibre_nonempty H _) hd
  obtain ⟨ha, haz⟩ := polyPoint_spec hP
  have hb₁ := notMem_base_of_isMinPt H _ P ha haz hz h₁
  have hb₂ := notMem_base_of_isMinPt H _ P ha haz hz h₂
  have hc₁ := coheight_eq_one_of_isMinPt H _ P ha haz (hgen _ h₁.1) h₁ hb₁
  have hc₂ := coheight_eq_one_of_isMinPt H _ P ha haz (hgen _ h₂.1) h₂ hb₂
  refine ⟨⟨_, hc₁⟩, ⟨_, hc₂⟩, ?_, ⟨w₁, h₁.1, rfl⟩, ⟨w₂, h₂.1, rfl⟩⟩
  intro h
  exact hne (graphToS_injOn (congrArg Subtype.val h) hb₁)

end KLOS.Lsim

end
