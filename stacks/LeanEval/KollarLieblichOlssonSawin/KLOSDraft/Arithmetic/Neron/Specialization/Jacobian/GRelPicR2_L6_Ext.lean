module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Pic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Cls
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_GenMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_ExtGalois
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Family

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: the EXTERNAL facts about `Pic(T_ψ)` used by `modelAJ_of_poincare`

Three TRUE statements about the Picard groups of the fibres `T_ψ` of the smooth projective
geometrically connected curve fibration `π : T → U`, each a standard fact whose proof is not in the
project yet.  `modelAJ_of_poincare` is proved from them.

* `pic0_baseChange_ker` — `Pic⁰(X) → Pic⁰(X_{L'})` is injective for a proper geometrically integral
  curve `X/L` (kernel `= H¹(Gal, L'^×) = 0`, or `Pic(X) ↪ Pic_{X/L}(L)`, Stacks 0B9U/0E0L,
  `Pless.injective_toPicardFunctorHom_field`).
* `pic0_galois_descent` — if `X/L` has an `L`-point and `L'/L` is finite Galois, a Galois-invariant
  class of `Pic⁰(X_{L'})` comes from `Pic⁰(X)` (the Brauer obstruction vanishes because of the
  point: `Pic(X) = Pic(X_{L'})^{Gal}`; also follows from `CurveAJ` + Galois descent of `J(L')`).
* `pic_trivial_on_fibres_cover` — the extension of `pic_trivial_on_fibres` (L5) from the base
  `Spec A'` to the finite étale cover `Spec B → Spec A'_a`: a class of `Pic(T_B)` trivial at all
  generic points of `Spec B` is trivial at every field point (same proof: the base `Spec B_i` is a
  Dedekind scheme and the closed fibres of `T_{B_i}` are principal Cartier divisors pulled back from
  the base).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.Neron.Spec.R2.L6 (specMap_comp_symm epi_specMap_of_field ptsMap_injective galois_comp_eq
  exists_pts_of_galois_fixed)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(EXT-1)** `Pic⁰(T_ψ) → Pic⁰(T_{ψ'})` has trivial kernel for a field extension. -/
theorem pic0_baseChange_ker (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) {L L' : Type u} [Field L] [Field L']
    {ψ : Ab →+* L} {ψ' : Ab →+* L'} (ρ : L →+* L')
    (hρ : ρ.comp ψ = ψ') (hρe : EssFT ρ) {x : (baseFibre c π ψ).picardGroup}
    (hx : x ∈ picDegZero (baseFibreπ c π ψ))
    (h0 : pullbackPicardHom (baseFibreMap c π ρ hρ) x = 0) : x = 0 :=
  pic0_baseChange_ker_aux h c ρ hρ hρe hx h0

theorem picBC_injective (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) {L L' : Type u} [Field L] [Field L']
    {ψ : Ab →+* L} {ψ' : Ab →+* L'} (ρ : L →+* L')
    (hρ : ρ.comp ψ = ψ') (hρe : EssFT ρ) : Function.Injective (picBC h c ρ hρ) := by
  intro x x' hxx
  have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) hxx
  simp only [picBC_val] at h1
  have h2 : (Multiplicative.toAdd x).1 - (Multiplicative.toAdd x').1 = 0 :=
    pic0_baseChange_ker h c ρ hρ hρe (sub_mem (Multiplicative.toAdd x).2 (Multiplicative.toAdd x').2)
      (by rw [map_sub, h1, sub_self])
  exact Multiplicative.toAdd.injective (Subtype.ext (sub_eq_zero.1 h2))

/-- **(EXT-2)** Galois descent of degree-zero classes when the fibre is pointed. -/
theorem pic0_galois_descent (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) {L L'' : Type u} [Field L] [Field L''] [Algebra L L'']
    [FiniteDimensional L L''] [IsGalois L L''] (ψ : Ab →+* L)
    (hpt : ∃ σ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ, σ ≫ baseFibreπ c π ψ = 𝟙 _)
    (y : (baseFibre c π ((algebraMap L L'').comp ψ)).picardGroup)
    (hy : y ∈ picDegZero (baseFibreπ c π ((algebraMap L L'').comp ψ)))
    (hinv : ∀ σ : L'' ≃ₐ[L] L'',
      pullbackPicardHom (baseFibreMap c π (σ : L'' →+* L'') (galois_comp_eq ψ σ)) y = y) :
    ∃ x ∈ picDegZero (baseFibreπ c π ψ),
      pullbackPicardHom (baseFibreMap c π (algebraMap L L'') rfl) x = y :=
  pic0_galois_descent_aux h c ψ hpt y hy hinv

/-- **(EXT-3)** (L5 over the finite étale cover, with a section of `𝒥` over a localization `A''` of
`A'`.)  Let `s ∈ 𝒥(A'')` for `A'' = A'_{a''}` and `x ∈ Pic T`.  If the classifying map of the
Poincaré bundle sends the image of `s` at every generic field point `(γ : B → M, δ : A'' → M)` to
`x_M`, then the same holds at every field point.

Proof: `N = (id, s)^*PB ∈ Pic(T_{B_{a''}})` and `y = x|_{T_{B_{a''}}} ⊗ N^{-1}` is trivial on the
generic fibre of `Spec B_{a''} → Spec A'`; `B_{a''}` is étale over the Dedekind domain `A'`, so
(the argument of `pic_trivial_on_fibres`, L5, with base `Spec B_{a''}`: the closed fibres of
`T_{B_i} → Spec B_i` are principal Cartier divisors pulled back from the base) `y` is trivial on
every fibre. -/
theorem cls_eq_of_generic (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    (c' : Chart (j ≫ cb) Ab')
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) {A'' : Type u} [CommRing A''] [Algebra (Ab') A'']
    (a'' : Ab') (ha'' : a'' ≠ 0) [IsLocalization.Away a'' A'']
    (sg : PtsAt 𝒥 (algebraMap (Ab') A'')) (x : T.picardGroup)
    (hgen : ∀ {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : A'' →+* M)
      (hγ : γ.comp (algebraMap (Ab') P.cov.B) =
        δ.comp (algebraMap (Ab') A'')),
      Function.Injective δ → EssFT δ →
      clsFor c' π 𝒥 P.PB γ _ hγ (PtsAt.map 𝒥 δ rfl sg) =
        pullbackPicardHom (baseFibreι c' π (δ.comp (algebraMap (Ab') A''))) x)
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : A'' →+* M)
    (ψ1 : Ab' →+* M)
    (hψ1 : δ.comp (algebraMap (Ab') A'') = ψ1)
    (hγ : γ.comp (algebraMap (Ab') P.cov.B) = ψ1) (hδ : EssFT δ) :
    clsFor c' π 𝒥 P.PB γ ψ1 hγ (PtsAt.map 𝒥 δ hψ1 sg) =
        pullbackPicardHom (baseFibreι c' π ψ1) x :=
  cls_eq_of_generic_proof h c' P a'' ha'' sg x hgen γ δ ψ1 hψ1 hγ hδ

/-- **(EXT-4)** L5 over a regular base `S`, with the finite étale cover `B`: for `σ ∈ 𝒥(S)` and a
line bundle `x` on `T_S` (`ψS : A' → S` inverting the discriminant element `a` of the cover), if
`σ^*PB = x` holds at the generic points of `Spec(B ⊗ S)`, it holds at all field points of
`B ⊗ S`.

Proof: `B ⊗_{A'} S` is finite étale over the regular domain `S`, hence regular, a finite product
of regular domains each dominating `S`; on each, `N = (id,σ)^*PB ⊗ x^{-1}` is a line bundle on
`T_W` trivial on the generic fibre, hence trivial on all fibres by L5 over a regular integral
Noetherian base (`pic_trivial_on_fibres_of_baseChange`, S-R2a). -/
theorem cls_eq_of_generic_family (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    {c' : Chart (j ≫ cb) Ab'}
    {𝒥 : Over (Spec (CommRingCat.of (Ab')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) {S : Type u} [CommRing S] [IsDomain S] [IsRegularRing S]
    (ψS : Ab' →+* S) (hu : IsUnit (ψS P.cov.a))
    (x : (ringFibre c' π ψS).picardGroup) (σ : PtsAt 𝒥 ψS)
    (hgen : ∀ {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : S →+* M)
      (hγ : γ.comp (algebraMap (Ab') P.cov.B) = δ.comp ψS),
      Function.Injective δ → EssFT δ →
      clsFor c' π 𝒥 P.PB γ (δ.comp ψS) hγ (PtsAt.map 𝒥 δ rfl σ) =
        pullbackPicardHom (ringFibreMap c' π ψS δ) x)
    {M : Type u} [Field M] (γ : P.cov.B →+* M) (δ : S →+* M)
    (hγ : γ.comp (algebraMap (Ab') P.cov.B) = δ.comp ψS) (hδ : EssFT δ) :
    clsFor c' π 𝒥 P.PB γ (δ.comp ψS) hγ (PtsAt.map 𝒥 δ rfl σ) =
      pullbackPicardHom (ringFibreMap c' π ψS δ) x :=
  cls_eq_of_generic_family_proof h P ψS hu x σ hgen γ δ hγ hδ

end KLOS.Neron.Spec.G.R2.L6

end
