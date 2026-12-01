module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GFieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L1

set_option maxSynthPendingDepth 3

/-!
# Route R2 to the relative Picard scheme: decomposition into leaves

**Why not `exists_relPicard_modelAJ` (a1) literally.**  (a1) asks for an abelian scheme `P` over the
*given* `A' = k[X]_{f'}` with `P(L) = Pic⁰_{T/A'}(L)` at *every* field point.  Spreading out the
generic Jacobian (EGA IV 8) only produces such a `P` over a dense open `D(g) ⊂ Spec A'`; extending over
the finitely many remaining closed points is "good reduction everywhere", which needs the relative
Picard scheme itself (Raynaud/Kleiman) or Néron–Ogg–Shafarevich.  The consumer, `exists_modelAJ`
(E1, `RelAJSpread.lean`), however *allows shrinking* (its conclusion is `∃ f' …`).  So route R2 proves
E1 **directly** (`exists_modelAJ_R2`), bypassing (a1), (a2), (b), (c).

**The route.**  Let `(c', 𝒥, E)` be the spread of the generic Jacobian (`exists_spread_away`, proved).

1. `exists_coverData` (JD-a): after shrinking, a finite étale faithfully flat `A'_a`-algebra `B`
   and a section `σ : Spec B → T` (spread of a point of `T_K` over a finite separable extension).
2. `exists_poincareData`: a line bundle `PB` on `T_B ×_B 𝒥_B` whose classifying maps
   `cls_β : 𝒥(β) → Pic(T_β)` (`b ↦ b^*PB`) are, at the generic points `β`, group isomorphisms onto
   `Pic⁰(T_β)` (spread of the generic Poincaré bundle, EGA IV 8.5 + 8.8).
3. `poincare_dense_open_iso` (**dense-open iso**): `cls_β` is a group isomorphism onto `Pic⁰(T_β)` for
   all field points `β` outside `V(s)`.
4. `poincare_galois_invariance`: for `β, β' : B → L` over the same `A'`-point `cls_β = cls_β'`
   outside `V(s')` (spreading of an equality; `Y = Spec B ×_{A'} Spec B = Δ ⊔ Y'`).
5. `pic_trivial_on_fibres` (vertical compatibility, standalone): `x ∈ Pic T` trivial on the generic
   fibre of `T_{A'}` is trivial on every fibre.
6. `modelAJ_of_poincare`: from `P`, `s`, `s'`: Galois descent of `cls_β^{-1}` to `A'`-points
   (`𝒥(L) = 𝒥(L')^{Gal}`, `Pic(T_L) = Pic(T_{L'})^{Gal}` if `T_L` is pointed), `ModelAJ.aj_spec` from 5,
   and restriction to `D(s s')` (`restrictGrpObj`), giving the conclusion of E1.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)



section Leaves

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(L1, JD-a) A finite étale cover with a section.**  After inverting some `a ≠ 0` there is a finite
étale faithfully flat `A'_a`-algebra `B` and a section `σ : Spec B → T` of `π` over `Spec B → U`.

Proof: `K = Frac A'`; the generic fibre `T_K` is a smooth curve over a char-`0` field, hence has a
point over a finite Galois `L/K` (`KLOS.Neron.Spec.exists_finite_separable_point` /
`MordellWeil.exists_finite_galois_point`, proved).  By the primitive element theorem
`L = K[t]/(m)` with `m ∈ A'[t]` monic and (after inverting the discriminant) separable;
`B := A'_a[t]/(m)` is finite étale, free of positive rank, hence faithfully flat.  The point
`Spec L → T_K ⊂ T` has coordinates in `L`; clearing denominators (`T → U` locally of finite
presentation, EGA IV 8.8.2 for `Hom`) it spreads to `Spec B_{a'} → T` after inverting a further
`a'` (replace `a`).  Size 0.6k lines. -/
theorem exists_coverData [CharZero k] (h : GSetting k Cb U T cb j π) {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab']
    (c' : Chart (j ≫ cb) Ab') : Nonempty (CoverData c' π) := by
  obtain ⟨a, ha, B, _, _, _, _, hdom, hfin, het, hff, σ, hσ⟩ := KLOS.Neron.Spec.G.R2L1.exists_cover_raw h c'
  exact ⟨⟨a, ha, B, hfin, het, hff, σ, hσ⟩⟩

/-- **(L2) The spread Poincaré bundle.**  Let `(c', 𝒥, E)` be the spread of the generic Jacobian
(`exists_spread_away`).  Then, after shrinking, there is a cover with section `B` (L1) and a line
bundle `PB` on `T_B ×_B 𝒥_B` which is a Poincaré bundle (`GoodAt`) at all generic field points.

Proof: (i) `L = Frac B` is a finite extension of `K` with `T_L` pointed (by `σ`), and
`𝒥_L ≅ (Gg.J)_L` is the Jacobian of `T_L` (`E`, `CurveAJ`); by the representability of
`Pic_{T_L/L}` (`Pless.Main`, PIC-1) and `σ`, the rigidified universal bundle is a line bundle
`PB_L` on `T_L ×_L 𝒥_L`, and `b ↦ b^*PB_L` is `aj^{-1} ∘ E` on `L'`-points, hence a group isomorphism
onto `Pic⁰(T_{L'})` for all `L' ⊇ L`.  (ii) `X_B = T_B ×_B 𝒥_B` is of finite presentation over `B`
(`B`, `𝒥` f.p.), `X_L = lim X_{B[1/s]}`, and `Pic` commutes with such limits (EGA IV 8.5.2(i)/8.5.5
for line bundles, using `Weak.Spreading` as for `exists_abelianScheme_spread_general`): `PB_L`
extends to `PB` on `X_{B[1/s]}`, and the generic-point conditions (equalities of classes) persist
because they are conditions at the generic points only.  Replace `(a,B,σ)` by `B[1/s]`
(`s` can be taken in `A'`, using the norm).  Size 1–2k lines. -/
theorem exists_poincareData [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) [IsDomain (Ab)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))))
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
    (g : Ab →+* Ab') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) : Nonempty (PoincareData c' π 𝒥) :=
  L2.exists_poincareData_of_cover h c G c' g hg hc 𝒥 E
    (exists_coverData h c').some

/-- `exists_poincareData` together with the AJ-compatibility `aj_G ∘ cls_β = E` of the bundle
(`L2.Gen.AJCompat`). -/
theorem exists_poincareData_compat [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) [IsDomain (Ab)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))))
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
    (g : Ab →+* Ab') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) :
    ∃ P : PoincareData c' π 𝒥, L2.Gen.AJCompat c c' π g hc G 𝒥 E P.PB :=
  L2.exists_poincareData_of_cover_compat h c G c' g hg hc 𝒥 E
    (exists_coverData h c').some

end Leaves

end KLOS.Neron.Spec.G.R2

end
