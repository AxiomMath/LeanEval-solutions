module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.SplittingField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GFieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GChart

set_option maxSynthPendingDepth 3

/-!
# `exists_relJacobian`: the pieces (nodes JD-a … JD-e of `blueprint/B-picard-cluster.md`)

`exists_relJacobian` (`Jacobian/Nodes.lean`) is assembled from the following precisely stated
pieces (each a self-contained statement, now proved; sizes are the original line estimates).
Throughout `h : GSetting k Cb U T cb j π`, `c : Chart (j ≫ cb) Ab`, `A = k[X]_f`,
`K = Frac A`, and `T_ψ = baseFibre c π ψ` is the base change of `T` along `Spec L → Spec A → U`.

| piece | statement | size |
|-------|-----------|------|
| JD-a  | `exists_splitting_field`: finite `L/K` with an `L`-point of `T` over `Spec L → U` | 0.4–0.8k |
| JD-b  | `exists_fieldAJ`: the Jacobian `J_K = Pic⁰_{T_K/K}` as an abelian variety, with `Pic⁰(T_L) ↪ J_K(L)` (bijective if `T_L` has a point) | 2–3k |
| JD-c  | `exists_relAJ`: spread out `J_K` to an abelian scheme `J/Spec A_{fg}`, extend `aj` to *all* `ψ : A_{fg} → L` (closed points included, good reduction), and construct `Φ : P0 → J(A)` | 3–6k |
| JD-d  | `degZero_pullback_mem`: constancy of the fibre degree: `P0` has degree `0` on every `T_ψ` | 0.5–1k |
| JD-e  | `pullback_generic_eq_zero_iff`: `T_{Frac A}` vs the generic fibre `genericFibre h` | 0.2k |
| JD-f  | `exists_relJacobian_of_finite`: the degenerate case of a finite field `k` | see docstring |

**Remark on Weil restriction (blueprint JD-d).** The blueprint planned `J := Res_{W'/W} J'` for a
pointed Jacobian `J'` over a finite étale cover `W'`.  This does *not* give the required injective
`J(L) → Pic(T_L)`: the natural map `Res J' → Pic⁰_{T/W}` is the norm, which has kernel in general.
The correct object is the *descended* Jacobian `Pic⁰_{T_K/K}` (Galois descent of
`J'_{L₀}`, JD-b), so no Weil restriction is needed; the finite étale cover only enters through
JD-a and the construction of JD-b.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(JD-a) A point after a finite extension of the function field.**  For any chart `c`, the
generic fibre `T_K` is a smooth curve over `K = Frac k[X]_f`, so it has a point over a finite
separable (Galois) extension `L/K` (`MordellWeil.exists_finite_galois_point`; a closed point of a
smooth curve has separable residue field).  Stated as a section of `T → U` over `Spec L`.

Proof: identify `baseFibre c π (algebraMap A K)` with a smooth projective geometrically connected
curve over `K` (`Setting` is stable under the base change `Spec K → U`, cf. `genericFibre_setting`)
and apply `exists_finite_galois_point` (whose `CharZero` hypothesis is unnecessary: smooth ⇒
separable residue fields); then `pullback.lift`. Size 0.4–0.8k. -/
theorem exists_splitting_field (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) :
    ∃ (L : Type u) (_ : Field L) (φ : FractionRing (Ab) →+* L),
      letI : Algebra (FractionRing (Ab)) L := φ.toAlgebra
      Module.Finite (FractionRing (Ab)) L ∧
      ∃ σ : Spec (CommRingCat.of L) ⟶ T, σ ≫ π =
        Spec.map (CommRingCat.ofHom (φ.comp (algebraMap (Ab)
          (FractionRing (Ab))))) ≫ c.ι := by
  let g : Spec (CommRingCat.of (FractionRing (Ab))) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (Ab)
      (FractionRing (Ab)))) ≫ c.ι
  haveI : Nonempty (pullback π g : Scheme.{u}) :=
    (h.connected (FractionRing (Ab)) g).toNonempty
  haveI : LocallyOfFiniteType (pullback.snd π g) := by
    haveI := h.smooth
    haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
    haveI : LocallyOfFiniteType π := inferInstance
    infer_instance
  obtain ⟨x, φ, hφ, hx⟩ := SplittingField.exists_finite_point (pullback.snd π g)
  refine ⟨(pullback π g).residueField x, inferInstance, φ, hφ, ?_⟩
  refine ⟨(pullback π g).fromSpecResidueField x ≫ pullback.fst π g, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
  show _ ≫ (Spec.map _ ≫ c.ι) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- **(JD-b) The Jacobian of the generic fibre as an abelian variety, with Abel–Jacobi maps.**
`J_K = Pic⁰_{T_K/K}` (exists although `T_K` need not have a `K`-point) is an abelian variety over
`K` such that, for every field extension `φ : K → L`, `Pic⁰(T_L) → J_K(L)` is an injective
homomorphism, bijective if `T_L` has an `L`-point.

Proof: take `L₀/K` finite Galois with `T_{L₀}(L₀) ≠ ∅` (JD-a); `J₀ := Jac(T_{L₀})` via
`MordellWeil.Jacobian.exists_abelianVariety_homPoints` (PIC-1/PIC-2); `Gal(L₀/K)` acts on `J₀`
(transport of structure on `Pic⁰`, rigidification at the point changed by translation), the descent
datum is effective because `J₀` is projective, giving `J_K` with `J_K ⊗ L₀ ≅ J₀`; for general `L`
compare `Pic⁰(T_L) → Pic⁰(T_{L L₀})^{Gal} = J₀(L L₀)^{Gal} = J_K(L)` (Hilbert 90 /
`exists_picard_pullback_injective` for injectivity; surjectivity when `T_L` has a point by the
Hochschild–Serre exact sequence with `Br`). Size 2–3k.

**Status.** Proved from `Pless.exists_curveAJ` (`Jacobian/Pless/Main.lean`): the Jacobian of a
smooth projective geometrically connected curve over any field, built from the point-free
`Pic⁰_{C/K}` by finite separable descent; remaining sorries are the `Pless` sub-lemmas L1, L2, L4
(`Pless/Statements.lean`, `Pless/Rep.lean`).  The bridge to the fibres `T_ψ` is `FieldAJBridge.lean`. -/
theorem exists_fieldAJ (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) :
    Nonempty (FieldAJ c π (FractionRing (Ab))
      (algebraMap (Ab) (FractionRing (Ab)))) :=
  exists_fieldAJ_of_curveAJ h c

/-- **(JD-c) Spreading out: the relative Jacobian and `Φ`.**  After shrinking `D(f)` to `D(f')`
the generic Jacobian `J_K` (JD-b, taken as a hypothesis) is the generic fibre of an abelian scheme
`J` over `Spec k[X]_{f'}`, and the Abel–Jacobi maps extend to *every* point
`ψ : k[X]_{f'} → L` (closed points included), together with a homomorphism `Φ : P0 → J(A)`
inducing them.

Reuse: the first step (spreading an abelian variety `J_K/K` to an abelian scheme with natural
generic-fibre isomorphism) is `KLOS.MordellWeil.Weak.exists_abelianScheme_spread` (`S1`, W-wk
branch `Weak/Spread.lean`), which is stated over `ℤ`-models; here the base is the Dedekind
`k[X]_f`, so that statement should be generalised to an arbitrary f.g. normal domain base
(the proof, EGA IV₃ §8, is identical) and then reused.

Proof (EGA IV §8–§12, EGA IV 9.7.7/12.2.4): `J_K` is of finite presentation, so has a smooth proper
model with geometrically connected fibres over a dense open; the universal rigidified line bundle
extends to `T ×_A J` (finite presentation of `Pic`), and the induced `J_a → Pic⁰(T_a)` is a
monomorphism over an open (constructibility of the kernel); `J(A) = J(K)` by the valuative
criterion (`J` proper over the Dedekind scheme `A`; injectivity is already
`AbelianSchemeTorsorSectionsGenericPoint`), so `Φ(x) := aj_K(x|_{T_K})` extended to `A`; the
characterization on `P0` of non-zero generic degree (not constrained by `Φ_spec`) is arranged by
choosing a splitting of `P0 → ℤ` (the generic degree). Size 3–6k.

**Status.** Fully proved (no `sorry` in this file); it uses two lemmas, now proved in their own files: (i) `exists_spread_away`'s input
`Weak.Spreading.exists_abelianScheme_spread_general` (W-wk, `Weak/Spreading/External.lean`) and
(ii\*) `exists_basePts` (`RelAJSpread.lean`): the generic and closed fibres of the spread Jacobian `𝒥` are the
Jacobians of the generic and closed fibres of `T` (`CurveAJ`), compatibly with global sections (the relative
`Pic⁰_{T/A}`, 1.5–2.5k).  Everything else is proved: `exists_modelAJ` (spreading + `ajFam` built from the
`CurveAJ`s of the generic and closed fibres, `RelAJBase.lean`/`RelAJFamily.lean`), the section map `Ξ`
(`exists_Xi`, `exists_section_of_generic` — a globalized valuative criterion, `RelAJExtend.lean`), the retraction
onto generic degree `0` and the constancy of the degree.  `F` is not used. -/
theorem exists_relAJ [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab)
    (F : FieldAJ c π (FractionRing (Ab))
        (algebraMap (Ab) (FractionRing (Ab)))) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab'), Nonempty (RelAJData c' π) :=
  exists_relAJ_of_model h (exists_modelAJ h c)

/-- **(JD-d) Constancy of the fibre degree.**  If some rational point `a` of the chart has
`f(a) ≠ 0` then a class `x ∈ P0 = degZero c π` (degree `0` on every rational fibre) has degree `0`
on every base change `T_ψ`, `ψ : k[X]_f → L` into a field: the degree of a line bundle on the fibres
of a proper flat family with geometrically connected fibres over the connected `Spec k[X]_f` is
locally constant (`χ(L^n)` is a polynomial in `n` with locally constant coefficients).
Size 0.5–1k.  (The hypothesis `∃ a` holds automatically for infinite `k`.) -/
theorem degZero_pullback_mem (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) (ha : Nonempty (Ab →ₐ[k] k)) (x : degZero c π)
    {L : Type u} [Field L] (ψ : Ab →+* L) :
    pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈ picDegZero (baseFibreπ c π ψ) := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  exact DegConst.degZero_pullback_mem_aux c π ⟨inferInstance, inferInstance, inferInstance⟩ ha x ψ

/-- **(JD-e) Triviality on `T_{Frac A}` is triviality on the generic fibre.**  `Spec K → U` and
`U.fromSpecStalk (genericPoint U) : Spec 𝒪_{U,η} → U` differ by the isomorphism
`K = Frac k[X]_f ≅ 𝒪_{U,η}`, so the two base changes of `T` are isomorphic over `T`; hence a class of
`Pic T` has trivial pullback to one iff it does to the other. Size 0.2k. -/
theorem pullback_generic_eq_zero_iff (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) (x : T.picardGroup) :
    pullbackPicardHom (baseFibreι c π (algebraMap (Ab)
      (FractionRing (Ab)))) x = 0 ↔
      pullbackPicardHom (genericFibreι h) x = 0 := by
  haveI := h.isIntegral_U
  haveI := c.isOpenImmersion
  obtain ⟨e, he, hfac⟩ := GenericFibre.exists_iso_spec_stalk (U := U) (CommRingCat.of (Ab))
    c.ι
  exact GenericFibre.pullback_eq_zero_iff_of_iso π _ _ e hfac x

end KLOS.Neron.Spec.G

end
