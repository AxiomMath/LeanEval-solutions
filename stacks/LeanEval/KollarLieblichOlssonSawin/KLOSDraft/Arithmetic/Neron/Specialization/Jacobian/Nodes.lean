module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Chart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pieces
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Constancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Nodes

set_option maxSynthPendingDepth 3

/-!
# Node JD, refined: the relative Jacobian of `T → U` (see `blueprint/B-neronSpec.md`, JD1–JD6)

`exists_jacobianDatum` (in `Geometry.lean`) is assembled from:

* `exists_chart` (JD1): a basic open `D(f)` of the affine line inside `U` (proved in `Chart.lean`).
* `mem_degZero_of_trivial` (JD6): a class trivial on one rational fibre has degree `0` on all
  rational fibres (constancy of the fibre degree in the connected family; M).
* `exists_relJacobian` (JD2–JD5, **R**): after shrinking, an abelian scheme `J` over `Spec k[X]_f`
  (the relative `Pic⁰_{T/W}`) and `Φ : P0 → J(A)` with
  - `vanishes` (JD4): `x|T_a = 0 ⇒ Φ(x)(a) = 1` (compatibility of `Pic(T_W) → Pic_{T/W}(W)` with the
    base change `a : Spec k → W`);
  - `ker_generic` (JD5): `Φ x = 1 ⇒ x|T_η = 0` (`Pic(T_K) → Pic_{T_K/K}(K) = J(K)` is injective).
  Then `ker_torsion` follows from N1 `ker_genericFibre`.

The notion of degree used is `Stacks.Picard.ofSchemeDegree` on the fibre (see `Jacobian/Defs.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial
  Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- (JD1) A chart of `U`: a basic open `Spec k[X]_f` of the affine line inside `U`. -/
theorem exists_chart (h : Setting k U T j π) :
    ∃ f : k[X], f ≠ 0 ∧ Nonempty (Chart (j ≫ P1.toSpec k) f) :=
  exists_chart_of_setting h

/-- (JD6) A class that is trivial on one rational fibre `T_a` of the chart has degree `0` on every
rational fibre `T_{a'}` of the chart (the fibre degree is locally constant in the proper flat family
over the connected base `Spec k[X]_f`). -/
theorem mem_degZero_of_trivial (h : Setting k U T j π) {f : k[X]}
    (c : Chart (j ≫ P1.toSpec k) f) (a : k) (ha : f.eval a ≠ 0) (x : T.picardGroup)
    (hx : pullbackPicardHom (fibreι π (c.pt a ha).1) x = 0) : x ∈ degZero c π :=
  mem_degZero_of_trivial_aux h c a ha x hx

/-- The data produced by the relative Jacobian over a chart (nodes JD2–JD5). -/
structure RelJacobian (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) where
  J : Over (Spec (CommRingCat.of (Localization.Away f)))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianScheme J]
  Φ : Multiplicative (degZero c π) →* Sections J
  vanishes : ∀ (a : k) (ha : f.eval a ≠ 0) (x : degZero c π),
    pullbackPicardHom (fibreι π (c.pt a ha).1) x = 0 →
      VanishesAt J (evalAway f a ha).toRingHom (Φ (Multiplicative.ofAdd x))
  ker_generic : ∀ x : degZero c π, Φ (Multiplicative.ofAdd x) = 1 →
    pullbackPicardHom (genericFibreι h) (x : T.picardGroup) = 0
  picEmbedding : HasPicEmbedding c π J (degZero c π) Φ

attribute [instance] RelJacobian.grp RelJacobian.comm RelJacobian.abelian

/-- (JD2–JD5) **The relative Jacobian** (`k` infinite, so that the chart has a rational point; research level: representability of `Pic⁰_{T/W}` as an abelian
scheme over a dense open `W` of a Dedekind base, Abel–Jacobi/`Pic(T_W) → Pic_{T/W}(W)`, base change to
rational fibres, and `Pic(T_K) ↪ Pic_{T_K/K}(K)`).

Assembled from the pieces of `Pieces.lean`: JD-b (`exists_fieldAJ`) and JD-c (`exists_relAJ`)
give `J` and `Φ` with the Abel–Jacobi maps `aj ψ`; JD-d (`degZero_pullback_mem`) makes `Φ_spec`
applicable to `x ∈ P0`; (V) is `Φ_spec` at the rational point `ψ = ev_a`, (K) is `Φ_spec` at the
generic point plus injectivity of `aj` plus JD-e; `picEmbedding` is JD-a plus bijectivity of `aj`
at the splitting field. -/
theorem exists_relJacobian_std [CharZero k] [Infinite k] (h : Setting k U T j π) :
    ∃ (f : k[X]) (hf : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c),
      c.ι ≫ j = Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away f))) ≫
        Stacks.Curves.InseparableGenus.lineChart k ∧
      haveI := isDomain_away hf
      Nonempty (ModelAJ c π R.J) := by
  obtain ⟨f0, hf0, c0, hc0⟩ := exists_chart_of_setting_std h
  obtain ⟨f, hf, c, hstd, D, ⟨M⟩⟩ := exists_relAJ_of_model' h
    (fun {f'} c' => c0.IsRestr c')
    (by
      obtain ⟨f', hf', c', hr, J, g, cm, ab, hM⟩ := exists_modelAJ_restr h hf0 c0
      exact ⟨f', hf', c', hr, J, g, cm, ab, hM⟩)
  have ha : ∃ a : k, f.eval a ≠ 0 := by
    by_contra hcon
    have hcon : ∀ a : k, f.eval a = 0 := by simpa using hcon
    exact hf (Polynomial.eq_zero_of_infinite_isRoot f (Set.infinite_of_injective_forall_mem
      Function.injective_id hcon))
  haveI := isDomain_away hf
  refine ⟨f, hf, c, RelJacobian.mk (J := D.J) D.rel.Φ ?_ ?_ ?_, hstd.std hc0, ⟨M⟩⟩
  · intro a ha' x hx
    have hmem : pullbackPicardHom (baseFibreι c π (evalAway f a ha').toRingHom)
        (x : T.picardGroup) ∈ picDegZero (baseFibreπ c π (evalAway f a ha').toRingHom) := by
      have : pullbackPicardHom (baseFibreι c π (evalAway f a ha').toRingHom)
          (x : T.picardGroup) = 0 := hx
      rw [this]
      exact zero_mem _
    unfold VanishesAt
    rw [D.rel.Φ_spec _ (essFT_of_surjective _ (fun c => ⟨algebraMap k _ c, (evalAway f a ha').commutes c⟩)) x hmem]
    have : (Multiplicative.ofAdd ⟨_, hmem⟩ : Multiplicative (picDegZero
        (baseFibreπ c π (evalAway f a ha').toRingHom))) = 1 := Subtype.ext (by
      show pullbackPicardHom (baseFibreι c π (evalAway f a ha').toRingHom)
        (x : T.picardGroup) = 0
      exact hx)
    rw [this, map_one]
  · intro x hx
    set ψK := algebraMap (Localization.Away f) (FractionRing (Localization.Away f)) with hψK
    have hmem := degZero_pullback_mem h hf c ha x ψK
    have hψKe : EssFT ψK := essFT_algebraMap_fractionRing _
    have h1 := D.rel.Φ_spec ψK hψKe x hmem
    have h1' : D.rel.aj ψK hψKe (Multiplicative.ofAdd ⟨_, hmem⟩) = 1 := by
      rw [← h1, hx]
      exact map_one _
    have h2 : (Multiplicative.ofAdd ⟨_, hmem⟩ : Multiplicative (picDegZero
        (baseFibreπ c π ψK))) = 1 :=
      D.rel.aj_injective ψK hψKe (h1'.trans (map_one _).symm)
    have h3 : pullbackPicardHom (baseFibreι c π ψK) (x : T.picardGroup) = 0 :=
      congrArg Subtype.val h2
    exact (pullback_generic_eq_zero_iff h hf c _).1 h3
  · obtain ⟨L, hL, φ, hfin, σ, hσ⟩ := exists_splitting_field h hf c
    refine ⟨L, hL, φ, hfin, ⟨σ, hσ⟩, ?_⟩
    set ψ := φ.comp (algebraMap (Localization.Away f) (FractionRing (Localization.Away f)))
      with hψ
    have hpt : ∃ τ : Spec (CommRingCat.of L) ⟶ baseFibre c π ψ,
        τ ≫ baseFibreπ c π ψ = 𝟙 _ :=
      ⟨pullback.lift σ (𝟙 _) (by rw [hσ]; simp), pullback.lift_snd _ _ _⟩
    have hψe : EssFT ψ := essFT_comp _ _ (essFT_algebraMap_fractionRing _)
      (essFT_of_finite φ hfin)
    have hbij : Function.Bijective (D.rel.aj ψ hψe) :=
      ⟨D.rel.aj_injective ψ hψe, D.rel.aj_surjective ψ hψe hpt⟩
    let e := MulEquiv.ofBijective (D.rel.aj ψ hψe) hbij
    refine ⟨(AddMonoidHom.toMultiplicative (picDegZero (baseFibreπ c π ψ)).subtype).comp
      e.symm.toMonoidHom, ?_, ?_⟩
    · exact Subtype.val_injective.comp e.symm.injective
    · intro x
      have hmem := degZero_pullback_mem h hf c ha x ψ
      rw [D.rel.Φ_spec ψ hψe x hmem]
      exact congrArg (fun y : Multiplicative (picDegZero (baseFibreπ c π ψ)) =>
        Multiplicative.ofAdd (Multiplicative.toAdd y).val)
        (e.symm_apply_apply (Multiplicative.ofAdd ⟨_, hmem⟩))



theorem exists_relJacobian' [CharZero k] [Infinite k] (h : Setting k U T j π) :
    ∃ (f : k[X]) (hf : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c),
      haveI := isDomain_away hf
      Nonempty (ModelAJ c π R.J) := by
  obtain ⟨f, hf, c, R, _, hM⟩ := exists_relJacobian_std h
  exact ⟨f, hf, c, R, hM⟩

theorem exists_relJacobian [CharZero k] [Infinite k] (h : Setting k U T j π) :
    ∃ (f : k[X]) (_ : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f), Nonempty (RelJacobian h c) := by
  obtain ⟨f, hf, c, R, _⟩ := exists_relJacobian' h
  exact ⟨f, hf, c, ⟨R⟩⟩

end KLOS.Neron.Spec

end
