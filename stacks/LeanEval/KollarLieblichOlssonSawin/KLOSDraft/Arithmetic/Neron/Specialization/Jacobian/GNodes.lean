module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GChart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GPieces
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.GNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicAssembly

set_option maxSynthPendingDepth 3

/-!
# Node JD, refined: the relative Jacobian of `T → U` over a generalised base
(port of `Jacobian/Nodes.lean`)

`exists_relJacobian_g`: for `GSetting k Cb U T cb j π` with `k` of characteristic `0` and the
`k`-rational points of `U` dense (`RatPtDense`), there is a chart `Spec Ab ↪ U` over a regular
f.t. `k`-domain `Ab`, an abelian scheme `J/Spec Ab` and `Φ : P0 → J(Ab)` with the properties of
`RelJacobian` (the vanishing property at every rational point of the chart, the generic
injectivity and the comparison with Picard groups).

(The density hypothesis replaces `k` infinite of the original, where `Ab = k[X]_f` and a nonzero `f`
has a non-root; the base of the chart is shrunk by the spreading-out step, so the existence of a
`k`-point of the shrunk chart is exactly density of `U(k)`.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The data produced by the relative Jacobian over a chart (nodes JD2–JD5). -/
structure RelJacobian (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab]
    [IsGBase k Ab] (c : Chart (j ≫ cb) Ab) where
  J : Over (Spec (CommRingCat.of Ab))
  [grp : GrpObj J]
  [comm : IsCommMonObj J]
  [abelian : IsAbelianScheme J]
  Φ : Multiplicative (degZero c π) →* Sections J
  vanishes : ∀ (φ : Ab →ₐ[k] k) (x : degZero c π),
    pullbackPicardHom (fibreι π (c.pt φ).1) x = 0 →
      VanishesAt J φ.toRingHom (Φ (Multiplicative.ofAdd x))
  ker_generic : ∀ x : degZero c π, Φ (Multiplicative.ofAdd x) = 1 →
    pullbackPicardHom (genericFibreι h) (x : T.picardGroup) = 0
  picEmbedding : HasPicEmbedding c π J (degZero c π) Φ

attribute [instance] RelJacobian.grp RelJacobian.comm RelJacobian.abelian

/-- (JD2–JD5) **The relative Jacobian**, together with the model of Abel–Jacobi maps. -/
theorem exists_relJacobian_g_model [CharZero k] (h : GSetting k Cb U T cb j π)
    (hd : RatPtDense (j ≫ cb)) :
    ∃ (Ab : Type u) (_ : CommRing Ab) (_ : Algebra k Ab) (_ : IsGBase k Ab)
      (c : Chart (j ≫ cb) Ab) (R : RelJacobian h c) (M : ModelAJ c π R.J),
      ∀ (x : degZero c π) {L : Type u} [Field L] (ψ : Ab →+* L) (hψ : EssFT ψ)
        (hx : pullbackPicardHom (baseFibreι c π ψ) (x : T.picardGroup) ∈
          picDegZero (baseFibreπ c π ψ)),
        PtsAt.ofSection R.J ψ (R.Φ (Multiplicative.ofAdd x)) =
          M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hx⟩) := by
  obtain ⟨Ab0, _, _, _, ⟨c0⟩⟩ := exists_chart h
  obtain ⟨Ab, _, _, _, c, D, M, hM⟩ := exists_relAJ_of_model' h (exists_modelAJ h c0)
  have ha : Nonempty (Ab →ₐ[k] k) := nonempty_alghom_of_ratPtDense hd c
  refine ⟨Ab, _, _, _, c, RelJacobian.mk (J := D.J) D.rel.Φ ?_ ?_ ?_, M, ?_⟩
  · intro φ x hx
    have hmem : pullbackPicardHom (baseFibreι c π φ.toRingHom)
        (x : T.picardGroup) ∈ picDegZero (baseFibreπ c π φ.toRingHom) := by
      have : pullbackPicardHom (baseFibreι c π φ.toRingHom)
          (x : T.picardGroup) = 0 := hx
      rw [this]
      exact zero_mem _
    unfold VanishesAt
    rw [D.rel.Φ_spec _ (essFT_of_surjective _ (fun r => ⟨algebraMap k _ r, φ.commutes r⟩)) x hmem]
    have : (Multiplicative.ofAdd ⟨_, hmem⟩ : Multiplicative (picDegZero
        (baseFibreπ c π φ.toRingHom))) = 1 := Subtype.ext (by
      show pullbackPicardHom (baseFibreι c π φ.toRingHom)
        (x : T.picardGroup) = 0
      exact hx)
    rw [this, map_one]
  · intro x hx
    set ψK := algebraMap Ab (FractionRing Ab) with hψK
    have hmem := degZero_pullback_mem h c ha x ψK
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
    exact (pullback_generic_eq_zero_iff h c _).1 h3
  · obtain ⟨L, hL, φ, hfin, σ, hσ⟩ := exists_splitting_field h c
    refine ⟨L, hL, φ, hfin, ⟨σ, hσ⟩, ?_⟩
    set ψ := φ.comp (algebraMap Ab (FractionRing Ab)) with hψ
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
      have hmem := degZero_pullback_mem h c ha x ψ
      rw [D.rel.Φ_spec ψ hψe x hmem]
      exact congrArg (fun y : Multiplicative (picDegZero (baseFibreπ c π ψ)) =>
        Multiplicative.ofAdd (Multiplicative.toAdd y).val)
        (e.symm_apply_apply (Multiplicative.ofAdd ⟨_, hmem⟩))
  · intro x L _ ψ hψ hx
    have h1 := D.rel.Φ_spec ψ hψ x hx
    have h2 := congrArg (fun f => f (Multiplicative.ofAdd ⟨_, hx⟩)) (hM ψ hψ)
    exact h1.trans h2

/-- (JD2–JD5) **The relative Jacobian with model, for a given generic Abel–Jacobi datum `G`**
of the chart `c`: the Jacobian lives over a localization `g : Ab → Ab'` of `Ab`, is identified with
`G.J` generically (`GenericIso`) and `Φ` is compatible with the model's `aj`. -/
theorem exists_relJacobian_g_model_of_curveAJ [CharZero k] (h : GSetting k Cb U T cb j π)
    (hd : RatPtDense (j ≫ cb)) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) (G : CurveAJ (baseFibreπ c π (algebraMap Ab (FractionRing Ab)))) :
    ∃ (Ab' : Type u) (_ : CommRing Ab') (_ : Algebra k Ab') (_ : IsGBase k Ab')
      (c' : Chart (j ≫ cb) Ab') (g : Ab →+* Ab') (_ : Function.Injective g)
      (_ : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
      (R : RelJacobian h c') (M : ModelAJ c' π R.J) (_ : GenericIso c π G g R.J),
      ∀ (x : degZero c' π) {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ)
        (hx : pullbackPicardHom (baseFibreι c' π ψ) (x : T.picardGroup) ∈
          picDegZero (baseFibreπ c' π ψ)),
        PtsAt.ofSection R.J ψ (R.Φ (Multiplicative.ofAdd x)) =
          M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hx⟩) := by
  obtain ⟨Ab, _, _, _, c1, g, hg, hc, J, i1, i2, i3, ⟨M⟩, ⟨E⟩⟩ :=
    R2.exists_modelAJ_R2_of_curveAJ h c G
  obtain ⟨Φ, hΦ⟩ := exists_relAJ_Phi h c1 J M
  have ha : Nonempty (Ab →ₐ[k] k) := nonempty_alghom_of_ratPtDense hd c1
  refine ⟨Ab, _, _, _, c1, g, hg, hc, RelJacobian.mk (J := J) Φ ?_ ?_ ?_, M, E, fun x _ _ ψ hψ hx => hΦ ψ hψ x hx⟩
  · intro φ x hx
    have hmem : pullbackPicardHom (baseFibreι c1 π φ.toRingHom)
        (x : T.picardGroup) ∈ picDegZero (baseFibreπ c1 π φ.toRingHom) := by
      have : pullbackPicardHom (baseFibreι c1 π φ.toRingHom)
          (x : T.picardGroup) = 0 := hx
      rw [this]
      exact zero_mem _
    unfold VanishesAt
    rw [hΦ _ (essFT_of_surjective _ (fun r => ⟨algebraMap k _ r, φ.commutes r⟩)) x hmem]
    have : (Multiplicative.ofAdd ⟨_, hmem⟩ : Multiplicative (picDegZero
        (baseFibreπ c1 π φ.toRingHom))) = 1 := Subtype.ext (by
      show pullbackPicardHom (baseFibreι c1 π φ.toRingHom)
        (x : T.picardGroup) = 0
      exact hx)
    rw [this, map_one]
  · intro x hx
    set ψK := algebraMap Ab (FractionRing Ab) with hψK
    have hmem := degZero_pullback_mem h c1 ha x ψK
    have hψKe : EssFT ψK := essFT_algebraMap_fractionRing _
    have h1 := hΦ ψK hψKe x hmem
    have h1' : M.aj ψK hψKe (Multiplicative.ofAdd ⟨_, hmem⟩) = 1 := by
      rw [← h1, hx]
      exact map_one _
    have h2 : (Multiplicative.ofAdd ⟨_, hmem⟩ : Multiplicative (picDegZero
        (baseFibreπ c1 π ψK))) = 1 :=
      M.aj_injective ψK hψKe (h1'.trans (map_one _).symm)
    have h3 : pullbackPicardHom (baseFibreι c1 π ψK) (x : T.picardGroup) = 0 :=
      congrArg Subtype.val h2
    exact (pullback_generic_eq_zero_iff h c1 _).1 h3
  · obtain ⟨L, hL, φ, hfin, σ, hσ⟩ := exists_splitting_field h c1
    refine ⟨L, hL, φ, hfin, ⟨σ, hσ⟩, ?_⟩
    set ψ := φ.comp (algebraMap Ab (FractionRing Ab)) with hψ
    have hpt : ∃ τ : Spec (CommRingCat.of L) ⟶ baseFibre c1 π ψ,
        τ ≫ baseFibreπ c1 π ψ = 𝟙 _ :=
      ⟨pullback.lift σ (𝟙 _) (by rw [hσ]; simp), pullback.lift_snd _ _ _⟩
    have hψe : EssFT ψ := essFT_comp _ _ (essFT_algebraMap_fractionRing _)
      (essFT_of_finite φ hfin)
    have hbij : Function.Bijective (M.aj ψ hψe) :=
      ⟨M.aj_injective ψ hψe, M.aj_surjective ψ hψe hpt⟩
    let e := MulEquiv.ofBijective (M.aj ψ hψe) hbij
    refine ⟨(AddMonoidHom.toMultiplicative (picDegZero (baseFibreπ c1 π ψ)).subtype).comp
      e.symm.toMonoidHom, ?_, ?_⟩
    · exact Subtype.val_injective.comp e.symm.injective
    · intro x
      have hmem := degZero_pullback_mem h c1 ha x ψ
      rw [hΦ ψ hψe x hmem]
      exact congrArg (fun y : Multiplicative (picDegZero (baseFibreπ c1 π ψ)) =>
        Multiplicative.ofAdd (Multiplicative.toAdd y).val)
        (e.symm_apply_apply (Multiplicative.ofAdd ⟨_, hmem⟩))

/-- **The relative Jacobian over a generalised base.** -/
theorem exists_relJacobian_g [CharZero k] (h : GSetting k Cb U T cb j π)
    (hd : RatPtDense (j ≫ cb)) :
    ∃ (Ab : Type u) (_ : CommRing Ab) (_ : Algebra k Ab) (_ : IsGBase k Ab)
      (c : Chart (j ≫ cb) Ab), Nonempty (RelJacobian h c) := by
  obtain ⟨Ab, _, _, _, c, R, _⟩ := exists_relJacobian_g_model h hd
  exact ⟨Ab, _, _, _, c, ⟨R⟩⟩

end KLOS.Neron.Spec.G

end
