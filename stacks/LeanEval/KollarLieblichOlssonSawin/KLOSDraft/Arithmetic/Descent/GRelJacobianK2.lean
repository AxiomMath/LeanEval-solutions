module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GRelJacobianK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueB2

set_option maxSynthPendingDepth 3

/-!
# `RelJacobianK` at `K = k`: fibre degree over the chart versus over rational fibres

For a class `x₀ ∈ Pic T`, having degree `0` on all rational fibres (`degZero`) is equivalent to the
restriction of `x₀` to `T ×_U Spec(k ⊗ Ab)` having fibre degree `0` over all field points
(`famDegZero`), by degree constancy over the connected base `Spec Ab` and the existence of a
`k`-point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT essFT_algebraMap_fractionRing)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G
open KLOS.Neron.Spec.G.R2

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart (j ≫ cb) Ab)

theorem toBaseChange_picEquivK (x0 : T.picardGroup) :
    pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k) (algebraMap k _)
      (incA_compat (k := k) (Ab := Ab) k)) (picEquivK (j ≫ cb) π x0) =
    pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom (incA (k := k) (Ab := Ab) k)) ≫ c.ι))
      x0 := by
  show pullbackPicardHom _ (pullbackPicardHom (eT0 (j ≫ cb) π) x0) = _
  rw [← pullbackPicardHom_comp_apply]
  congr 2
  exact pullback.lift_fst _ _ _

theorem fibreMap_fst' {S S' : Type u} [CommRing S] [CommRing S'] (ψ : Ab →+* S) (θ : S →+* S') :
    fibreMap c π ψ θ ≫ pullback.fst π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) =
      pullback.fst π (Spec.map (CommRingCat.ofHom (θ.comp ψ)) ≫ c.ι) :=
  pullback.lift_fst _ _ _

theorem restr_picDegZero_congr {L : Type u} [Field L] {ψ1 ψ2 : Ab →+* L} (e : ψ1 = ψ2)
    (y : T.picardGroup) :
    pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom ψ1) ≫ c.ι)) y ∈
        picDegZero (relπ c π ψ1) ↔
      pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom ψ2) ≫ c.ι)) y ∈
        picDegZero (relπ c π ψ2) := by
  subst e; rfl

theorem mem_degZero_iff_rational (x0 : T.picardGroup) :
    x0 ∈ degZero c π ↔ ∀ φ : Ab →ₐ[k] k,
      pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.ι)) x0 ∈
        picDegZero (relπ c π φ.toRingHom) := by
  simp only [degZero, AddSubgroup.mem_iInf]
  exact forall_congr' fun φ => Iff.rfl

include h in
theorem toBaseChange_mem_famDegZero_iff [Nonempty (Ab →ₐ[k] k)] (x0 : T.picardGroup) :
    pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom (incA (k := k) (Ab := Ab) k)) ≫ c.ι))
      x0 ∈ famDegZero c π (incA (k := k) (Ab := Ab) k) ↔ x0 ∈ degZero c π := by
  rw [mem_degZero_iff_rational]
  constructor
  · intro hx φ
    simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap] at hx
    have := hx k inferInstance (evT (k := k) Ab k φ).toRingHom
    rw [← pullbackPicardHom_comp_apply, fibreMap_fst'] at this
    have e : (evT (k := k) Ab k φ).toRingHom.comp (incA (k := k) (Ab := Ab) k) = φ.toRingHom :=
      evT_comp_inclA Ab k φ
    have h2 := (restr_picDegZero_congr c e x0).1 this
    exact h2
  · intro hx
    obtain ⟨φ0⟩ := ‹Nonempty (Ab →ₐ[k] k)›
    haveI : PreconnectedSpace (Spec (CommRingCat.of Ab)) := preconnected_spec_of_isDomain Ab
    have hid := mem_famDegZero_of_connected h c (RingHom.id Ab)
      (pullbackPicardHom (pullback.fst π (Spec.map (CommRingCat.ofHom (RingHom.id Ab)) ≫ c.ι)) x0)
      φ0.toRingHom φ0.toRingHom (RingHom.comp_id _) (by
        rw [← pullbackPicardHom_comp_apply]
        have : fibreMap' c π (RingHom.id Ab) φ0.toRingHom φ0.toRingHom (RingHom.comp_id _) ≫
            pullback.fst π (Spec.map (CommRingCat.ofHom (RingHom.id Ab)) ≫ c.ι) =
            pullback.fst π (Spec.map (CommRingCat.ofHom φ0.toRingHom) ≫ c.ι) :=
          pullback.lift_fst _ _ _
        rw [this]
        exact hx φ0)
    simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap] at hid ⊢
    intro L _ θ
    have := hid L inferInstance (θ.comp (incA (k := k) (Ab := Ab) k))
    rw [← pullbackPicardHom_comp_apply] at this ⊢
    have e1 : fibreMap c π (RingHom.id Ab) (θ.comp (incA (k := k) (Ab := Ab) k)) ≫
        pullback.fst π (Spec.map (CommRingCat.ofHom (RingHom.id Ab)) ≫ c.ι) =
        pullback.fst π (Spec.map (CommRingCat.ofHom ((θ.comp (incA (k := k) (Ab := Ab) k)).comp
          (RingHom.id Ab))) ≫ c.ι) := pullback.lift_fst _ _ _
    rw [e1] at this
    rw [fibreMap_fst']
    exact this

include h in
/-- `CanonFor.degZero_mem` for the `D` of `relJacobianK_of_relJacobian`. -/
theorem degZero_mem_K [Nonempty (Ab →ₐ[k] k)] (x : (baseChangeK (j ≫ cb) π k).picardGroup)
    (hx : pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k) (algebraMap k _)
      (incA_compat (k := k) (Ab := Ab) k)) x ∈ famDegZero c π (incA (k := k) (Ab := Ab) k)) :
    x ∈ P0K c (π := π) := by
  rw [mem_P0K_iff]
  have : x = picEquivK (j ≫ cb) π ((picEquivK (j ≫ cb) π).symm x) := by simp
  rw [this, toBaseChange_picEquivK, toBaseChange_mem_famDegZero_iff h] at hx
  simpa using hx

include h in
/-- `CanonFor.mem_degZero` for the `D` of `relJacobianK_of_relJacobian`. -/
theorem mem_degZero_K [Nonempty (Ab →ₐ[k] k)] (x : (baseChangeK (j ≫ cb) π k).picardGroup)
    (hx : x ∈ P0K c (π := π)) :
    pullbackPicardHom (toBaseChange (π := π) c k (incA (k := k) (Ab := Ab) k) (algebraMap k _)
      (incA_compat (k := k) (Ab := Ab) k)) x ∈ famDegZero c π (incA (k := k) (Ab := Ab) k) := by
  rw [mem_P0K_iff] at hx
  have : x = picEquivK (j ≫ cb) π ((picEquivK (j ≫ cb) π).symm x) := by simp
  rw [this, toBaseChange_picEquivK, toBaseChange_mem_famDegZero_iff h]
  exact hx

end KLOS.Descent.G

end
