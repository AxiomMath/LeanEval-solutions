module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.Gmap
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpread

set_option maxSynthPendingDepth 3

/-!
# Spreading out points in the Poincaré section argument

Technical step in the construction of the map `Gg` on points: for an `L`-algebra `R`, a point
`p ∈ B(R)` and a morphism `g : B_K → J_K` of group objects over a field extension `K/L`, the images
`g(β_* p) ∈ J(K)` at all `L`-points `β` of `R` come from a single finitely generated subalgebra
`S ⊆ K`. This is the "spreading out" used to descend `g` to a finitely generated `L`-algebra, in
the spirit of the trace/spread arguments of `KLOSDraft.Arithmetic.Descent.TraceSpread`.

## Main results
* `KLOS.AV.PSP.spec` : specialization `R ⊗ S → S` at an `L`-point of `R`.
* `KLOS.AV.PSP.spread_chart` : spreading out of `g` along a chart, with finitely generated `S`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec KLOS.Descent TensorProduct

universe u

namespace KLOS.AV.PSP

variable {L K : Type u} [Field L] [Field K] [Algebra L K]

section
variable (R : Type u) [CommRing R] [Algebra L R]

theorem comm_right :
    (Algebra.TensorProduct.includeRight : K →ₐ[L] TensorProduct L R K).toRingHom.comp
        (algebraMap L K) =
      (algebraMap R (TensorProduct L R K)).comp (algebraMap L R) := by
  ext l
  simp [Algebra.TensorProduct.algebraMap_apply]


/-- the specialization `R ⊗ S → S` at an `L`-point `β` of `R`. -/
def spec (β : R →ₐ[L] L) (S : Type u) [CommRing S] [Algebra L S] :
    TensorProduct L R S →ₐ[L] S :=
  Algebra.TensorProduct.lift ((Algebra.ofId L S).comp β) (AlgHom.id L S)
    (fun _ _ => Commute.all _ _)

theorem spec_algebraMap (β : R →ₐ[L] L) (S : Type u) [CommRing S] [Algebra L S] (r : R) :
    spec R β S (algebraMap R (TensorProduct L R S) r) = algebraMap L S (β r) := by
  simp [spec, Algebra.TensorProduct.algebraMap_apply]

theorem spec_right (β : R →ₐ[L] L) (S : Type u) [CommRing S] [Algebra L S] (t : S) :
    spec R β S (Algebra.TensorProduct.includeRight t) = t := by
  simp [spec]

theorem spec_tensorMap (β : R →ₐ[L] L) (S : Subalgebra L K) (z : TensorProduct L R S) :
    S.val (spec R β S z) = spec R β K (Algebra.TensorProduct.map (AlgHom.id L R) S.val z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul r t => simp [spec]

end

theorem map_map' {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    {B B' B'' : Type u} [CommRing B] [CommRing B'] [CommRing B'']
    {ψ : A →+* B} {ψ' : A →+* B'} {ψ'' : A →+* B''} (ρ : B →+* B') (ρ' : B' →+* B'')
    (ρ'' : B →+* B'') (h : ρ.comp ψ = ψ') (h' : ρ'.comp ψ' = ψ'') (h'' : ρ''.comp ψ = ψ'')
    (e : ρ'.comp ρ = ρ'') (w : PtsAt J ψ) :
    PtsAt.map J ρ' h' (PtsAt.map J ρ h w) = PtsAt.map J ρ'' h'' w := by
  rw [PtsAt.map_map]
  exact PtsAt.map_congr J e _ _ w

instance lfp_baseChangeOver {A A' : Type u} [CommRing A] [CommRing A'] (ι : A →+* A')
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [LocallyOfFinitePresentation J.hom] :
    LocallyOfFinitePresentation (baseChangeOver ι J).hom :=
  show LocallyOfFinitePresentation (pullback.snd J.hom (Spec.map (CommRingCat.ofHom ι))) from
    inferInstance

variable {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B] [LocallyOfFinitePresentation J.hom]
  (g : baseChangeOver (algebraMap L K) B ⟶ baseChangeOver (algebraMap L K) J)

/-- **Spreading out** `g` along a chart: for an `L`-algebra `R` and `p ∈ B(R)` there is a finitely
generated subalgebra `S ⊆ K` such that for all `L`-points `β` of `R` the point `g(β_* p) ∈ J(K)`
comes from `J(S)`. -/
theorem spread_chart (R : Type u) [CommRing R] [Algebra L R] (p : PtsAt B (algebraMap L R)) :
    ∃ S : Subalgebra L K, S.FG ∧ ∀ β : R →ₐ[L] L, ∃ x : PtsAt J (algebraMap L S),
      PtsAt.map J S.val.toRingHom (RingHom.ext fun a => S.val.commutes a : S.val.toRingHom.comp
          (algebraMap L S) = (RingHom.id K).comp (algebraMap L K)) x =
        Gg g (RingHom.id K) (PtsAt.map B (algebraMap L K)
          (RingHom.ext fun a => rfl : (algebraMap L K).comp (RingHom.id L) =
            (RingHom.id K).comp (algebraMap L K))
          (PtsAt.map B β.toRingHom (RingHom.ext fun a => β.commutes a : β.toRingHom.comp
            (algebraMap L R) = RingHom.id L) p)) := by
  set χ : R →+* TensorProduct L R K := algebraMap R (TensorProduct L R K) with hχ
  set ψ0 : K →+* TensorProduct L R K :=
    (Algebra.TensorProduct.includeRight : K →ₐ[L] TensorProduct L R K).toRingHom with hψ0
  have hc : ψ0.comp (algebraMap L K) = χ.comp (algebraMap L R) := comm_right R
  set p0 : PtsAt B (ψ0.comp (algebraMap L K)) := PtsAt.map B χ hc.symm p with hp0
  set q0 := Gg g ψ0 p0 with hq0
  set s : PtsAt (baseChangeOver (algebraMap L R) J) (algebraMap R (TensorProduct L R K)) :=
    (ptsPullback (algebraMap L R) J χ).symm (PtsAt.map J (RingHom.id _) (by rw [RingHom.id_comp, hc]) q0) with hs
  obtain ⟨S, s', hs'⟩ := spread_fg (baseChangeOver (algebraMap L R) J) s
  refine ⟨S.1, S.2, fun β => ?_⟩
  set tmh := tensorMapHom (A := R) (R := S.1) (Ω := K) S.1.val with htmh
  set x' := ptsPullback (algebraMap L R) J (algebraMap R (TensorProduct L R S.1)) s' with hx'
  set σ := spec R β S.1 with hσ
  set σK := spec R β K with hσK
  have h3 : σ.toRingHom.comp ((algebraMap R (TensorProduct L R S.1)).comp (algebraMap L R)) =
      algebraMap L S.1 := by
    refine RingHom.ext fun l => ?_
    show spec R β S.1 (algebraMap R _ (algebraMap L R l)) = algebraMap L S.1 l
    rw [spec_algebraMap, AlgHom.commutes]
    rfl
  refine ⟨PtsAt.map J σ.toRingHom h3 x', ?_⟩
  have k1 : ptsPullback (algebraMap L R) J χ s =
      PtsAt.map J tmh (by rw [← RingHom.comp_assoc, tensorMapHom_comp_algebraMap]) x' := by
    rw [hs']
    exact ptsPullback_map _ _ _ _ _ _ _
  have k2 : ptsPullback (algebraMap L R) J χ s =
      PtsAt.map J (RingHom.id _) (by rw [RingHom.id_comp, hc]) q0 := by
    rw [hs]; exact MulEquiv.apply_symm_apply _ _
  have k3 := k1.symm.trans k2
  have e1 : S.1.val.toRingHom.comp σ.toRingHom = σK.toRingHom.comp tmh := by
    exact RingHom.ext fun z => spec_tensorMap R β S.1 z
  have e2 : σK.toRingHom.comp ψ0 = RingHom.id K :=
    RingHom.ext fun t => spec_right R β K t
  have e3 : σK.toRingHom.comp χ = (algebraMap L K).comp β.toRingHom :=
    RingHom.ext fun r => spec_algebraMap R β K r
  have hσ0 : σK.toRingHom.comp (ψ0.comp (algebraMap L K)) =
      (RingHom.id K).comp (algebraMap L K) := by rw [← RingHom.comp_assoc, e2]
  have r1 : PtsAt.map B σK.toRingHom hσ0 p0 =
      PtsAt.map B (algebraMap L K) (RingHom.ext fun a => rfl : (algebraMap L K).comp (RingHom.id L) =
            (RingHom.id K).comp (algebraMap L K))
        (PtsAt.map B β.toRingHom (RingHom.ext fun a => β.commutes a : β.toRingHom.comp
            (algebraMap L R) = RingHom.id L) p) := by
    have hh : ((algebraMap L K).comp β.toRingHom).comp (algebraMap L R) =
        (RingHom.id K).comp (algebraMap L K) := RingHom.ext fun a => by simp
    rw [hp0, map_map' B χ σK.toRingHom (σK.toRingHom.comp χ) _ hσ0 (by rw [e3]; exact hh) rfl,
      map_map' B β.toRingHom (algebraMap L K) ((algebraMap L K).comp β.toRingHom) _ _ hh rfl]
    exact PtsAt.map_congr B e3 _ _ p
  have r2 := Gg_map g ψ0 (RingHom.id K) σK.toRingHom e2 hσ0 p0
  have e4 : S.1.val.toRingHom.comp ((σ).toRingHom.comp ((algebraMap R (TensorProduct L R S.1)).comp
      (algebraMap L R))) = (RingHom.id K).comp (algebraMap L K) := by
    rw [h3]; exact RingHom.ext fun a => S.1.val.commutes a
  rw [← r1, r2]
  refine (map_map' J σ.toRingHom S.1.val.toRingHom (σK.toRingHom.comp tmh) h3
    (RingHom.ext fun a => S.1.val.commutes a) (by rw [← e1]; exact e4) e1 x').trans ?_
  have hσ' : σK.toRingHom.comp (χ.comp (algebraMap L R)) =
      (RingHom.id K).comp (algebraMap L K) := by
    rw [← RingHom.comp_assoc, e3]; exact RingHom.ext fun a => by simp
  have k4 := congrArg (PtsAt.map J σK.toRingHom hσ') k3
  rw [PtsAt.map_map, PtsAt.map_map] at k4
  refine (PtsAt.map_congr J rfl _ _ x').trans (k4.trans ?_)
  exact PtsAt.map_congr J (RingHom.comp_id _) _ _ q0

end KLOS.AV.PSP

end
