module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SepAmple.QF

set_option maxSynthPendingDepth 3

/-!
# A proper morphism contracting no integral curve to a closed point is locally quasi-finite
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton coe_closureSingleton)

universe u

namespace KLOS.P648.NM

variable {k : Type u} [Field k]

/-- Closed irreducible sets that are not a point contain two distinct closed points. -/
theorem exists_two_closed_points' {X : Type*} [TopologicalSpace X] [JacobsonSpace X] {T : Set X}
    (hT : IsClosed T) (z : X) (hz : z ∈ T) (hzc : ¬ IsClosed ({z} : Set X)) :
    ∃ a b : X, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ IsClosed ({a} : Set X) ∧ IsClosed ({b} : Set X) := by
  obtain ⟨a, haT, hac⟩ := nonempty_inter_closedPoints (X := X) ⟨z, hz⟩ hT.isLocallyClosed
  have hac' : IsClosed ({a} : Set X) := by simpa [closedPoints] using hac
  have hza : z ≠ a := fun h => hzc (h ▸ hac')
  obtain ⟨b, hbT, hbc⟩ := nonempty_inter_closedPoints (X := X) (Z := T ∩ {a}ᶜ) ⟨z, hz, hza⟩
    (hT.isLocallyClosed.inter hac'.isOpen_compl.isLocallyClosed)
  refine ⟨a, b, haT, hbT.1, fun h => hbT.2 h.symm, hac', ?_⟩
  simpa [closedPoints] using hbc

/-- **A proper morphism of finite type schemes over a field contracting no integral closed curve to
a closed point is locally quasi-finite.** -/
theorem locallyQuasiFinite_of_no_contracted_curve {Y P : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    [IsProper g] (fX : P ⟶ Spec (.of k)) [IsSeparated fX] (p : Y ⟶ P) (hp : p ≫ fX = g)
    (hno : ∀ {C : Scheme.{u}} (j : C ⟶ Y) [IsClosedImmersion j] [IsIntegral C],
      topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞) → ∀ y : P, IsClosed ({y} : Set P) →
        Set.range (j ≫ p).base ⊆ {y} → False) :
    LocallyQuasiFinite p := by
  haveI : IsProper (p ≫ fX) := by rw [hp]; infer_instance
  haveI : IsProper p := IsProper.of_comp p fX
  haveI : LocallyOfFiniteType (p ≫ fX) := by rw [hp]; infer_instance
  haveI : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p fX
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace g
  haveI : NoetherianSpace Y := by
    haveI : IsNoetherian Y := isNoetherian_of_isProper_of_locallyOfFiniteType k g
    infer_instance
  refine KLOS.Lsim.locallyQuasiFinite_of_closed_fibres p fun x hx z hz => ?_
  by_contra hzc
  obtain ⟨a, b, haT, hbT, hab, hac, hbc⟩ :=
    exists_two_closed_points' (X := Y) (isClosed_closure : IsClosed (closure {z})) z
      (subset_closure rfl) hzc
  obtain ⟨C, hCW, hC⟩ := exists_dim_one_le_of_mem g (closureSingleton z) (p := a) (q := b)
    (by rw [coe_closureSingleton]; exact haT) (by rw [coe_closureSingleton]; exact hbT) hac hbc hab
  obtain ⟨Z, j, hj, hZ, hdim, hrange⟩ := exists_integral_closedImmersion_of_irreducibleCloseds C hC
  have hxc : IsClosed ({p.base x} : Set P) := by
    have := p.isClosedMap _ hx
    rwa [Set.image_singleton] at this
  refine hno j hdim (p.base x) hxc ?_
  rintro _ ⟨u, rfl⟩
  have h1 : j.base u ∈ closure ({z} : Set Y) := by
    have : j.base u ∈ (C : Set Y) := hrange ▸ ⟨u, rfl⟩
    have h2 : (C : Set Y) ⊆ (closureSingleton z : Set Y) := hCW
    rw [coe_closureSingleton] at h2
    exact h2 this
  have h3 : p.base (j.base u) ∈ closure ({p.base z} : Set P) := by
    have := image_closure_subset_closure_image (f := p.base) p.base.hom.continuous
      (s := ({z} : Set Y)) (Set.mem_image_of_mem _ h1)
    rwa [Set.image_singleton] at this
  rw [hz, hxc.closure_eq] at h3
  exact h3

end KLOS.P648.NM

end
