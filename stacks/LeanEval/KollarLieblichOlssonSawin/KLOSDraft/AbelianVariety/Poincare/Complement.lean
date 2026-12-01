module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ComplementClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ComplementSurj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.ComplementSum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SumHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelPoints

set_option maxSynthPendingDepth 3

/-!
# C1: Poincaré reducibility (Mumford §19 Thm 1, via the correspondence `ρ`)

Let `B ⊆ A`, `N` ample on `A`, `Z = {x : ρ x = 0}` (closed subgroup, `ρ x = [(t_x^*N ⊗ N⁻¹)|_B]`).
Then `A(L) = B(L) + Z(L)` (C-c.2), `B ∩ Z ⊆ K(N|_B)` is finite, so with `B'` the reduced
irreducible component of `Z` for a suitable (minimal covering) component, `B × B' → A` is
surjective with finite kernel.  No dimension count is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

theorem exists_complement_aux [IsAlgClosed L] [CharZero L] (A B : Ob L) [GrpObj A]
    [IsCommMonObj A] [GrpObj B] [IsAbelianVariety L A] [IsAbelianVariety L B] (i : B ⟶ A)
    [IsMonHom i] (hi : IsClosedImmersion i.left) :
    ∃ (B' : Ob L) (_ : GrpObj B') (_ : IsAbelianVariety L B') (j : B' ⟶ A) (_ : IsMonHom j),
      IsClosedImmersion j.left ∧ IsIsogeny (sumHom_poincare i j) := by
  haveI : IsProper B.hom := (inferInstance : IsAbelianVariety L B).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral B.hom :=
    (inferInstance : IsAbelianVariety L B).toGeometricallyIntegral
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  haveI := hi
  obtain ⟨N, hN⟩ := exists_isAmple A
  obtain ⟨T, hT, hTx⟩ := Complement.exists_isRatSubgroup_rho i N
  have hcov : Complement.Cov i T := fun x => by
    obtain ⟨b, z, hz, hx⟩ := Complement.exists_mul_rho_eq_zero i hi N hN x
    exact ⟨b, z, (hTx z).1 hz, hx⟩
  obtain ⟨C, hC, hCcov⟩ := Complement.exists_maxIrr_cov i hT hcov
  obtain ⟨B', gB', cB', av', j, hjm, hjci, hrange⟩ :=
    Poincare.exists_abelianSubvariety_range_eq hT hC
  refine ⟨B', gB', av', j, hjm, hjci, ?_⟩
  haveI := hjci
  haveI : IsProper B'.hom := av'.toIsProperVariety.toIsProper
  haveI : IsProper A.hom := (inferInstance : IsAbelianVariety L A).toIsProperVariety.toIsProper
  haveI : IsProper (B ⊗ B').hom := inferInstance
  haveI : LocallyOfFiniteType (B ⊗ B').hom := inferInstance
  haveI : IsMonHom (sumHom_poincare i j) := by
    show IsMonHom ((fst B B' ≫ i) * (snd B B' ≫ j))
    exact Stacks.Groupoids.isMonHom_mul _ _
  have hmono : Mono j := by
    haveI : Mono j.left := inferInstance
    exact Over.mono_of_mono_left j
  refine { surjective := ?_, finite_ker := ?_ }
  · haveI : IsProper ((sumHom_poincare i j).left ≫ A.hom) := by rw [Over.w]; infer_instance
    haveI : IsProper (sumHom_poincare i j).left := IsProper.of_comp _ A.hom
    have hW := Poincare.eq_univ_of_forall_rationalPoint A.hom (Set.range (sumHom_poincare i j).left)
      (sumHom_poincare i j).left.isClosedMap.isClosed_range (fun t ht => ?_)
    · intro a
      have : a ∈ Set.range (sumHom_poincare i j).left := hW ▸ Set.mem_univ a
      exact this
    obtain ⟨b, y, hy, hx⟩ := hCcov (Poincare.ofSection A t ht)
    obtain ⟨c, hc⟩ := Complement.exists_lift_of_range j y (by rw [hrange]; exact hy)
    have hp : lift b c ≫ sumHom_poincare i j = Poincare.ofSection A t ht := by
      rw [hx, ← hc]
      simp only [sumHom_poincare, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]
    rintro _ ⟨s, rfl⟩
    exact ⟨(lift b c).left s, congrArg (fun m : 𝟙_ (Ob L) ⟶ A => m.left s) hp⟩
  · have key : ∀ p : 𝟙_ (Ob L) ⟶ B ⊗ B', p ≫ sumHom_poincare i j = 1 →
        (p ≫ fst B B') ≫ i = ((p ≫ snd B B') ≫ j)⁻¹ := by
      intro p hp
      have hp' : p ≫ (fst B B' ≫ i * snd B B' ≫ j) = 1 := hp
      rw [MonObj.comp_mul] at hp'
      simp only [Category.assoc]
      exact mul_eq_one_iff_eq_inv.1 hp'
    apply Poincare.isFinite_kerHom_of_finite_points
    refine Set.Finite.of_injOn (f := fun p => p ≫ fst B B')
      (t := {b : 𝟙_ (Ob L) ⟶ B | Complement.rho i N (b ≫ i) = 0}) ?_ ?_
      (Complement.finite_rho_eq_zero i hi N hN)
    · intro p hp
      have hp' : p ≫ sumHom_poincare i j = 1 := hp
      have h0 : Complement.rho i N ((p ≫ snd B B') ≫ j) = 0 := (hTx _).2 (by
        rintro _ ⟨a, rfl⟩
        exact hC.subset (by rw [← hrange]; exact ⟨((p ≫ snd B B').left a), rfl⟩))
      show Complement.rho i N ((p ≫ fst B B') ≫ i) = 0
      rw [key p hp', Complement.rho_inv, h0, neg_zero]
    · intro p hp p' hp' h
      have h1 := key p hp
      have h2 := key p' hp'
      have h' : p ≫ fst B B' = p' ≫ fst B B' := h
      rw [h'] at h1
      have h3 : (p ≫ snd B B') ≫ j = (p' ≫ snd B B') ≫ j := inv_injective (h1.symm.trans h2)
      have h4 := (cancel_mono j).1 h3
      exact CartesianMonoidalCategory.hom_ext _ _ h' h4

end KLOS.AV

end
