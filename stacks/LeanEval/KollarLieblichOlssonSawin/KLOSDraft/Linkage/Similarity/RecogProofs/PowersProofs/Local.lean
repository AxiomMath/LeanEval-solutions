module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.PowersProofs.Stalk

set_option maxSynthPendingDepth 3

/-!
# Coordinates of powers of a section at a point (helpers for `Powers.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors Stacks.Ample
  Stacks.TensorSectionPower

universe u

namespace KLOS.Lsim.PowersProofs

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem exists_stalkBasis (N : X.Modules) [IsInvertibleModule X N] (y : X) :
    ∃ e : N.presheaf.stalk y, IsStalkBasis N y e := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N)
  obtain ⟨W, hyW, b, hb⟩ := exists_isStalkBasis_germ_of_isInvertible N this y
  exact ⟨_, hb⟩

/-- Generic value of a global section which is locally `a • c`. -/
theorem generic_germ_eq (N : X.Modules) (σ : Γ(N, ⊤)) {y : X} {U : X.Opens} (hy : y ∈ U)
    (a : Γ(X, U)) (c : Γ(N, U)) (h : N.presheaf.map (homOfLE le_top).op σ = a • c) :
    N.presheaf.germ ⊤ (genericPoint X) trivial σ =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy a) •
        toGenericStalk N y (N.presheaf.germ U y hy c) := by
  have hη : genericPoint X ∈ U := genericPoint_mem_of_mem hy
  have e : N.presheaf.germ ⊤ y trivial σ =
      X.presheaf.germ U y hy a • N.presheaf.germ U y hy c := by
    rw [← N.presheaf.germ_res_apply (homOfLE le_top) y hy σ, h, Scheme.Modules.germ_smul]
  rw [← toGenericStalk_germ (L := N) (x := y) (W := ⊤) trivial trivial σ, e, toGenericStalk_smul]

/-- Local form of a global section near `y`: `u|_U = f • b|_U` with `b` a stalk basis at `y`. -/
theorem exists_local_form (M : X.Modules) [IsInvertibleModule X M] (u : Γ(M, ⊤)) (y : X) :
    ∃ (U : X.Opens) (hy : y ∈ U) (f : Γ(X, U)) (b : Γ(M, U)),
      IsStalkBasis M y (M.presheaf.germ U y hy b) ∧
        M.presheaf.map (homOfLE le_top).op u = f • b := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
  obtain ⟨W, hyW, b, hb⟩ := exists_isStalkBasis_germ_of_isInvertible M this y
  obtain ⟨r, hr⟩ := hb.surjective (M.presheaf.germ ⊤ y trivial u)
  obtain ⟨V, hyV, f, hf⟩ := TopCat.Presheaf.germ_exist X.presheaf r
  have hy0 : y ∈ V ⊓ W := ⟨hyV, hyW⟩
  have iV : V ⊓ W ⟶ V := homOfLE inf_le_left
  have iW : V ⊓ W ⟶ W := homOfLE inf_le_right
  have iT : V ⊓ W ⟶ ⊤ := homOfLE le_top
  have e1 : M.presheaf.germ (V ⊓ W) y hy0 (M.presheaf.map iT.op u) =
      M.presheaf.germ ⊤ y trivial u :=
    M.presheaf.germ_res_apply iT y hy0 u
  have e2 : M.presheaf.germ (V ⊓ W) y hy0
      (X.presheaf.map iV.op f • M.presheaf.map iW.op b) =
      M.presheaf.germ ⊤ y trivial u := by
    rw [← hr, Scheme.Modules.germ_smul M hy0, X.presheaf.germ_res_apply iV y hy0 f,
      M.presheaf.germ_res_apply iW y hy0 b, hf]
  obtain ⟨U, hyU, i1, i2, hU⟩ := M.presheaf.germ_eq y hy0 hy0 _ _ (e1.trans e2.symm)
  refine ⟨U, hyU, X.presheaf.map (i2 ≫ iV).op f, M.presheaf.map (i2 ≫ iW).op b, ?_, ?_⟩
  · have := M.presheaf.germ_res_apply (i2 ≫ iW) y hyU b
    rw [this]; exact hb
  · have h1 : M.presheaf.map (homOfLE le_top).op u = M.presheaf.map i1.op (M.presheaf.map iT.op u) := by
      rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
    rw [h1, hU, Scheme.Modules.map_smul]
    congr 1
    · exact (ConcreteCategory.comp_apply _ _ _).symm.trans (by rw [← X.presheaf.map_comp]; rfl)
    · exact (ConcreteCategory.comp_apply _ _ _).symm.trans (by rw [← M.presheaf.map_comp]; rfl)

/-- The coordinate of the `(j+1)`-st power of a global section at `y` is the `(j+1)`-st power of the
coordinate of the section. -/
theorem exists_coord_secPow (M : X.Modules) [IsInvertibleModule X M] (u : Γ(M, ⊤)) (j : ℕ)
    (y : X) :
    ∃ r : X.functionField,
      IsCoordinateAt M y (M.presheaf.germ ⊤ (genericPoint X) trivial u) r ∧
      IsCoordinateAt (powObj M j) y
        ((powObj M j).presheaf.germ ⊤ (genericPoint X) trivial (secPow M u j)) (r ^ (j + 1)) := by
  obtain ⟨U, hy, f, b, hb, hu⟩ := exists_local_form M u y
  refine ⟨algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy f), ⟨_, hb, ?_⟩,
    ?_⟩
  · exact generic_germ_eq M u hy f b hu
  · haveI : IsInvertibleModule X (powObj M j) := inferInstance
    obtain ⟨e, he⟩ := exists_stalkBasis (powObj M j) y
    have hnv : y ∈ Stacks.NonvanishingLocusRestrict.nonvanishingLocusOn M U b :=
      (Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff M U hy).2
        (IsStalkBasis.notMem_maximalSmul hb)
    have hnv' := (Stacks.SectionPowerOpen.mem_nonvanishingLocusOn_secPow_iff M b j hy).2 hnv
    have hB : IsStalkBasis (powObj M j) y ((powObj M j).presheaf.germ U y hy (secPow M b j)) :=
      isStalkBasis_of_notMem_maximalSmul he
        ((Stacks.NonvanishingLocusRestrict.mem_nonvanishingLocusOn_iff _ U hy).1 hnv')
    refine ⟨_, hB, ?_⟩
    rw [← map_pow, ← map_pow]
    refine generic_germ_eq (powObj M j) (secPow M u j) hy (f ^ (j + 1)) (secPow M b j) ?_
    rw [map_secPow, hu, secPow_smul]

end KLOS.Lsim.PowersProofs

end
