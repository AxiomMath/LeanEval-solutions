module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.HasDivClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.OdPointBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.OdPointCount
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection

set_option maxSynthPendingDepth 3

/-!
# Proof of the leaf `intersectionNumber_OD_point`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg.Leaf

variable {Γ : Scheme.{u}} [IsIntegral Γ] [IsLocallyNoetherian Γ] [IsNormal Γ]

/-- `m · [t]` is Cartier at every point once `Pi.single t m` is locally principal. -/
theorem isCartierAtD_of_isLocPrincipal (t : CodimOne Γ) (m : ℕ)
    (hΓ : KLOS.Div.IsLocPrincipal (Pi.single t (m : ℤ) : Div Γ)) (x : Γ) :
    KLOS.IsCartierAtD (KLOS.multPrime m t) x := by
  obtain ⟨U, hxU, g, hg0, hg⟩ := hΓ x
  refine ⟨g⁻¹, inv_ne_zero hg0, fun Z hZ => ?_⟩
  let y : CodimOne Γ := ⟨Z.genericPoint, Z.coheight_genericPoint⟩
  have hy : codimOneEquivPrimeDivisor Γ y = Z := by
    apply PrimeDivisor.genericPoint_injective
    simp [y]
  have hyU : y.1 ∈ U := hZ.mem_open U.2 hxU
  have h1 := hg y hyU
  have h2 := KLOS.multPrime_val_codimOne m t y
  rw [hy] at h2
  rw [h2, KLOS.ord_inv hg0]
  have : (m • KLOS.primeDiv t) y = (Pi.single t (m : ℤ) : Div Γ) y := by
    simp [KLOS.primeDiv, Pi.single_apply]
  show _ = _
  have h3 : -Γ.ord g Z.genericPoint = (Pi.single t (m : ℤ) : Div Γ) y := by
    have : Γ.ord g y.1 = Γ.ord g Z.genericPoint := rfl
    omega
  rw [this]; exact h3

/-- **Bridge.** `KLOS.OD (m t)` is the invertible sheaf of the effective Cartier divisor
`divisorIdeal (m t)`. -/
theorem nonempty_OD_iso (t : CodimOne Γ) (m : ℕ)
    (hΓ : KLOS.Div.IsLocPrincipal (Pi.single t (m : ℤ) : Div Γ)) :
    haveI := KLOS.OD_isInvertibleModule hΓ
    haveI := KLOS.divisorIdeal_isEffectiveCartier (KLOS.multPrime m t)
      (fun Z => by rw [KLOS.multPrime_val]; split_ifs <;> simp)
      (isCartierAtD_of_isLocPrincipal t m hΓ)
    Nonempty (KLOS.OD (Pi.single t (m : ℤ) : Div Γ) ≅
      Stacks.Divisors.modulesInvertibleSheaf (KLOS.divisorIdeal (KLOS.multPrime m t))) := by
  have hD0 : ∀ Z, 0 ≤ (KLOS.multPrime m t).val Z := fun Z => by
    rw [KLOS.multPrime_val]; split_ifs <;> simp
  have hC := isCartierAtD_of_isLocPrincipal t m hΓ
  haveI := KLOS.OD_isInvertibleModule hΓ
  haveI := KLOS.divisorIdeal_isEffectiveCartier (KLOS.multPrime m t) hD0 hC
  set D : Div Γ := Pi.single t (m : ℤ) with hDdef
  have hDnn : ∀ y : CodimOne Γ, 0 ≤ D y := fun y => by
    simp only [hDdef, Pi.single_apply]; split_ifs <;> simp
  have hh : Div.IsEffective (divisorOf (1 : Γ.functionField) + D) := fun y => by
    simpa [divisorOf, ord_one] using hDnn y
  set s : Γ(OD D, ⊤) := KLOS.odSecOf (D := D) 1 hh with hs
  have hs1 : KLOS.odSecVal D s ≠ 0 := by
    rw [hs, KLOS.odSecVal_odSecOf]; exact one_ne_zero
  have hord := fun y => ordAt_od hΓ s hs1 y
  have hne := (hord t).1
  have hcl := KLOS.ODB.hasDivClass_ordAt (OD D) hne
  have hfun : (fun y : CodimOne Γ => KLOS.Lsim.ordAt (OD D) (KLOS.Lsim.genVal (OD D) s) y.1) =
      D := by
    funext y
    rw [(hord y).2, hs, KLOS.odSecVal_odSecOf, KLOS.ord_one]; simp
  rw [hfun] at hcl
  obtain ⟨W, hW, hWcl⟩ := hcl
  have hWeq : W = KLOS.multPrime m t := by
    apply Subtype.ext
    funext Z
    obtain ⟨y, rfl⟩ := (codimOneEquivPrimeDivisor Γ).surjective Z
    rw [hW y, KLOS.multPrime_val_codimOne]
    simp [hDdef, KLOS.primeDiv, Pi.single_apply]
  subst hWeq
  have hinv : Stacks.SheafOfModules.IsInvertible Γ.sheaf.obj Γ.ringCatSheaf.property
      (Stacks.Divisors.modulesInvertibleSheaf (KLOS.divisorIdeal (KLOS.multPrime m t))) :=
    Stacks.Divisors.isTensorInvertible_invertibleSheaf _
  haveI hinv' : SheafOfModules.IsInvertible Γ.presheaf Γ.ringCatSheaf.2
      (Stacks.Divisors.modulesInvertibleSheaf (KLOS.divisorIdeal (KLOS.multPrime m t))) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hinv
  exact nonempty_iso_of_weilClass_eq _ _
    (hWcl.trans (KLOS.divisorIdeal_class _ hD0 hC).symm)

theorem intersectionNumber_OD_point_proof {k : Type u} [Field k] {Γ : Scheme.{u}} [IsIntegral Γ]
    [IsLocallyNoetherian Γ] [IsNormal Γ]
    (gΓ : Γ ⟶ Spec (.of k)) [IsProper gΓ] (hdim : topologicalKrullDim Γ = 1)
    (t : CodimOne Γ) (m : ℕ) (hΓ : Div.IsLocPrincipal (Pi.single t (m : ℤ) : Div Γ)) :
    haveI := OD_isInvertibleModule hΓ
    intersectionNumber k gΓ (𝟙 Γ) 1 hdim.le (fun _ => OD (Pi.single t (m : ℤ) : Div Γ)) =
      m * Stacks.EtaleCohomology.residueDegree gΓ t.1 := by
  haveI := OD_isInvertibleModule hΓ
  haveI := KLOS.divisorIdeal_isEffectiveCartier (KLOS.multPrime m t)
      (fun Z => by rw [KLOS.multPrime_val]; split_ifs <;> simp)
      (isCartierAtD_of_isLocPrincipal t m hΓ)
  obtain ⟨e⟩ := nonempty_OD_iso t m hΓ
  rw [intersectionNumber_one_eq_invertibleCurveDegree k gΓ (𝟙 Γ) hdim.le]
  have e1 : (Scheme.Modules.pullback (𝟙 Γ)).obj (OD (Pi.single t (m : ℤ) : Div Γ)) ≅
      Stacks.Divisors.modulesInvertibleSheaf (KLOS.divisorIdeal (KLOS.multPrime m t)) :=
    ((Scheme.Modules.pullbackId Γ).app _) ≪≫ e
  rw [invertibleCurveDegree_eq_of_iso k (𝟙 Γ ≫ gΓ) hdim.le e1,
    invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k (𝟙 Γ ≫ gΓ) hdim.le]
  have := finrank_divisor_point gΓ hdim t m
  exact_mod_cast this

end KLOS.P648.TDeg.Leaf

end
