module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.HasDivClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.AmpleCartier
public import StacksFrontier.AlgebraicGeometry.Ample.Defs
public import StacksFrontier.AlgebraicGeometry.AmpleTensorPower.Basic
public import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassInjective

set_option maxSynthPendingDepth 3

/-!
# Ampleness of an invertible sheaf whose class is a multiple of an ample prime divisor
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The unit of rational functions attached to a nonzero element of the function field. -/
def ratUnit {f : X.functionField} (hf : f ≠ 0) : (Stacks.Chow.rationalFunctions X)ˣ :=
  Units.mk0 ((Stacks.Chow.rationalFunctionsEquivFunctionField X).val.symm f) (by simpa using hf)

/-- The Weil divisor `m · (div f + N · [H])`. -/
def ampleWeil (m N : ℕ) (H : CodimOne X) {f : X.functionField} (hf : f ≠ 0) : WeilDivisor X :=
  m • (multPrime N H + principalDivisor X (ratUnit hf))

theorem ampleWeil_val (m N : ℕ) (H : CodimOne X) {f : X.functionField} (hf : f ≠ 0)
    (Z : PrimeDivisor X) :
    (ampleWeil m N H hf).val Z = m * ((multPrime N H).val Z + X.ord f Z.genericPoint) := by
  simp [ampleWeil, ratUnit, principalDivisor_apply]
  ring

theorem ampleWeil_class (m N : ℕ) (H : CodimOne X) {f : X.functionField} (hf : f ≠ 0) :
    ((ampleWeil m N H hf : WeilDivisor X) : weilDivisorClassGroup X) =
      m • ((multPrime N H : WeilDivisor X) : weilDivisorClassGroup X) := by
  have : ((principalDivisor X (ratUnit hf) : WeilDivisor X) : weilDivisorClassGroup X) = 0 :=
    (mk_eq_zero_iff X _).mpr ⟨_, rfl⟩
  simp [ampleWeil, this]

theorem ampleWeil_val_codimOne (m N : ℕ) (H : CodimOne X) {f : X.functionField} (hf : f ≠ 0)
    (y : CodimOne X) :
    (ampleWeil m N H hf).val (codimOneEquivPrimeDivisor X y) =
      m * (divisorOf f + N • primeDiv H) y := by
  rw [ampleWeil_val, multPrime_val_codimOne, genericPoint_codimOneEquivPrimeDivisor]
  simp only [divisorOf, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  ring

theorem ampleWeil_nonneg (m N : ℕ) (H : CodimOne X) {f : X.functionField} (hf : f ≠ 0)
    (hpos : 0 ≤ divisorOf f + N • primeDiv H) (Z : PrimeDivisor X) :
    0 ≤ (ampleWeil m N H hf).val Z := by
  have := ampleWeil_val_codimOne m N H hf ((codimOneEquivPrimeDivisor X).symm Z)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  exact mul_nonneg (by positivity) (hpos _)

theorem isCartierAtD_ampleWeil (m N : ℕ) (H : CodimOne X) {f : X.functionField} (hf : f ≠ 0)
    {x : X} (hx : IsCartierAtD (multPrime N H) x) : IsCartierAtD (ampleWeil m N H hf) x := by
  obtain ⟨g, hg0, hg⟩ := hx
  refine ⟨(f * g) ^ m, pow_ne_zero _ (mul_ne_zero hf hg0), fun Z hZ => ?_⟩
  rw [ord_pow (mul_ne_zero hf hg0), Scheme.ord_mul hf hg0, hg Z hZ, ampleWeil_val]
  ring

theorem weilClass_multPrime (N : ℕ) (H : CodimOne X) :
    ((multPrime N H : WeilDivisor X) : weilDivisorClassGroup X) =
      N • (((codimOneEquivPrimeDivisor X H).toWeilDivisor : WeilDivisor X) :
        weilDivisorClassGroup X) := by
  simp [multPrime]

theorem weilClass_of_hasDivClass (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (H : CodimOne X)
    (hLc : HasDivClass L (m • primeDiv H)) :
    haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
    weilDivisorClassOfInvertibleSheaf X L =
      ((multPrime m H : WeilDivisor X) : weilDivisorClassGroup X) := by
  obtain ⟨W, hW, hcl⟩ := hLc
  have : W = multPrime m H := by
    apply Subtype.ext
    funext Z
    have h1 := hW ((codimOneEquivPrimeDivisor X).symm Z)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, ← multPrime_val_codimOne, Equiv.apply_symm_apply]
  rw [← this]
  exact hcl

attribute [local instance] schemePicardGroupAddCommGroup in
theorem weilClass_tensorPower (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L] (N : ℕ) :
    haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
    haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Scheme.Modules.tensorPowerModules L (N : ℤ)) :=
      Scheme.Modules.algebraicGeometryIsInvertible_tensorPowerModules L (N : ℤ)
    weilDivisorClassOfInvertibleSheaf X (Scheme.Modules.tensorPowerModules L (N : ℤ)) =
      N • weilDivisorClassOfInvertibleSheaf X L := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Scheme.Modules.tensorPowerModules L (N : ℤ)) :=
      Scheme.Modules.algebraicGeometryIsInvertible_tensorPowerModules L (N : ℤ)
  have hS : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr hL
  have h1 := Stacks.SheafOfModules.picardClass_tensorPower X.sheaf.obj X.ringCatSheaf.property L
    (N : ℤ)
  have hT : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Scheme.Modules.tensorPowerModules L (N : ℤ)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp
      (Scheme.Modules.algebraicGeometryIsInvertible_tensorPowerModules L (N : ℤ)) |> fun h => by
        exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr h
  have key := weilDivisorClassOfPicardClass_picardClass X
    (Scheme.Modules.tensorPowerModules L (N : ℤ))
  have key2 := weilDivisorClassOfPicardClass_picardClass X L
  have hmap : weilDivisorClassOfPicardClass X ((N : ℤ) •
      Stacks.SheafOfModules.picardClass X.sheaf.obj X.ringCatSheaf.property L hS) =
      (N : ℤ) • weilDivisorClassOfPicardClass X
        (Stacks.SheafOfModules.picardClass X.sheaf.obj X.ringCatSheaf.property L hS) :=
    map_zsmul (picardToWeilDivisorClassGroup X) (N : ℤ) _
  rw [← key, show Stacks.SheafOfModules.picardClass X.sheaf.obj X.ringCatSheaf.property
    (Scheme.Modules.tensorPowerModules L (N : ℤ)) hT = (N : ℤ) •
      Stacks.SheafOfModules.picardClass X.sheaf.obj X.ringCatSheaf.property L hS from h1, hmap,
    key2]
  exact natCast_zsmul _ N

attribute [local instance] schemePicardGroupAddCommGroup in
theorem nonempty_iso_of_weilClass_eq (M M' : X.Modules)
    [hM : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    [hM' : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M']
    (h : haveI := hM.toAlgebraicGeometry
      haveI := hM'.toAlgebraicGeometry
      weilDivisorClassOfInvertibleSheaf X M = weilDivisorClassOfInvertibleSheaf X M') :
    Nonempty (M ≅ M') := by
  refine (Stacks.SheafOfModules.picardClass_eq_iff X.sheaf.obj X.ringCatSheaf.property _ _
    hM hM').mp (picardToWeilDivisorClassGroup_injective X ?_)
  change weilDivisorClassOfPicardClass X _ = weilDivisorClassOfPicardClass X _
  exact (weilDivisorClassOfPicardClass_picardClass X _).trans
    (h.trans (weilDivisorClassOfPicardClass_picardClass X _).symm)

theorem supportSet_ampleWeil (m N : ℕ) (hm : 1 ≤ m) (H : CodimOne X) {f : X.functionField}
    (hf0 : f ≠ 0) (hpos : 0 ≤ divisorOf f + N • primeDiv H) :
    (divisorIdeal (ampleWeil m N H hf0)).supportSet = Div.supp (divisorOf f + N • primeDiv H) := by
  ext x'
  rw [mem_supportSet_divisorIdeal_iff _ (ampleWeil_nonneg m N H hf0 hpos)]
  simp only [Div.supp, Set.mem_iUnion, Function.mem_support, exists_prop]
  constructor
  · rintro ⟨Z, hZ, hne⟩
    refine ⟨⟨Z.genericPoint, Z.coheight_genericPoint⟩, ?_, specializes_iff_mem_closure.mp hZ⟩
    have hy : codimOneEquivPrimeDivisor X ⟨Z.genericPoint, Z.coheight_genericPoint⟩ = Z := by
      apply PrimeDivisor.genericPoint_injective
      simp
    rw [← hy, ampleWeil_val_codimOne] at hne
    intro h0
    exact hne (by rw [h0, mul_zero])
  · rintro ⟨y, hne, hy⟩
    refine ⟨codimOneEquivPrimeDivisor X y, by simpa using specializes_iff_mem_closure.mpr hy, ?_⟩
    rw [ampleWeil_val_codimOne]
    exact mul_ne_zero (by omega) hne

theorem isAmple_of_hasDivClass_aux [CompactSpace X] (H : CodimOne X)
    (hH : IsAmpleDiv (primeDiv H)) (L : X.Modules)
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ) (hm : 1 ≤ m)
    (hLc : HasDivClass L (m • primeDiv H)) : Scheme.Modules.IsAmple X L := by
  obtain ⟨N, hN, hCart, hdata⟩ := exists_ample_data H hH
  have hC : ∀ x, IsCartierAtD (multPrime N H) x := isCartierAtD_multPrime H N hCart
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨f, hf0, hpos, U, hUaff, hxU, hUeq⟩ := hdata x
  have hW : ∀ Z, 0 ≤ (ampleWeil m N H hf0).val Z := ampleWeil_nonneg m N H hf0 hpos
  have hWC : ∀ x, IsCartierAtD (ampleWeil m N H hf0) x := fun x =>
    isCartierAtD_ampleWeil m N H hf0 (hC x)
  haveI := divisorIdeal_isEffectiveCartier _ hW hWC
  have hLw : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Stacks.Divisors.modulesInvertibleSheaf (divisorIdeal (ampleWeil m N H hf0))) :=
    Stacks.Divisors.isTensorInvertible_invertibleSheaf _
  have hLwAG := hLw.toAlgebraicGeometry
  have hLc' := weilClass_of_hasDivClass L m H hLc
  have hT := weilClass_tensorPower L N
  have hcl := divisorIdeal_class _ hW hWC
  have hLN : Stacks.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (Scheme.Modules.tensorPowerModules L (N : ℤ)) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (Scheme.Modules.algebraicGeometryIsInvertible_tensorPowerModules L (N : ℤ))
  have hcls : weilDivisorClassOfInvertibleSheaf X (Scheme.Modules.tensorPowerModules L (N : ℤ)) =
      weilDivisorClassOfInvertibleSheaf X
        (Stacks.Divisors.modulesInvertibleSheaf (divisorIdeal (ampleWeil m N H hf0))) := by
    rw [hT, hLc', hcl, ampleWeil_class, weilClass_multPrime, weilClass_multPrime]
    exact smul_comm _ _ _
  obtain ⟨e⟩ := nonempty_iso_of_weilClass_eq _ _ hcls
  have hnv : Stacks.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace)
      (Scheme.Modules.tensorPowerModules L (N : ℤ))
      (SheafOfModules.sectionsMap e.symm.hom
        (Stacks.Divisors.canonicalSections (divisorIdeal (ampleWeil m N H hf0)))) = U := by
    refine TopologicalSpace.Opens.ext ?_
    have h1 := Stacks.SheafOfModules.nonvanishingOpen_sectionsMap (X := X.toRingedSpace) e.symm
      (Stacks.Divisors.canonicalSections (divisorIdeal (ampleWeil m N H hf0)))
    have h2 : (Stacks.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace)
        (Stacks.Divisors.modulesInvertibleSheaf (divisorIdeal (ampleWeil m N H hf0)))
        (Stacks.Divisors.canonicalSections (divisorIdeal (ampleWeil m N H hf0))) : Set X) =
        (U : Set X) := by
      show Stacks.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace)
        (Stacks.Divisors.invertibleSheaf (divisorIdeal (ampleWeil m N H hf0)))
        (Stacks.Divisors.canonicalSections (divisorIdeal (ampleWeil m N H hf0))) = _
      rw [Stacks.Divisors.nonvanishingLocus_canonicalSections,
        supportSet_ampleWeil m N hm H hf0 hpos, hUeq]
    exact (congrArg (fun V : X.Opens => (V : Set X)) h1).trans h2
  refine ⟨N, hN, SheafOfModules.sectionsMap e.symm.hom
    (Stacks.Divisors.canonicalSections (divisorIdeal (ampleWeil m N H hf0))), ?_, ?_⟩
  · exact (congrArg (fun V : X.Opens => x ∈ V) hnv).mpr hxU
  · exact (congrArg (fun V : X.Opens => IsAffineOpen V) hnv).mpr hUaff

end KLOS

end
