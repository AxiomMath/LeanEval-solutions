module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Etale.Statements
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootOfUnityTrivializesMu
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Vendor.Weil.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.AbelianRepresentedSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantIsConstructible
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLocallyConstantLimitCategory
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteLocallyConstantUlift
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafHom

set_option maxSynthPendingDepth 3

/-!
# W4: `μ_ℓ` (lifted to `AddCommGrpCat.{u+1}`) is a constructible sheaf over an algebraically
closed field of characteristic `0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.Neron KLOS.Descent

universe u

namespace KLOS.Descent.Lnt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (S T : B.Scheme) (f : T ⟶ S),
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) AddCommGrpCat.{u + 1}]

/-- The constant sheaf on a finite abelian group is finite locally constant. -/
theorem isFiniteLocallyConstant_constantSheaf (T : B.Scheme) (M : AddCommGrpCat.{u + 1})
    [Finite M] :
    SmallEtale.IsFiniteLocallyConstant B T.obj T.property
      ((constantSheaf (SmallEtale.topology B T.obj T.property) AddCommGrpCat.{u + 1}).obj M) := by
  let J := SmallEtale.topology B T.obj T.property
  refine ⟨fun U => ⟨PUnit, fun _ => U, fun _ => 𝟙 U, ?_, fun _ => ⟨M, inferInstance, ⟨?_⟩⟩⟩⟩
  · have : Sieve.ofArrows (fun _ : PUnit => U) (fun _ => 𝟙 U) = ⊤ := by
      ext Y g
      simp only [Sieve.top_apply, iff_true]
      exact ⟨U, g, 𝟙 U, Presieve.ofArrows.mk PUnit.unit, Category.comp_id _⟩
    rw [this]
    exact J.top_mem U
  · exact (Stacks.ConstantSheaf.overPullbackConstantSheafIso J AddCommGrpCat.{u + 1} U).app M

/-- `μ_ℓ` on a `k`-scheme is isomorphic to the constant sheaf `ℤ/ℓ`. -/
theorem nonempty_muLiftIso_constant (T : B.Scheme) (p : T.obj ⟶ Spec (.of k)) :
    Nonempty (muLift B ℓ T ≅
      (constantSheaf (SmallEtale.topology B T.obj T.property) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ULift.{u} (ZMod ℓ))))) := by
  haveI : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  haveI : NeZero (ℓ : k) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne ℓ)⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  let φ : k →+* Γ(T.obj, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  have hn : IsUnit (ℓ : Γ(T.obj, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr (NeZero.ne (ℓ : k))).map φ
  have hζn : φ ζ0 ^ ℓ = 1 := by rw [← map_pow, hζ0.pow_eq_one, map_one]
  have hζ : ∀ m, 0 < m → m < ℓ → IsUnit (φ ζ0 ^ m - 1) := by
    intro m hm hml
    have : ζ0 ^ m - 1 ≠ 0 := sub_ne_zero.mpr (hζ0.pow_ne_one_of_pos_of_lt hm.ne' hml)
    simpa only [map_sub, map_pow, map_one] using (isUnit_iff_ne_zero.mpr this).map φ
  let J := SmallEtale.topology B T.obj T.property
  let e0 := constantZModSheafIsoRootsOfUnitySheafOfIsUnit B T.property hn hζn hζ
  haveI : J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  haveI : J.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  haveI := GrothendieckTopology.preservesSheafification_addCommGrpCatUliftFunctor J
  exact ⟨((sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).mapIso e0).symm ≪≫
    (constantCommuteCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).app
      (AddCommGrpCat.of (ULift.{u} (ZMod ℓ)))⟩

/-- Over an algebraically closed field of characteristic `0`, `μ_ℓ` on a `k`-scheme is a finite
locally constant sheaf (it is isomorphic to the constant sheaf `ℤ/ℓ`). -/
theorem isFiniteLocallyConstant_muLift (T : B.Scheme) (p : T.obj ⟶ Spec (.of k)) :
    SmallEtale.IsFiniteLocallyConstant B T.obj T.property (muLift B ℓ T) :=
  Stacks.ConstantSheaf.IsFiniteLocallyConstant.of_iso _ (nonempty_muLiftIso_constant B ℓ T p).some.symm
    (isFiniteLocallyConstant_constantSheaf B T _)

end KLOS.Descent.Lnt

end
