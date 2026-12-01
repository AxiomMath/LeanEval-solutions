module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassBijective
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CodimensionTwoOpen
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.VRegAux

set_option maxSynthPendingDepth 3

/-!
# The regular locus `V` of a normal scheme (cluster L-sim, Néron helpers)

`V ⊂ X` the regular locus of a normal noetherian integral scheme `X`: its local rings are UFDs,
its complement has codimension `≥ 2`, hence `Cl(X) ≅ Cl(V)`; `KLOS.Div X` finite divisors give
Weil divisors on `X`, and `IsPrincipal` is class `0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  (V : X.Opens) (hV : (V : Set X) = {x | IsRegularLocalRing (X.presheaf.stalk x)})

include hV in
theorem ufd_stalk (y : V.toScheme) : UniqueFactorizationMonoid (V.toScheme.presheaf.stalk y) := by
  have h : IsRegularLocalRing (X.presheaf.stalk (V.ι y)) := by
    have : V.ι y ∈ (V : Set X) := y.2
    rw [hV] at this; exact this
  haveI := IsRegularLocalRing.uniqueFactorizationMonoid (X.presheaf.stalk (V.ι y))
  let e : X.presheaf.stalk (V.ι y) ≃+* V.toScheme.presheaf.stalk y :=
    (asIso (V.ι.stalkMap y)).commRingCatIsoToRingEquiv
  exact MulEquiv.uniqueFactorizationMonoid e.toMulEquiv inferInstance

include hV in
/-- The complement of the regular locus of a normal scheme has codimension `≥ 2`. -/
theorem two_le_codim (x : X) (hx : x ∉ V) :
    (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) := by
  by_contra h
  push Not at h
  have h1 : codimension (IrreducibleCloseds.closureSingleton x) ≤ 1 := by
    generalize codimension (IrreducibleCloseds.closureSingleton x) = c at h ⊢
    cases c with
    | top => simp at h
    | coe n =>
      norm_cast at h ⊢
      omega
  apply hx
  rw [← SetLike.mem_coe, hV]
  exact isRegularLocalRing_stalk_of_codimension_le_one x h1

include hV in
theorem isIntegral_V : IsIntegral V.toScheme :=
  isIntegral_of_two_le_codimension_compl V (two_le_codim V hV)

include hV in
theorem isDominant_V : haveI := isIntegral_V V hV; IsDominant V.ι :=
  haveI := isIntegral_V V hV
  isDominant_opensι V

/-- A finitely supported divisor on `X` as a Weil divisor (StacksDraft). -/
def divWeil (D : Div X) (hD : Function.support D |>.Finite) : WeilDivisor X :=
  ⟨Div.toPrimeDivisors D, fun _ => ⟨Set.univ, Filter.univ_mem,
    (hD.image (codimOneEquivPrimeDivisor X)).subset fun Z hZ => by
      refine ⟨(codimOneEquivPrimeDivisor X).symm Z, ?_, by simp⟩
      intro h0
      simp [Div.toPrimeDivisors, h0] at hZ⟩⟩

theorem divWeil_apply (D : Div X) (hD : Function.support D |>.Finite) (b : CodimOne X) :
    (divWeil D hD).val (codimOneEquivPrimeDivisor X b) = D b := by
  simp [divWeil, Div.toPrimeDivisors]

/-- `IsPrincipal` for finite divisors is vanishing of the class in `Cl(V)`. -/
theorem isPrincipal_iff_restrict_class_eq_zero (D : Div X) (hD : Function.support D |>.Finite) :
    IsPrincipal X D ↔
      haveI := isIntegral_V V hV
      haveI := isDominant_V V hV
      weilDivisorClassRestrictEquiv V (two_le_codim V hV) (divWeil D hD : weilDivisorClassGroup X) = 0 := by
  have hcomp : (divWeil D hD).val ∘ codimOneEquivPrimeDivisor X = D :=
    funext (divWeil_apply D hD)
  rw [AddEquivClass.map_eq_zero_iff, ← isPrincipal_iff_class_eq_zero, hcomp]

end KLOS.Lsim

end
