module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp

set_option maxSynthPendingDepth 3

/-!
# A root of `P` at the generic point is a constant
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- If the value `t = -a/b` of the pencil parameter at the generic point is algebraic over `K`
(a root of `P ≠ 0`) then it is a constant `c ∈ K` (`NPVar.algClosed`), and `x ∈ Z(s₀ + c s₁)`. -/
theorem exists_const_of_root (H : PencilHyp gS L s₀ s₁ r p V G J B) {P : K[X]} (hP0 : P ≠ 0)
    {x : S} (hx : closure ({x} : Set S) = Set.univ) (e : L.presheaf.stalk x) (he : IsStalkBasis L x e)
    (a b : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s₀ = a • e)
    (hb : (L.presheaf.Γgerm x).hom s₁ = b • e) (t : S.presheaf.stalk x)
    (ht : t * (-b) = a) (h : P.eval₂ (stalkAlg gS x) t ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x))
    (hb' : b ≠ 0) :
    ∃ c : K, x ∈ zeroSetOf L (pencilSec L s₀ s₁ c gS) := by
  haveI := H.hS.irreducible
  haveI := H.hS.isIntegral
  have hgen : IsGenericPoint x (⊤ : Set S) := by
    simpa [IsGenericPoint] using hx
  have hxg : genericPoint S = x := (genericPoint_spec S).eq hgen
  subst hxg
  letI := functionFieldAlgebra gS
  have hmax : IsLocalRing.maximalIdeal (S.presheaf.stalk (genericPoint S)) = ⊥ := by
    ext y
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_bot]
    constructor
    · intro hy
      by_contra hne
      exact hy ((isUnit_iff_ne_zero (G₀ := S.functionField)).2 hne)
    · rintro rfl; simp
  have h0 : P.eval₂ (stalkAlg gS (genericPoint S)) t = 0 := by
    rw [hmax] at h; simpa using h
  have hinj : Function.Injective (stalkAlg gS (genericPoint S)) :=
    (stalkAlg gS (genericPoint S)).injective
  have halg : IsAlgebraic K (t : S.functionField) := by
    refine ⟨P, hP0, ?_⟩
    rw [Polynomial.aeval_def]
    exact h0
  obtain ⟨c, hc⟩ := H.hS.algClosed t halg
  refine ⟨c, ?_⟩
  have hct : stalkAlg gS (genericPoint S) c = t := hc
  rw [mem_zeroSetOf_iff_of_basis _ _ e he (a + stalkAlg gS (genericPoint S) c * b)]
  · have : a + stalkAlg gS (genericPoint S) c * b = 0 := by
      rw [hct, ← ht]; ring
    rw [this]; exact Submodule.zero_mem _
  · unfold pencilSec
    rw [map_add, Stacks.ModuleStalk.Γgerm_smul, ha, hb, add_smul, mul_smul]
    rfl

end KLOS.Lsim

end
