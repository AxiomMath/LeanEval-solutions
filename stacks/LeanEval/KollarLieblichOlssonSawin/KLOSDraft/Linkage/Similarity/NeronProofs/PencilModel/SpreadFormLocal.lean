module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.PowersProofs.Stalk
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize

set_option maxSynthPendingDepth 3

/-!
# Stalkwise description of `zeroSetOf` and `pencilFormZero` (local algebra)

At a point `x` of `S` the stalk `L_x` of the invertible sheaf `L` is free of rank one on a *stalk
basis* `e` (`Stacks.Divisors.IsStalkBasis`); writing the germs of `s₀, s₁` as `a e, b e`, the zero
sets of `s₀, s₁` and of a binary form `g(s₀, -s₁)` are read off from `a, b`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- The ring map `K → 𝒪_{S,x}` given by `gS` and the germ at `x`. -/
def stalkAlg (gS : S ⟶ Spec (.of K)) (x : S) : K →+* S.presheaf.stalk x :=
  (S.presheaf.Γgerm x).hom.comp (algebraMapΓ gS)

theorem eval₂_smul_of_isHomogeneous {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (g : MvPolynomial (Fin 2) R) (d : ℕ) (hg : g.IsHomogeneous d) (u : A) (v : Fin 2 → A) :
    MvPolynomial.eval₂ φ (fun i => u * v i) g = u ^ d * MvPolynomial.eval₂ φ v g := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    have := hg (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Every pair of sections has germs `a e, b e` for some stalk basis `e` of `L_x`. -/
theorem exists_stalkBasis_data (s₀ s₁ : Γ(L, ⊤)) (x : S) :
    ∃ (e : L.presheaf.stalk x) (a b : S.presheaf.stalk x), IsStalkBasis L x e ∧
      (L.presheaf.Γgerm x).hom s₀ = a • e ∧ (L.presheaf.Γgerm x).hom s₁ = b • e := by
  obtain ⟨V, hx, e0, he⟩ := Stacks.InvertibleStalk.exists_germ_isStalkBasis L x
  obtain ⟨a, ha⟩ := he.surjective ((L.presheaf.Γgerm x).hom s₀)
  obtain ⟨b, hb⟩ := he.surjective ((L.presheaf.Γgerm x).hom s₁)
  exact ⟨_, a, b, he, ha.symm, hb.symm⟩

/-- In a stalk basis `e`, a section `s` with germ `a e` vanishes at `x` iff `a ∈ 𝔪_x`. -/
theorem mem_zeroSetOf_iff_of_basis (s : Γ(L, ⊤)) (x : S) (e : L.presheaf.stalk x)
    (he : IsStalkBasis L x e) (a : S.presheaf.stalk x) (ha : (L.presheaf.Γgerm x).hom s = a • e) :
    x ∈ zeroSetOf L s ↔ a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
  have h1 : x ∈ zeroSetOf L s ↔ (L.presheaf.Γgerm x).hom s ∈ Stacks.ModuleStalk.maximalSmul L x := by
    unfold zeroSetOf
    rw [Set.mem_compl_iff, Stacks.Ample.mem_nonvanishingLocus_iff, not_not]
  rw [h1, ha, Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
  have := KLOS.Lsim.PowersProofs.IsStalkBasis.notMem_maximalSmul he
  simp [this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- **Stalkwise criterion for `pencilFormZero`**: for a form `g` homogeneous of degree `d` and any
stalk basis `e` with germs `s₀ = a e`, `s₁ = b e`, `x ∈ pencilFormZero g ↔ g(a, -b) ∈ 𝔪_x`. -/
theorem mem_pencilFormZero_iff (s₀ s₁ : Γ(L, ⊤)) (x : S) (e : L.presheaf.stalk x)
    (he : IsStalkBasis L x e) (a b : S.presheaf.stalk x)
    (ha : (L.presheaf.Γgerm x).hom s₀ = a • e) (hb : (L.presheaf.Γgerm x).hom s₁ = b • e)
    (g : MvPolynomial (Fin 2) K) (d : ℕ) (hg : g.IsHomogeneous d) :
    x ∈ pencilFormZero L s₀ s₁ gS g ↔
      MvPolynomial.eval₂ (stalkAlg gS x) ![a, -b] g ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk x) := by
  constructor
  · rintro ⟨e', hgen, a', b', ha', hb', hm⟩
    obtain ⟨c, hc⟩ := he.surjective e'
    obtain ⟨v, hv⟩ := hgen e
    replace hc : c • e = e' := hc
    have hvc : v * c = 1 := by
      refine he.injective ?_
      show (v * c) • e = 1 • e
      rw [mul_smul, hc, one_smul]
      exact hv.symm
    have hcu : IsUnit c := .of_mul_eq_one v (by rw [mul_comm]; exact hvc)
    have h0 : a = a' * c := by
      refine he.injective ?_
      show a • e = (a' * c) • e
      rw [mul_smul, hc, ← ha', ha]
    have h1 : b = b' * c := by
      refine he.injective ?_
      show b • e = (b' * c) • e
      rw [mul_smul, hc, ← hb', hb]
    have hvec : (![a, -b] : Fin 2 → S.presheaf.stalk x) = fun i => c * ![a', -b'] i := by
      funext i
      fin_cases i <;> simp [h0, h1, mul_comm]
    show MvPolynomial.eval₂ ((S.presheaf.Γgerm x).hom.comp (algebraMapΓ gS)) ![a, -b] g ∈ _
    rw [hvec, eval₂_smul_of_isHomogeneous _ g d hg]
    exact Ideal.mul_mem_left _ _ hm
  · intro hm
    exact ⟨e, fun m => by obtain ⟨r, hr⟩ := he.surjective m; exact ⟨r, hr.symm⟩, a, b, ha, hb, hm⟩

end KLOS.Lsim

end
