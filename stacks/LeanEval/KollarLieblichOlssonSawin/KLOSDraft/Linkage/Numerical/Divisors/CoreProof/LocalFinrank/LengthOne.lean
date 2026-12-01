module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LocalFinrank.Primes

set_option maxSynthPendingDepth 3

/-!
# `ℓ(𝒪_{X,x} / (P_a + P_h)) = 1` at a point of a reduced intersection
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof.LocalFinrank

variable {X : Scheme.{u}}

/-- If `A = closure {a}` and `V = closure {h}` meet reducedly, `A ⊄ V`, `A` a curve, and
`x ∈ A ∩ V`, `q` the prime of `a` in `𝒪_{X,x}`, then `ℓ(𝒪_{X,x}/(q + V_x)) = 1`
(the ring is reduced with only the maximal ideal as prime, so a field). -/
theorem length_quotient_prime_sup_eq_one {a h : X} (ha : height a = 1)
    (hpr : ¬ closure {a} ⊆ closure {h}) (hred : IsReducedInter a h) {x : X}
    (hxa : x ∈ closure {a}) (hxh : x ∈ closure {h})
    (q : PrimeSpectrum (X.presheaf.stalk x)) (hq : X.fromSpecStalk x q = a) :
    Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ (q.asIdeal ⊔
        IdealSheafData.stalk (Stacks.Chow.integralComponentAt h) x)) = 1 := by
  classical
  set A := Stacks.Chow.integralComponentAt a with hA
  set H := Stacks.Chow.integralComponentAt h with hH
  haveI : IsReduced (H.comap A.subschemeι).subscheme := by
    haveI : IsReduced (Limits.pullback A.subschemeι H.subschemeι) := hred
    exact isReduced_of_isOpenImmersion (H.comapIso A.subschemeι).hom
  have hxA : x ∈ A.support := by
    have := Stacks.Chow.coe_support_integralComponentAt a
    exact (by rw [← SetLike.mem_coe, hA, this]; exact hxa)
  have hxH : x ∈ H.support := by
    have := Stacks.Chow.coe_support_integralComponentAt h
    exact (by rw [← SetLike.mem_coe, hH, this]; exact hxh)
  have hsA : ∀ z : X, z ∈ A.support ↔ z ∈ closure {a} := fun z => by
    rw [← SetLike.mem_coe, hA, Stacks.Chow.coe_support_integralComponentAt]
  have hsH : ∀ z : X, z ∈ H.support ↔ z ∈ closure {h} := fun z => by
    rw [← SetLike.mem_coe, hH, Stacks.Chow.coe_support_integralComponentAt]
  have hqA : IdealSheafData.stalk A x = q.asIdeal := by
    rw [← Scheme.IdealSheafData.stalkIdeal_eq_stalk, hA, ← hq]
    exact Stacks.Chow.stalkIdeal_integralComponentAt_fromSpecStalk x q
  obtain ⟨w, hw⟩ := exists_compι_eq H A hxH hxA
  have hred' := isReduced_quotient_stalk_sup H A w
  have hker := ker_stalkMap_compι H A w
  have hQ : ∀ Q : PrimeSpectrum (X.presheaf.stalk x),
      IdealSheafData.stalk H x ⊔ IdealSheafData.stalk A x ≤ Q.asIdeal →
        Q.asIdeal = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    intro Q hQ
    have h1 := fromSpecStalk_mem_support_of_stalk_le H x Q (le_trans le_sup_left hQ)
    have h2 := fromSpecStalk_mem_support_of_stalk_le A x Q (le_trans le_sup_right hQ)
    rw [hsH] at h1
    rw [hsA] at h2
    have hya : X.fromSpecStalk x Q ≠ a := by
      intro e
      rw [e] at h1
      exact hpr (closure_minimal (by simpa using h1) isClosed_closure)
    have hyx : X.fromSpecStalk x Q ⤳ x := by
      have : X.fromSpecStalk x Q ∈ Set.range (X.fromSpecStalk x) := ⟨Q, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this
      exact this
    exact (fromSpecStalk_eq_self_iff Q).1
      (eq_of_mem_closure_of_specializes ha h2 hya hyx)
  subst hw
  have hne : IdealSheafData.stalk H (compι H A w) ⊔ IdealSheafData.stalk A (compι H A w) ≠ ⊤ := by
    intro htop
    have h1 : (1 : (X.presheaf.stalk (compι H A w))) ∈
        RingHom.ker ((compι H A).stalkMap w).hom := by
      rw [hker, htop]; trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have hle := IsLocalRing.le_maximalIdeal hne
  have hrad : (IdealSheafData.stalk H (compι H A w) ⊔ IdealSheafData.stalk A (compι H A w)).IsRadical :=
    (Ideal.isRadical_iff_quotient_reduced _).2 hred'
  have hJ : IdealSheafData.stalk H (compι H A w) ⊔ IdealSheafData.stalk A (compι H A w) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (compι H A w)) := by
    refine le_antisymm hle ?_
    rw [← hrad.radical, Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hP1, hP2⟩
    exact (hQ ⟨P, hP2⟩ hP1) ▸ le_rfl
  rw [sup_comm, ← hqA, hJ]
  haveI : (IsLocalRing.maximalIdeal (X.presheaf.stalk (compι H A w))).IsMaximal :=
    IsLocalRing.maximalIdeal.isMaximal _
  exact Module.length_eq_one_iff.2 (isSimpleModule_iff_quot_maximal.2 ⟨_, inferInstance, ⟨Submodule.quotEquivOfEq _ _ rfl⟩⟩)