module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.LineFubiniDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# From `closureDim S + 2 ≤ dim V` to `CodimGE2` in the coordinates of any basis

Pure commutative algebra bridge between the dimension count of the Ji cluster (`Ji.closureDim`,
computed in the coordinates `coords` of `Module.finBasis`) and the codimension predicate
`CodimGE2` of the Linkage cluster (computed in the coordinates of an arbitrary basis `b`).
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Lsim.Dense

section LinChange

variable {K : Type*} [Field K] {n r m : ℕ}

/-- The `K`-algebra map `K[y₁..y_r] → K[x₁..x_n]` induced by a linear map `f : Kⁿ → Kʳ`
(`yⱼ ↦ f(x)ⱼ`). -/
def linSub (f : (Fin n → K) →ₗ[K] (Fin r → K)) :
    MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun j => ∑ i, C (f (Pi.single i 1) j) * X i

theorem linear_apply_eq_sum (f : (Fin n → K) →ₗ[K] (Fin r → K)) (x : Fin n → K) (j : Fin r) :
    f x j = ∑ i, x i * f (Pi.single i 1) j := by
  have hs : ∀ i, (Pi.single i (1 : K) : Fin n → K) = fun j => if i = j then 1 else 0 := by
    intro i; ext j; simp [Pi.single_apply, eq_comm]
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ f x]
  simp [Finset.sum_apply, hs]

theorem linSub_X (f : (Fin n → K) →ₗ[K] (Fin r → K)) (j : Fin r) :
    linSub f (X j) = ∑ i, C (f (Pi.single i 1) j) * X i := by
  simp [linSub]

theorem linSub_C (f : (Fin n → K) →ₗ[K] (Fin r → K)) (a : K) : linSub f (C a) = C a := by
  simp [linSub]

theorem eval_linSub (f : (Fin n → K) →ₗ[K] (Fin r → K)) (x : Fin n → K)
    (p : MvPolynomial (Fin r) K) : eval x (linSub f p) = eval (f x) p := by
  have h : ((MvPolynomial.aeval x : MvPolynomial (Fin n) K →ₐ[K] K).comp (linSub f)) =
      MvPolynomial.aeval (f x) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [linSub_X, linear_apply_eq_sum f x j, mul_comm]
  have := congrArg (fun φ => φ p) h
  simpa using this

theorem linSub_comp (f : (Fin n → K) →ₗ[K] (Fin r → K)) (g : (Fin r → K) →ₗ[K] (Fin m → K)) :
    (linSub f).comp (linSub g) = linSub (g ∘ₗ f) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply, linSub_X, linSub_X, map_sum]
  have : ∀ i, g (f (Pi.single i 1)) k = ∑ j, f (Pi.single i 1) j * g (Pi.single j 1) k := by
    intro i
    simpa using linear_apply_eq_sum g (f (Pi.single i 1)) k
  simp only [map_mul, linSub_C, linSub_X, LinearMap.comp_apply, this, map_sum, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem linSub_id : linSub (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [linSub, Pi.single_apply]

/-- Dimension of the closure is invariant under linear isomorphisms. -/
theorem ringKrullDim_vanishingIdeal_le_of_linearEquiv (f : (Fin n → K) ≃ₗ[K] (Fin r → K))
    (A : Set (Fin n → K)) (B : Set (Fin r → K)) (hB : B = f '' A) :
    ringKrullDim (MvPolynomial (Fin r) K ⧸ MvPolynomial.vanishingIdeal K B) ≤
      ringKrullDim (MvPolynomial (Fin n) K ⧸ MvPolynomial.vanishingIdeal K A) := by
  set ψ := linSub (f.symm : (Fin r → K) →ₗ[K] (Fin n → K))
  have hker : MvPolynomial.vanishingIdeal K A ≤
      (MvPolynomial.vanishingIdeal K B).comap ψ.toRingHom := by
    intro p hp
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    intro c hc
    have hp' := (MvPolynomial.mem_vanishingIdeal_iff.1 hp) (f.symm c)
      (by subst hB; obtain ⟨a, ha, rfl⟩ := hc; simpa using ha)
    simpa [ψ, eval_linSub] using hp'
  have hsurj : Function.Surjective ψ := by
    intro q
    refine ⟨linSub (f : (Fin n → K) →ₗ[K] (Fin r → K)) q, ?_⟩
    have := linSub_comp (f.symm : (Fin r → K) →ₗ[K] (Fin n → K))
      (f : (Fin n → K) →ₗ[K] (Fin r → K))
    have h2 : (f : (Fin n → K) →ₗ[K] (Fin r → K)) ∘ₗ (f.symm : (Fin r → K) →ₗ[K] (Fin n → K))
        = LinearMap.id := by ext; simp
    rw [h2, linSub_id] at this
    exact congrArg (fun φ => φ q) this
  exact ringKrullDim_le_of_surjective (Ideal.quotientMap _ ψ.toRingHom hker)
    (Ideal.quotientMap_surjective hsurj)

end LinChange

/-- **Coordinates of a closed cone of codimension `≥ 2`.**  Let `V` be a finite-dimensional vector
space over a field `K`, `S ⊆ V` with `closureDim S + 2 ≤ dim V`, and `b` any basis of `V`. Then
the set of coordinate vectors `c` with `Σ cᵢ bᵢ ∈ S` satisfies `CodimGE2`.

Proof: (1) a linear change of coordinates `K^r ≅ K^r` (from `Module.finBasis` to `b`) induces a
`K`-algebra automorphism of `K[x₁..x_r]` carrying the vanishing ideal of one coordinate image of
`S` to the other, so `closureDim` may be computed in the `b`-coordinates (`MvPolynomial.rename`
does not suffice: use `MvPolynomial.aeval` of the linear forms, an `AlgEquiv`); (2) take
`I = vanishingIdeal K {c | Σ cᵢ bᵢ ∈ S}`; for a prime `P ⊇ I`,
`trdeg K (K[x]/P) = ringKrullDim (K[x]/P) ≤ ringKrullDim (K[x]/I) ≤ r - 2` (finite type domains:
`ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg`, as used in
`Ji/BertiniDecomp/LineAvoid.lean`; monotonicity `ringKrullDim_quotient_le` style). -/
theorem codimGE2_of_closureDim_add_two_le {K : Type u} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (S : Set V)
    (hS : KLOS.Ji.closureDim (k := K) S + 2 ≤ (Module.finrank K V : WithBot ℕ∞))
    {r : ℕ} (b : Module.Basis (Fin r) K V) :
    CodimGE2 {c : Fin r → K | ∑ i, c i • b i ∈ S} := by
  classical
  have hr : Module.finrank K V = r := by simpa using Module.finrank_eq_card_basis b
  let f : (Fin (Module.finrank K V) → K) ≃ₗ[K] (Fin r → K) :=
    (Module.finBasis K V).equivFun.symm ≪≫ₗ b.equivFun
  let A : Set (Fin (Module.finrank K V) → K) := KLOS.Bertini.coords (k := K) '' S
  let B : Set (Fin r → K) := {c | ∑ i, c i • b i ∈ S}
  have hc : ∀ v : V, f (KLOS.Bertini.coords (k := K) v) = b.equivFun v := by
    intro v
    have : (Module.finBasis K V).equivFun.symm (KLOS.Bertini.coords (k := K) v) = v :=
      (Module.finBasis K V).equivFun.symm_apply_eq.2 rfl
    show b.equivFun ((Module.finBasis K V).equivFun.symm (KLOS.Bertini.coords (k := K) v)) = _
    rw [this]
  have hB : B = f '' A := by
    ext c
    constructor
    · intro h
      refine ⟨KLOS.Bertini.coords (k := K) (∑ i, c i • b i), ⟨_, h, rfl⟩, ?_⟩
      rw [hc]
      have : ∑ i, c i • b i = b.equivFun.symm c := (Module.Basis.equivFun_symm_apply b c).symm
      rw [this]
      exact b.equivFun.apply_symm_apply c
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      simp only [B, Set.mem_setOf_eq]
      rw [hc, Module.Basis.sum_equivFun]
      exact hv
  have hdim := ringKrullDim_vanishingIdeal_le_of_linearEquiv f A B hB
  refine ⟨MvPolynomial.vanishingIdeal K B, ?_, ?_⟩
  · intro c hc p hp
    simpa using (MvPolynomial.mem_vanishingIdeal_iff.1 hp) c hc
  · intro P hP hle
    haveI := Ideal.Quotient.isDomain P
    haveI : Algebra.FiniteType K (MvPolynomial (Fin r) K ⧸ P) :=
      (inferInstance : Algebra.FiniteType K (MvPolynomial (Fin r) K)).of_surjective
        (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
    have hd := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, u, u, 0} K
      (MvPolynomial (Fin r) K ⧸ P) (FractionRing (MvPolynomial (Fin r) K ⧸ P))).1
    have htr : Algebra.trdeg K (MvPolynomial (Fin r) K ⧸ P) =
        Algebra.trdeg K (FractionRing (MvPolynomial (Fin r) K ⧸ P)) := by
      haveI : Algebra.IsAlgebraic (MvPolynomial (Fin r) K ⧸ P)
          (FractionRing (MvPolynomial (Fin r) K ⧸ P)) :=
        IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial (Fin r) K ⧸ P))
      have h0 := trdeg_add_eq K (MvPolynomial (Fin r) K ⧸ P)
        (A := FractionRing (MvPolynomial (Fin r) K ⧸ P))
      rw [trdeg_eq_zero (R := MvPolynomial (Fin r) K ⧸ P)
        (A := FractionRing (MvPolynomial (Fin r) K ⧸ P)), add_zero] at h0
      exact h0
    have hlt : Algebra.trdeg K (MvPolynomial (Fin r) K ⧸ P) < Cardinal.aleph0 :=
      trdeg_lt_aleph0_of_finiteType
    rw [htr] at hlt ⊢
    have hle1 : ringKrullDim (MvPolynomial (Fin r) K ⧸ P) ≤
        ringKrullDim (MvPolynomial (Fin r) K ⧸ MvPolynomial.vanishingIdeal K B) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    set t := Cardinal.toNat (Algebra.trdeg K (FractionRing (MvPolynomial (Fin r) K ⧸ P))) with ht
    have htr' : Cardinal.toENat (Algebra.trdeg K (FractionRing (MvPolynomial (Fin r) K ⧸ P))) =
        (t : ℕ∞) := Cardinal.toENat_eq_natCast.mpr (Cardinal.cast_toNat_of_lt_aleph0 hlt).symm
    rw [htr'] at hd
    have h1 : ((t : ℕ∞) : WithBot ℕ∞) + 2 ≤ (r : WithBot ℕ∞) := by
      calc ((t : ℕ∞) : WithBot ℕ∞) + 2 ≤ KLOS.Ji.closureDim (k := K) S + 2 := by
            gcongr
            exact hd.symm.le.trans (hle1.trans hdim)
        _ ≤ r := by rw [← hr]; exact hS
    have h2e : (t : ℕ∞) + 2 ≤ r := WithBot.coe_le_coe.mp (by push_cast; exact h1)
    have h2 : t + 2 ≤ r := ENat.coe_le_coe.mp (by push_cast; exact h2e)
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt]
    simpa using (by exact_mod_cast h2 : ((t : ℕ) : Cardinal) + 2 ≤ (r : Cardinal))

end KLOS.Lsim.Dense

end
