module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LReg.Geom
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Stalk
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesCotangentCut

set_option maxSynthPendingDepth 3

/-!
# Local regular sequence at a point of `A ∩ V` (book 8.9.6)

Setting as in `Local.lean`: `X` integral proper of dimension `d + 1`, `M_j` invertible with
sections `t_j`, `⋂ Z(t_j) = A = closure {a}` a curve in the regular locus, `h` of coheight one with
`A ⊄ closure {h}`, and `x ∈ A ∩ closure {h}`.  In `R = 𝒪_{X,x}` (regular local of dimension `d+1`,
hence Cohen–Macaulay and a UFD, `IsRegularLocalRing.uniqueFactorizationMonoid`):

* the stalk of the ideal sheaf of `V = closure {h}` at `x` is a height-one prime, hence principal `(g)`;
* the stalk of `commonZero M t` is `(τ_1, …, τ_d)`, each `(τ_j)` the stalk of `Z(t_j)`
  (`Stacks.Chow.exists_stalk_zeroScheme_eq_span`);
* `(g, τ_1, …, τ_d)` generates an `𝔪`-primary ideal (the point `x` is isolated in `A ∩ V`, since
  `A` is an irreducible curve not contained in `V`) and has `d + 1 = dim R` elements, so it is a
  system of parameters of the Cohen–Macaulay local ring `R`, hence a regular sequence; any
  permutation of it is a regular sequence (local ring, elements in `𝔪`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem exists_regular_sequence_at (hX : NPVar X k f) (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
    (t : ∀ j, Γ(M j, ⊤)) (a : X) (ha : height a = 1)
    (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a})
    (hreg : ∀ x ∈ closure {a}, IsRegPt x) (h : X) (hh : coheight h = 1)
    (hpr : ¬ closure {a} ⊆ closure {h}) (x : X) (hxa : x ∈ closure {a}) (hxh : x ∈ closure {h}) :
    ∃ (g : X.presheaf.stalk x) (τ : List (X.presheaf.stalk x)), τ.length = d ∧
      IdealSheafData.stalk (Stacks.Chow.integralComponentAt h) x = Ideal.span {g} ∧
      IdealSheafData.stalk (commonZero M t) x = Ideal.ofList τ ∧
      RingTheory.Sequence.IsRegular (X.presheaf.stalk x) (τ ++ [g]) := by
  obtain ⟨h0, hdim⟩ := height_eq_zero_of_mem_inter f d hdX a ha h hpr x hxa hxh
  haveI : IsRegularLocalRing (X.presheaf.stalk x) := hreg x hxa
  obtain ⟨p, hp, hpI⟩ := exists_prime_stalk_integralComponentAt h x hxh
  haveI : p.asIdeal.IsPrime := p.2
  have hht : p.asIdeal.height = 1 := by
    have := Stacks.Chow.coheight_fromSpecStalk_eq_height x p
    rw [hp, hh] at this
    exact this.symm
  haveI := IsRegularLocalRing.uniqueFactorizationMonoid (X.presheaf.stalk x)
  obtain ⟨g, hg⟩ : p.asIdeal.IsPrincipal :=
    UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hht
  have hgp : p.asIdeal = Ideal.span {g} := by
    rw [← Ideal.submodule_span_eq]; exact hg
  have hc : ∀ j, ∃ c : Fin 1 → X.presheaf.stalk x,
      IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) x =
        Ideal.span (Set.range c) := fun j => by
    haveI := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_one_of_isInvertible (M j)
    exact Stacks.Chow.SectionZeroScheme.exists_stalk_eq_span (M j) 1 (t j) x
  choose c hc using hc
  let τ : List (X.presheaf.stalk x) := List.ofFn fun j => c j 0
  have hτ : IdealSheafData.stalk (commonZero M t) x = Ideal.ofList τ := by
    unfold commonZero
    rw [AlgebraicGeometry.IdealSheafData.stalk_iSup]
    simp only [hc]
    rw [← Ideal.span_iUnion]
    congr 1
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, τ, List.mem_ofFn, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, l, rfl⟩
      exact ⟨i, by rw [Subsingleton.elim l 0]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, 0, rfl⟩
  refine ⟨g, τ, by simp [τ], hpI.trans hgp, hτ, ?_⟩
  have hle_cz : ∀ j, IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) x ≤
      IdealSheafData.stalk (commonZero M t) x := fun j => by
    unfold commonZero
    rw [AlgebraicGeometry.IdealSheafData.stalk_iSup]
    exact le_iSup (fun j => IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) x) j
  have hrad : (Ideal.ofList (τ ++ [g])).radical = IsLocalRing.maximalIdeal _ := by
    rw [Ideal.ofList_append, Ideal.ofList_singleton, ← hτ, ← hgp, ← hpI]
    apply radical_eq_maximalIdeal_of_forall_prime
    · intro P hP hle
      let q : PrimeSpectrum (X.presheaf.stalk x) := ⟨P, hP⟩
      have hya : X.fromSpecStalk x q ∈ closure {a} := by
        rw [← hset]
        refine Set.mem_iInter.2 fun j => ?_
        exact (Stacks.Chow.le_iff_fromSpecStalk_mem_support
          (Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) x q).1
          (le_trans (hle_cz j) (le_trans le_sup_left hle))
      have hyh : X.fromSpecStalk x q ∈ closure {h} := by
        rw [← Stacks.Chow.coe_support_integralComponentAt]
        exact (Stacks.Chow.le_iff_fromSpecStalk_mem_support _ x q).1 (le_trans le_sup_right hle)
      have hne : X.fromSpecStalk x q ≠ a := by
        intro he
        rw [he] at hyh
        exact hpr (closure_minimal (Set.singleton_subset_iff.2 hyh) isClosed_closure)
      have hyx := eq_of_specializes_of_mem_closure a ha x (X.fromSpecStalk x q) h0
        (Stacks.Chow.specializes_fromSpecStalk x q) hya hne
      have hq : q = IsLocalRing.closedPoint (X.presheaf.stalk x) :=
        (X.fromSpecStalk x).isEmbedding.injective (by rw [hyx, Scheme.fromSpecStalk_closedPoint])
      exact congrArg PrimeSpectrum.asIdeal hq
    · refine sup_le ?_ ?_
      · unfold commonZero
        rw [AlgebraicGeometry.IdealSheafData.stalk_iSup]
        refine iSup_le fun j => ?_
        have hx : x ∈ zeroSupp (M j) (t j) := Set.mem_iInter.1 (hset ▸ hxa) j
        exact (Stacks.Chow.le_iff_fromSpecStalk_mem_support
          (Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) x
          (IsLocalRing.closedPoint (X.presheaf.stalk x))).2 (by simpa using hx)
      · rw [hpI]
        exact IsLocalRing.le_maximalIdeal p.2.ne_top
  exact isRegular_of_radical_ofList_eq _ (by simpa [τ] using hdim.symm) hrad

end KLOS.CoreProof

end
