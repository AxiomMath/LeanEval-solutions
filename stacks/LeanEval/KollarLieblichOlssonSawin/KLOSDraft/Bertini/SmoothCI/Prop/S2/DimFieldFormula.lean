module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.DepthGenDefs
public import StacksFrontier.RingTheory.DimensionFormulaMinimalPrimes
public import StacksFrontier.RingTheory.Catenary.LocalCriterion
public import StacksFrontier.RingTheory.Catenary.Universes

set_option maxSynthPendingDepth 3

/-!
# Height additivity for finite type algebras over a field

For `A` a domain of finite type over a field `k` and primes `P ≤ Q` of `A`:
`ht Q = ht P + ht (Q/P)`.  Proof: apply the dimension formula (Stacks 02IJ, equality case,
`k` universally catenary) to `A` at `P`, `Q` and to `A/P` at the image of `Q`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

universe u v

/-- Transcendence degree of the residue field extension of a prime of a `k`-algebra, as `ℕ`. -/
abbrev resTrdeg (k : Type u) {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
    (Q : Ideal A) [Q.IsPrime] : ℕ :=
  Ideal.underResidueTrdeg k Q

theorem dimFormula_field (k : Type u) {A : Type v} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A) [Q.IsPrime] :
    Q.height + (resTrdeg k Q : ℕ∞) = Cardinal.toNat (Algebra.trdeg k A) := by
  have hinj : Function.Injective (algebraMap k A) := (algebraMap k A).injective
  have hcat : IsUniversallyCatenary k :=
    Ring.isUniversallyCatenary_iff_isUniversallyCatenary.mp (Ring.IsUniversallyCatenary.of_field k)
  have := height_add_trdeg_residue_eq hinj hcat (Ideal.under k Q) Q
  have h0 : (Ideal.under k Q).height = 0 := by
    have : Ideal.under k Q = ⊥ := Ideal.eq_bot_of_prime _
    rw [this]; simp
  rw [h0, zero_add] at this
  exact this

theorem resTrdeg_quotient (k : Type u) {A : Type v} [Field k] [CommRing A] [Algebra k A]
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (Q' : Ideal (A ⧸ P)) [Q'.IsPrime]
    (hQ : Ideal.comap (Ideal.Quotient.mk P) Q' = Q) :
    resTrdeg k Q' = resTrdeg k Q := by
  subst hQ
  letI : Algebra k (A ⧸ P) := Ideal.Quotient.algebra k
  haveI : IsScalarTower k A (A ⧸ P) := inferInstance
  have hcomp : (Ideal.Quotient.mk P).comp (algebraMap k A) = algebraMap k (A ⧸ P) := rfl
  have hp : Ideal.under k (Ideal.comap (Ideal.Quotient.mk P) Q') = Ideal.under k Q' := by
    rw [Ideal.under, Ideal.under, Ideal.comap_comap, hcomp]
  haveI : (Ideal.comap (Ideal.Quotient.mk P) Q').LiesOver (Ideal.under k Q') := ⟨hp.symm⟩
  have := resfield_trdeg_comap_eq (A := k) (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    hcomp (Ideal.under k Q') Q'
  unfold resTrdeg Ideal.underResidueTrdeg
  have h2 := congrArg Cardinal.toNat this
  exact h2.symm.trans (Ideal.toNat_trdeg_residue_congr (Ideal.under k Q')
    (Ideal.under k (Ideal.comap (Ideal.Quotient.mk P) Q')) _ _ hp.symm rfl)

theorem height_eq_add_height_map_field (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (h : P ≤ Q) :
    Q.height = P.height + (Q.map (Ideal.Quotient.mk P)).height := by
  haveI : (Q.map (Ideal.Quotient.mk P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
  letI : Algebra k (A ⧸ P) := Ideal.Quotient.algebra k
  haveI : IsScalarTower k A (A ⧸ P) := inferInstance
  haveI : Algebra.FiniteType k (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
  haveI : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  have e1 := dimFormula_field k Q
  have e2 := dimFormula_field k P
  have e3 := dimFormula_field k (Q.map (Ideal.Quotient.mk P))
  have e4 := dimFormula_field k (⊥ : Ideal (A ⧸ P))
  have t1 : resTrdeg k (Q.map (Ideal.Quotient.mk P)) = resTrdeg k Q :=
    resTrdeg_quotient k P Q _ (Ideal.comap_map_mk h)
  have t2 : resTrdeg k (⊥ : Ideal (A ⧸ P)) = resTrdeg k P :=
    resTrdeg_quotient k P P _ (by simp [← RingHom.ker_eq_comap_bot])
  have h0 : (⊥ : Ideal (A ⧸ P)).height = 0 := by simp
  rw [h0, zero_add, t2] at e4
  rw [t1, ← e4] at e3
  rw [← e2] at e1
  rw [← e3, ← add_assoc] at e1
  exact (WithTop.add_right_cancel (ENat.coe_ne_top _) e1)

/-- Height additivity for a chain `m ≤ P ≤ Q` of primes in a finite type `k`-algebra:
`ht (Q/m) = ht (P/m) + ht (Q/P)`. -/
theorem height_map_eq_add_height_map_field (k : Type u) {T : Type v} [Field k] [CommRing T]
    [Algebra k T] [Algebra.FiniteType k T] (m P Q : Ideal T) [m.IsPrime] [P.IsPrime] [Q.IsPrime]
    (hmP : m ≤ P) (hPQ : P ≤ Q) :
    (Q.map (Ideal.Quotient.mk m)).height =
      (P.map (Ideal.Quotient.mk m)).height + (Q.map (Ideal.Quotient.mk P)).height := by
  haveI : (Q.map (Ideal.Quotient.mk m)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime (hmP.trans hPQ)
  haveI : (P.map (Ideal.Quotient.mk m)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hmP
  haveI : (Q.map (Ideal.Quotient.mk P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPQ
  letI : Algebra k (T ⧸ m) := Ideal.Quotient.algebra k
  letI : Algebra k (T ⧸ P) := Ideal.Quotient.algebra k
  haveI : Algebra.FiniteType k (T ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType k (T ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
  haveI : IsDomain (T ⧸ m) := Ideal.Quotient.isDomain m
  haveI : IsDomain (T ⧸ P) := Ideal.Quotient.isDomain P
  have a1 := dimFormula_field k (Q.map (Ideal.Quotient.mk m))
  have a2 := dimFormula_field k (P.map (Ideal.Quotient.mk m))
  have a3 := dimFormula_field k (Q.map (Ideal.Quotient.mk P))
  have a4 := dimFormula_field k (⊥ : Ideal (T ⧸ P))
  have tQm : resTrdeg k (Q.map (Ideal.Quotient.mk m)) = resTrdeg k Q :=
    resTrdeg_quotient k m Q _ (Ideal.comap_map_mk (hmP.trans hPQ))
  have tPm : resTrdeg k (P.map (Ideal.Quotient.mk m)) = resTrdeg k P :=
    resTrdeg_quotient k m P _ (Ideal.comap_map_mk hmP)
  have tQP : resTrdeg k (Q.map (Ideal.Quotient.mk P)) = resTrdeg k Q :=
    resTrdeg_quotient k P Q _ (Ideal.comap_map_mk hPQ)
  have tb : resTrdeg k (⊥ : Ideal (T ⧸ P)) = resTrdeg k P :=
    resTrdeg_quotient k P P _ (by simp [← RingHom.ker_eq_comap_bot])
  have h0 : (⊥ : Ideal (T ⧸ P)).height = 0 := by simp
  rw [h0, zero_add, tb] at a4
  rw [tQP, ← a4] at a3
  rw [tPm] at a2
  rw [tQm, ← a2, ← a3, ← add_assoc] at a1
  exact WithTop.add_right_cancel (ENat.coe_ne_top _) a1

end KLOS.Bertini.SmoothCI.S2

end
