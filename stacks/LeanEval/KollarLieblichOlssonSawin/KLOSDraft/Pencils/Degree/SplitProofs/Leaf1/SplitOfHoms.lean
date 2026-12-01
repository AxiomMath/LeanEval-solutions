module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Splitting from many algebra maps to the residue field

Concluding step of leaf 1. A finite étale algebra `B` over a domain `A` admitting at least
`rank` distinct `A`-algebra maps to `A/m` for a maximal ideal `m` is split. The core is a
linear-algebra lemma: `n` distinct `k`-algebra maps from an `n`-dimensional `k`-algebra to `k` give
a bijection `Q → kⁿ`. Also `liftK` turns an `A`-algebra map `B → A/m` into an `A/m`-algebra map
`B/mB → A/m`.

## Main results
* `KLOS.Split.L1.liftK` : the induced `A/m`-algebra map `B/mB → A/m`.
* `KLOS.Split.L1.bijective_of_distinct` : distinct algebra maps to `k` out of an `n`-dimensional algebra
  give a bijection.
* `KLOS.Split.L1.isSplitAlg_of_card_homs` : enough distinct homomorphisms to `A/m` imply `IsSplitAlg`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Split.L1

theorem rankAtStalk_bot {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] [FaithfulSMul A B] [IsDomain B] :
    Module.rankAtStalk B (⊥ : PrimeSpectrum A) = Module.finrank A B := by
  unfold Module.rankAtStalk
  have h1 : (⊥ : PrimeSpectrum A).asIdeal.primeCompl ≤ nonZeroDivisors A := by
    simp [Ideal.primeCompl_bot]
  have := IsLocalizedModule.finrank_eq (R := A) (M := B)
    (N := LocalizedModule (⊥ : PrimeSpectrum A).asIdeal.primeCompl B)
    (⊥ : PrimeSpectrum A).asIdeal.primeCompl (LocalizedModule.mkLinearMap _ B) h1
  rw [← this]
  exact IsLocalization.finrank_eq (R := A) (S := Localization.AtPrime (⊥ : PrimeSpectrum A).asIdeal) _ h1

theorem finrank_quot {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] [FaithfulSMul A B] [IsDomain B]
    (m : Ideal A) [m.IsMaximal] :
    Module.finrank (A ⧸ m) (B ⧸ m.map (algebraMap A B)) = Module.finrank A B := by
  have h1 := Ideal.finrank_fiber_eq_rankAtStalk (R := A) (M := B) m
  have h2 := Module.rankAtStalk_eq_of_le_of_finite_of_flat' (R := A) B
    (p := (⊥ : Ideal A)) (q := m) bot_le
  have h3 : Module.rankAtStalk B (⊥ : PrimeSpectrum A) = Module.finrank A B := rankAtStalk_bot
  have h4 : Module.finrank m.ResidueField (m.Fiber B) = Module.finrank A B := by
    rw [h1, ← h2]; exact h3
  rw [← h4]
  let e : (A ⧸ m) ≃+* m.ResidueField :=
    RingEquiv.ofBijective (algebraMap (A ⧸ m) m.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField m)
  let j : (B ⧸ m.map (algebraMap A B)) ≃+* m.Fiber B :=
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B m).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B (A ⧸ m)).toRingEquiv).trans
      (Algebra.TensorProduct.congr (AlgEquiv.ofRingEquiv (R := A) (f := e)
        (fun a => (IsScalarTower.algebraMap_apply A (A ⧸ m) m.ResidueField a).symm)) AlgEquiv.refl).toRingEquiv
  refine Algebra.finrank_eq_of_equiv_equiv e j ?_
  ext a
  simp [j, e]
  rw [IsScalarTower.algebraMap_apply A B (B ⧸ m.map (algebraMap A B)) a,
    AlgEquiv.commutes]
  simp [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
  rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']


section Fibre

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (m : Ideal A) [m.IsMaximal]

/-- An `A`-algebra map `B → A/m` induces a `A/m`-algebra map `B/mB → A/m`. -/
def liftK (f : B →ₐ[A] (A ⧸ m)) : (B ⧸ m.map (algebraMap A B)) →ₐ[A ⧸ m] (A ⧸ m) :=
  { toRingHom := (Ideal.Quotient.liftₐ (m.map (algebraMap A B)) f (by
      intro x hx
      have : m.map (algebraMap A B) ≤ RingHom.ker f.toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [AlgHom.commutes]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
      exact this hx)).toRingHom
    commutes' := by
      intro c
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      have : algebraMap (A ⧸ m) (B ⧸ m.map (algebraMap A B)) (Ideal.Quotient.mk m a)
          = algebraMap A (B ⧸ m.map (algebraMap A B)) a := rfl
      simp [this] }

theorem liftK_mk (f : B →ₐ[A] (A ⧸ m)) (b : B) :
    liftK m f (Ideal.Quotient.mk _ b) = f b := rfl

end Fibre


/-- Core linear algebra: `n` distinct `k`-algebra maps `Q → k` from an `n`-dimensional
`k`-algebra give a bijection `Q → k^n`. -/
theorem bijective_of_distinct {k Q : Type*} [Field k] [CommRing Q] [Algebra k Q]
    [FiniteDimensional k Q] (n : ℕ) (g : Fin n → (Q →ₐ[k] k)) (hg : Function.Injective g)
    (hn : Module.finrank k Q = n) :
    Function.Bijective (Pi.algHom k (fun _ : Fin n => k) g : Q →ₐ[k] (Fin n → k)) := by
  by_cases h0 : n = 0
  · subst h0
    have : Subsingleton Q := Module.finrank_zero_iff.mp hn
    exact ⟨fun x y _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI : NeZero n := ⟨h0⟩
  have hli : LinearIndependent k (fun i => (g i).toLinearMap) := by
    have := (linearIndependent_toLinearMap k Q k).comp g hg
    exact this
  have hcard : Fintype.card (Fin n) = Module.finrank k (Module.Dual k Q) := by
    rw [Subspace.dual_finrank_eq, hn]; simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hinj : Function.Injective (Pi.algHom k (fun _ : Fin n => k) g : Q →ₐ[k] (Fin n → k)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← Module.forall_dual_apply_eq_zero_iff k x]
    have key : Module.Dual.eval k Q x = 0 := by
      refine b.ext fun i => ?_
      have hbi : b i = (g i).toLinearMap := by
        simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [hbi]
      have := congrFun hx i
      simpa using this
    intro φ
    have := congrArg (fun L => L φ) key
    simpa using this
  refine ⟨hinj, ?_⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (Pi.algHom k (fun _ : Fin n => k) g : Q →ₐ[k] (Fin n → k)).toLinearMap) (by simp [hn])).mp hinj
  exact this


/-- A finite étale `A`-algebra `B` (domains) with at least `rank` distinct `A`-algebra maps to the
residue field `A/m` splits completely over `m`. -/
theorem isSplitAlg_of_card_homs {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B] [FaithfulSMul A B]
    (m : Ideal A) [m.IsMaximal]
    (h : Module.finrank A B ≤ Nat.card (B →ₐ[A] (A ⧸ m))) :
    IsSplitAlg (algebraMap A B) m (Module.finrank A B) := by
  haveI : Module.Flat A B := inferInstance
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hfr : Module.finrank (A ⧸ m) (B ⧸ m.map (algebraMap A B)) = Module.finrank A B :=
    finrank_quot m
  set n := Module.finrank A B with hn
  obtain ⟨f, hf⟩ : ∃ f : Fin n → (B →ₐ[A] (A ⧸ m)), Function.Injective f := by
    by_cases hfin : Finite (B →ₐ[A] (A ⧸ m))
    · haveI := Fintype.ofFinite (B →ₐ[A] (A ⧸ m))
      rw [Nat.card_eq_fintype_card] at h
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n)
        (β := B →ₐ[A] (A ⧸ m)) (by simpa using h)
      exact ⟨e, e.injective⟩
    · rw [not_finite_iff_infinite] at hfin
      rw [Nat.card_eq_zero_of_infinite] at h
      have : n = 0 := Nat.le_zero.mp h
      rw [this]
      exact ⟨finZeroElim, fun i => i.elim0⟩
  haveI : IsScalarTower A (A ⧸ m) (B ⧸ m.map (algebraMap A B)) :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : FiniteDimensional (A ⧸ m) (B ⧸ m.map (algebraMap A B)) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ m) _
  have hg : Function.Injective (fun i => liftK m (f i)) := by
    intro i j hij
    apply hf
    ext b
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk _ b)
    simpa [liftK_mk] using this
  have hbij := bijective_of_distinct (k := A ⧸ m) n (fun i => liftK m (f i)) hg hfr
  unfold IsSplitAlg
  have e : (algebraMap A B).toAlgebra = ‹Algebra A B› := Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [e]
  exact ⟨(AlgEquiv.ofBijective _ hbij).restrictScalars A⟩

end KLOS.Split.L1
end
