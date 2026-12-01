module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Integral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.CurveFamilyAlgSetup

set_option maxSynthPendingDepth 3

/-!
# `B[T']` is algebraic and of finite type over `k[T]`

Let `B` be a finitely generated `k`-domain with `trdeg_k Frac B = 1`, `ψ : k[T_1..T_n] → B[T']`
injective, `n ≥ 1`.  Then, with `k[T]` acting on `B[T']` through `ψ`, `B[T']` is a domain, finitely
generated and algebraic over `k[T]`, with `k[T]` acting faithfully: the images `ψ(T_i)` are `n`
algebraically independent elements of `B[T']`, which has transcendence degree `1 + (n − 1) = n`.
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace KLOS.Link.SLE.Gen

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {n : ℕ}

/-- The `k[T]`-algebra structure on `B[T']` through `ψ`. -/
abbrev psiAlgebra (j : Fin n) (b₀ : B) (b : Fin n → B) :
    Algebra (MvPolynomial (Fin n) k) (MvPolynomial (OtherIdx j) B) :=
  (psi (k := k) j b₀ b).toRingHom.toAlgebra

theorem trdeg_base_eq_one [IsDomain B] (htr : Algebra.trdeg k (FractionRing B) = 1) :
    Algebra.trdeg k B = 1 := by
  haveI : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective k B).mpr (algebraMap k B).injective
  haveI : FaithfulSMul B (FractionRing B) :=
    (faithfulSMul_iff_algebraMap_injective B _).mpr (IsFractionRing.injective B (FractionRing B))
  haveI : Algebra.IsAlgebraic B (FractionRing B) :=
    (IsFractionRing.isAlgebraic_iff' B B (FractionRing B)).mp inferInstance
  have h := lift_trdeg_add_eq k B (FractionRing B)
  rw [trdeg_eq_zero (R := B) (A := FractionRing B)] at h
  simpa [htr] using h

theorem trdeg_mvPolynomial_other [IsDomain B] [Algebra.FiniteType k B]
    (htr : Algebra.trdeg k (FractionRing B) = 1) (j : Fin n) :
    Algebra.trdeg k (MvPolynomial (OtherIdx j) B) = n := by
  haveI : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective k B).mpr (algebraMap k B).injective
  haveI : FaithfulSMul B (MvPolynomial (OtherIdx j) B) :=
    (faithfulSMul_iff_algebraMap_injective B _).mpr (MvPolynomial.C_injective _ _)
  have h := lift_trdeg_add_eq k B (MvPolynomial (OtherIdx j) B)
  rw [trdeg_base_eq_one htr, MvPolynomial.trdeg_of_isDomain] at h
  have hc : Cardinal.mk (OtherIdx j) = ((n - 1 : ℕ) : Cardinal) := by
    rw [Cardinal.mk_fintype]
    simp [OtherIdx, Fintype.card_subtype_compl]
  simp only [Cardinal.lift_id, hc, Cardinal.lift_one, Cardinal.lift_natCast] at h
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact j.elim0)
  rw [← h]
  have : ((1 + (n - 1) : ℕ) : Cardinal) = n := by congr 1; omega
  rw [← this]; push_cast; rfl

theorem psi_isAlgebraic [IsDomain B] [Algebra.FiniteType k B]
    (htr : Algebra.trdeg k (FractionRing B) = 1) (j : Fin n) (b₀ : B) (b : Fin n → B)
    (hinj : Function.Injective (psi (k := k) j b₀ b)) :
    letI := psiAlgebra (k := k) j b₀ b
    Algebra.IsAlgebraic (MvPolynomial (Fin n) k) (MvPolynomial (OtherIdx j) B) := by
  letI := psiAlgebra (k := k) j b₀ b
  let x : Fin n → MvPolynomial (OtherIdx j) B := fun i => psi (k := k) j b₀ b (X i)
  have hxa : (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (OtherIdx j) B) =
      psi (k := k) j b₀ b := by
    apply MvPolynomial.algHom_ext; intro i; simp [x]
  have hx : AlgebraicIndependent k x := by
    show Function.Injective (MvPolynomial.aeval x)
    rw [hxa]; exact hinj
  have hA := trdeg_mvPolynomial_other (k := k) htr j
  haveI : FaithfulSMul k B := (faithfulSMul_iff_algebraMap_injective k B).mpr (algebraMap k B).injective
  have hle : Cardinal.lift.{0, u} (Algebra.trdeg k (MvPolynomial (OtherIdx j) B)) ≤
      Cardinal.lift.{u, 0} (Cardinal.mk (Fin n)) := by
    rw [hA, Cardinal.mk_fin]; simp
  have hTB : IsTranscendenceBasis k x := hx.isTranscendenceBasis_of_lift_trdeg_le_of_finite hle
  have hadj : Algebra.adjoin k (Set.range x) = (MvPolynomial.aeval x).range :=
    Algebra.adjoin_range_eq_range_aeval k x
  haveI := hTB.isAlgebraic
  let f : MvPolynomial (Fin n) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (MvPolynomial.aeval x).codRestrict _ (fun r => by rw [hadj]; exact ⟨r, rfl⟩)
  refine Algebra.IsAlgebraic.of_ringHom_of_comp_eq
    (S := Algebra.adjoin k (Set.range x)) (B := MvPolynomial (OtherIdx j) B)
    f (RingHom.id (MvPolynomial (OtherIdx j) B)) ?_ Function.injective_id ?_
  · intro s
    have hs : ((s : Algebra.adjoin k (Set.range x)) : MvPolynomial (OtherIdx j) B) ∈ (MvPolynomial.aeval x : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (OtherIdx j) B).range := by rw [← hadj]; exact s.2
    obtain ⟨r, hr⟩ := hs
    exact ⟨r, Subtype.ext hr⟩
  · refine RingHom.ext fun r => ?_
    show (MvPolynomial.aeval x) r = psi (k := k) j b₀ b r
    rw [hxa]

theorem psi_finiteType [Algebra.FiniteType k B] (j : Fin n) (b₀ : B) (b : Fin n → B) :
    letI := psiAlgebra (k := k) j b₀ b
    Algebra.FiniteType (MvPolynomial (Fin n) k) (MvPolynomial (OtherIdx j) B) := by
  letI := psiAlgebra (k := k) j b₀ b
  haveI : IsScalarTower k (MvPolynomial (Fin n) k) (MvPolynomial (OtherIdx j) B) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((psi (k := k) j b₀ b).commutes c).symm)
  haveI : Algebra.FiniteType B (MvPolynomial (OtherIdx j) B) := inferInstance
  haveI : Algebra.FiniteType k (MvPolynomial (OtherIdx j) B) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact Algebra.FiniteType.of_restrictScalars_finiteType k _ _

end KLOS.Link.SLE.Gen

end
