module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Polynomial algebra for `zdense_of_pencil`

Pure algebra over an infinite field: restricting a nonzero polynomial to a coordinate slice, and the
pencil `u ↦ P(a + u L t)`.
-/

@[expose] public noncomputable section

namespace KLOS.Lsim.DensePoly

open MvPolynomial

variable {k : Type*} [Field k]

/-- Evaluating the iterated form of `P` at `v` then `x` is evaluating `P` at `Sum.elim x v`. -/
theorem eval_map_sumAlgEquiv {S1 S2 : Type*} (x : S1 → k) (v : S2 → k)
    (P : MvPolynomial (S1 ⊕ S2) k) :
    eval x (MvPolynomial.map (eval v) (sumAlgEquiv k S1 S2 P)) = eval (Sum.elim x v) P := by
  have : ((eval x).comp ((MvPolynomial.map (eval v)).comp
      (sumAlgEquiv k S1 S2).toAlgHom.toRingHom)) = eval (Sum.elim x v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (i | i) <;> simp
  exact congrArg (fun φ => φ P) this

theorem exists_slice [Infinite k] {S1 S2 : Type*} (P : MvPolynomial (S1 ⊕ S2) k) (hP : P ≠ 0)
    (D : Set (S2 → k)) (hD : ∀ Q : MvPolynomial S2 k, Q ≠ 0 → ∃ v ∈ D, eval v Q ≠ 0) :
    ∃ v ∈ D, ∃ x : S1 → k, eval (Sum.elim x v) P ≠ 0 := by
  set P' := sumAlgEquiv k S1 S2 P with hP'
  have hne : P' ≠ 0 := by simpa [hP'] using hP
  obtain ⟨d, hd⟩ : ∃ d, P'.coeff d ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (MvPolynomial.ext _ _ (by simpa using h))
  obtain ⟨v, hvD, hv⟩ := hD _ hd
  refine ⟨v, hvD, ?_⟩
  have h1 : MvPolynomial.map (eval v) P' ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff d) h
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact hv this
  by_contra hcon
  push Not at hcon
  apply h1
  apply MvPolynomial.funext
  intro x
  rw [eval_map_sumAlgEquiv, hcon x]
  simp

/-- The key identity for the pencil. -/
theorem eval_pencil {S1 S' : Type*} [Fintype S'] (P1 : MvPolynomial S1 k) (a : S1 → k)
    (N : S1 → S' → k) (t : S' → k) (u : k) :
    (Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (eval t))
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun i => (Polynomial.C (MvPolynomial.C (a i)) +
          Polynomial.C (∑ j, MvPolynomial.C (N i j) * MvPolynomial.X j) * Polynomial.X :
          Polynomial (MvPolynomial S' k))) P1)
    = eval (fun i => a i + u * ∑ j, N i j * t j) P1 := by
  rw [MvPolynomial.hom_eval₂]
  have : ((Polynomial.evalRingHom u).comp (Polynomial.mapRingHom (eval t))).comp
      (Polynomial.C.comp MvPolynomial.C) = RingHom.id k := by
    ext r; simp
  rw [this]
  show _ = eval₂ (RingHom.id k) _ P1
  congr 1
  funext i
  simp [Polynomial.map_sum, Polynomial.eval_finset_sum, mul_comm]

theorem line_poly [Infinite k] {S1 S' : Type*} [Fintype S'] (P1 : MvPolynomial S1 k) (a : S1 → k)
    (N : S1 → S' → k) (t0 : S' → k) (h0 : eval (fun i => a i + ∑ j, N i j * t0 j) P1 ≠ 0) :
    ∃ R : MvPolynomial S' k, R ≠ 0 ∧ ∀ t, eval t R ≠ 0 →
      {u : k | eval (fun i => a i + u * ∑ j, N i j * t j) P1 = 0}.Finite := by
  set F : Polynomial (MvPolynomial S' k) := MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun i => (Polynomial.C (MvPolynomial.C (a i)) +
          Polynomial.C (∑ j, MvPolynomial.C (N i j) * MvPolynomial.X j) * Polynomial.X :
          Polynomial (MvPolynomial S' k))) P1 with hF
  have key := fun t u => eval_pencil P1 a N t u
  have hF0 : F ≠ 0 := by
    intro h
    apply h0
    have := key t0 1
    rw [← hF, h] at this
    simpa using this.symm
  refine ⟨F.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hF0, fun t ht => ?_⟩
  have hp : F.map (eval t) ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff F.natDegree) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact ht this
  classical
  refine (F.map (eval t)).roots.toFinset.finite_toSet.subset ?_
  intro u hu
  simp only [Set.mem_setOf_eq] at hu
  have := key t u
  rw [← hF] at this
  simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom] at this
  rw [← this] at hu
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using hu

section Pencil

variable {V : Type*} [AddCommGroup V] [Module k V]

theorem repr_sum_smul {n n' : ℕ} (b : Module.Basis (Fin n) k V) (b' : Module.Basis (Fin n') k V)
    (t : Fin n' → k) (i : Fin n) :
    b.repr (∑ j, t j • b' j) i = ∑ j, b.repr (b' j) i * t j := by
  rw [map_sum]
  simp [mul_comm]

theorem repr_equivFun_symm {n : ℕ} (b : Module.Basis (Fin n) k V) (c : Fin n → k) :
    ⇑(b.repr (b.equivFun.symm c)) = c := by
  exact b.equivFun.apply_symm_apply c

/-- Choose a direction `τ` nonvanishing for `Pg` such that the line `σ + u τ` meets the
nonvanishing locus of `P1` in a cofinite set of parameters. -/
theorem exists_direction [Infinite k] {n : ℕ} (n' : Fin 1 → ℕ) (b : Module.Basis (Fin n) k V)
    (b' : ∀ i, Module.Basis (Fin (n' i)) k V) (P1 : MvPolynomial (Fin n) k) (σ : V)
    (hP1 : ∃ y, eval y P1 ≠ 0) (Pg : MvPolynomial (Σ i, Fin (n' i)) k) (hPg : Pg ≠ 0) :
    ∃ τ : Fin 1 → V,
      eval (fun ij : Σ i, Fin (n' i) => (b' ij.1).repr (τ ij.1) ij.2) Pg ≠ 0 ∧
      {u : k | eval (b.repr (σ + u • τ 0)) P1 = 0}.Finite := by
  obtain ⟨y, hy⟩ := hP1
  set a : Fin n → k := ⇑(b.repr σ) with ha
  set N : Fin n → Fin (n' 0) → k := fun i j => b.repr (b' 0 j) i with hN
  set t0 : Fin (n' 0) → k := ⇑((b' 0).repr (b.equivFun.symm (y - a))) with ht0
  have hL : ∀ t : Fin (n' 0) → k,
      (fun i => ∑ j, N i j * t j) = b.repr (∑ j, t j • b' 0 j) := by
    intro t; funext i
    rw [repr_sum_smul]
  have h0 : eval (fun i => a i + ∑ j, N i j * t0 j) P1 ≠ 0 := by
    have : (fun i => ∑ j, N i j * t0 j) = y - a := by
      rw [hL]
      have : ∑ j, t0 j • b' 0 j = b.equivFun.symm (y - a) := by
        rw [ht0]; exact (b' 0).sum_repr _
      rw [this]
      exact repr_equivFun_symm b _
    have e : (fun i => a i + ∑ j, N i j * t0 j) = y := by
      funext i
      have := congrFun this i
      rw [this]; simp
    rwa [e]
  obtain ⟨R, hR, hfin⟩ := line_poly P1 a N t0 h0
  classical
  let φ : Fin (n' 0) → (Σ i, Fin (n' i)) := fun j => ⟨0, j⟩
  have hφ : Function.Injective φ := by
    intro j j' h
    simpa [φ] using h
  have hRs : (MvPolynomial.rename φ R) ≠ 0 :=
    fun h => hR ((MvPolynomial.rename_injective φ hφ) (by simpa using h))
  have hprod : MvPolynomial.rename φ R * Pg ≠ 0 := mul_ne_zero hRs hPg
  obtain ⟨g, hg⟩ : ∃ g, eval g (MvPolynomial.rename φ R * Pg) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod (MvPolynomial.funext (by simpa using h))
  rw [map_mul] at hg
  have hg1 := left_ne_zero_of_mul hg
  have hg2 := right_ne_zero_of_mul hg
  rw [MvPolynomial.eval_rename] at hg1
  refine ⟨fun i => (b' i).equivFun.symm (fun j => g ⟨i, j⟩), ?_, ?_⟩
  · have : (fun ij : Σ i, Fin (n' i) =>
        ((b' ij.1).repr ((b' ij.1).equivFun.symm (fun j => g ⟨ij.1, j⟩))) ij.2) = g := by
      funext ij
      rw [repr_equivFun_symm]
    simpa only [this] using hg2
  · refine (hfin (fun j => g ⟨0, j⟩) hg1).subset ?_
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    have h1 : (fun j => g ⟨0, j⟩) = (b' 0).repr ((b' 0).equivFun.symm (fun j => g ⟨0, j⟩)) := by
      rw [repr_equivFun_symm]
    have key : ⇑(b.repr (σ + u • (b' 0).equivFun.symm (fun j => g ⟨0, j⟩))) =
        fun i => a i + u * ∑ j, N i j * g ⟨0, j⟩ := by
      funext i
      rw [map_add, map_smul]
      have := congrFun (hL (fun j => g ⟨0, j⟩)) i
      have hs : ∑ j, g ⟨0, j⟩ • b' 0 j = (b' 0).equivFun.symm (fun j => g ⟨0, j⟩) := by
        have := (b' 0).sum_repr ((b' 0).equivFun.symm (fun j => g ⟨0, j⟩))
        simp only [repr_equivFun_symm] at this
        exact this
      rw [hs] at this
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, ← this]
    rwa [key] at hu

end Pencil

end KLOS.Lsim.DensePoly

end
