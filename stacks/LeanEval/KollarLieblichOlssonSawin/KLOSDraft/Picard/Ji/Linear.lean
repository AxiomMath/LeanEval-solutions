module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ChangeOfBasis

set_option maxSynthPendingDepth 3

/-!
# Ji, step S3: linear algebra of dense sets of hyperplane sections

* `KLOS.Ji.isDenseSet_of_forall_subspace` (L2): density in `V` from density inside a family of
  subspaces whose union is dense.
* `KLOS.Ji.isDenseSet_iUnion_ker` (L1): for a dense set `D` of linear forms on a space `V₀` of
  dimension `≥ 2`, the union of the hyperplanes `ker b`, `b ∈ D`, is dense in `V₀`.
-/

@[expose] public noncomputable section

namespace KLOS.Ji

open MvPolynomial

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **L2.** If `S ∩ V₀` is dense in `V₀` for every `V₀` in a family `G` whose union is dense in
`V`, then `S` is dense in `V`. -/
theorem isDenseSet_of_forall_subspace (G : Set (Submodule k V))
    (hG : IsDenseSet (k := k) (⋃ V₀ ∈ G, (V₀ : Set V))) (S : Set V)
    (hS : ∀ V₀ ∈ G, IsDenseSet (k := k) {v : V₀ | (v : V) ∈ S}) : IsDenseSet (k := k) S := by
  intro n b Q hQ
  obtain ⟨v, hv, hvQ⟩ := hG n b Q hQ
  obtain ⟨V₀, hV₀, hvV₀⟩ := Set.mem_iUnion₂.1 hv
  haveI : Module.Finite k V := Module.Finite.of_basis b
  haveI : Module.Finite k V₀ := inferInstance
  let b₀ := Module.finBasis k V₀
  classical
  let F : (Fin (Module.finrank k V₀) → k) →ₗ[k] (Fin n → k) :=
    b.equivFun.toLinearMap ∘ₗ V₀.subtype ∘ₗ b₀.equivFun.symm.toLinearMap
  have hF : ∀ w : V₀, F (b₀.equivFun w) = b.equivFun (w : V) := fun w => by
    simp [F]
  have hQ₀ : Lsim.substLin F Q ≠ 0 := by
    intro h0
    have := congrArg (eval (b₀.equivFun ⟨v, hvV₀⟩)) h0
    rw [Lsim.eval_substLin, hF] at this
    exact hvQ (by simpa using this)
  obtain ⟨s, hs, hsQ⟩ := hS V₀ hV₀ _ b₀ _ hQ₀
  refine ⟨s, hs, ?_⟩
  rw [Lsim.eval_substLin] at hsQ
  have h := hF s
  simp only [Module.Basis.equivFun_apply] at h
  have e : (fun i => b.repr (s : V) i) = F (fun i => b₀.repr s i) := h.symm
  rw [e]
  exact hsQ

section L1

variable {n : ℕ}

/-- The linear form `c ↦ ∑ c_j v_j` as a polynomial. -/
def linPoly (v : Fin n → k) : MvPolynomial (Fin n) k := ∑ j, C (v j) * X j

theorem eval_linPoly (v c : Fin n → k) : eval c (linPoly v) = ∑ j, c j * v j := by
  simp [linPoly, mul_comm]

/-- `t ↦ Q (x₀ - t w)` as a one-variable polynomial. -/
def linePoly (Q : MvPolynomial (Fin n) k) (x₀ w : Fin n → k) : Polynomial k :=
  aeval (fun j => Polynomial.C (x₀ j) - Polynomial.C (w j) * Polynomial.X) Q

theorem eval_linePoly (Q : MvPolynomial (Fin n) k) (x₀ w : Fin n → k) (t : k) :
    (linePoly Q x₀ w).eval t = eval (x₀ - t • w) Q := by
  let φ : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
    aeval (fun j => Polynomial.C (x₀ j) - Polynomial.C (w j) * Polynomial.X)
  have : (Polynomial.evalRingHom t).comp φ.toRingHom = eval (x₀ - t • w) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [φ]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, aeval_X,
        Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X, eval_X, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact RingHom.congr_fun this Q

/-- The homogenised polynomial in the coordinates `c` of a linear form. -/
def ratioPoly (Q : MvPolynomial (Fin n) k) (x₀ w : Fin n → k) : MvPolynomial (Fin n) k :=
  (∑ i ∈ Finset.range ((linePoly Q x₀ w).natDegree + 1),
    C ((linePoly Q x₀ w).coeff i) * linPoly x₀ ^ i * linPoly w ^ ((linePoly Q x₀ w).natDegree - i)) *
    linPoly w

theorem eval_ratioPoly (Q : MvPolynomial (Fin n) k) (x₀ w c : Fin n → k)
    (he : ∑ j, c j * w j ≠ 0) :
    eval c (ratioPoly Q x₀ w) =
      (∑ j, c j * w j) ^ ((linePoly Q x₀ w).natDegree + 1) *
        eval (x₀ - ((∑ j, c j * x₀ j) / ∑ j, c j * w j) • w) Q := by
  set p := linePoly Q x₀ w
  set a := ∑ j, c j * x₀ j
  set e := ∑ j, c j * w j
  have h1 : eval c (ratioPoly Q x₀ w) =
      (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * a ^ i * e ^ (p.natDegree - i)) * e := by
    simp [ratioPoly, eval_linPoly, a, e, p]
  clear_value a e
  rw [h1, ← eval_linePoly, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [div_pow, pow_succ, ← pow_sub_mul_pow e hi']
  field_simp
  ring

theorem ratioPoly_ne_zero (Q : MvPolynomial (Fin n) k) (x₀ : Fin n → k) (hx : eval x₀ Q ≠ 0)
    (i0 i1 : Fin n) (h01 : i1 ≠ i0) (hx0 : x₀ i0 ≠ 0) :
    ratioPoly Q x₀ (Pi.single i1 1) ≠ 0 := by
  classical
  intro h0
  set c : Fin n → k := Pi.single i1 1 - (x₀ i1 / x₀ i0) • Pi.single i0 1 with hc
  have he : ∑ j, c j * (Pi.single i1 1 : Fin n → k) j = 1 := by
    simp [hc, Pi.single_apply, h01]
  have ha : ∑ j, c j * x₀ j = 0 := by
    simp [hc, Pi.single_apply, sub_mul, Finset.sum_sub_distrib, h01.symm]
    field_simp
    ring
  have := eval_ratioPoly Q x₀ (Pi.single i1 1) c (by rw [he]; exact one_ne_zero)
  rw [h0, he, ha] at this
  simp at this
  exact hx this.symm

end L1

/-- **L1.** For a dense set `D` of linear forms on a space `V` of dimension `≥ 2` over an infinite
field, the union of the hyperplanes `ker φ`, `φ ∈ D`, is dense in `V`. -/
theorem isDenseSet_iUnion_ker [Infinite k] [FiniteDimensional k V] (h2 : 2 ≤ Module.finrank k V)
    (D : Set (Module.Dual k V)) (hD : IsDenseSet (k := k) D) :
    IsDenseSet (k := k) (⋃ φ ∈ D, (LinearMap.ker φ : Set V)) := by
  intro n b Q hQ
  have hn : n = Module.finrank k V := by simp [Module.finrank_eq_card_basis b]
  have hn2 : 2 ≤ n := hn ▸ h2
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin n → k, eval x (Q * X i0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero hQ (X_ne_zero i0) (MvPolynomial.funext fun x => by simpa using hcon x)
  rw [eval_mul, eval_X] at hx₀
  have hQx : eval x₀ Q ≠ 0 := left_ne_zero_of_mul hx₀
  have hx0 : x₀ i0 ≠ 0 := right_ne_zero_of_mul hx₀
  let w : Fin n → k := Pi.single i1 1
  obtain ⟨φ, hφD, hP⟩ := hD n b.dualBasis (ratioPoly Q x₀ w)
    (ratioPoly_ne_zero Q x₀ hQx i0 i1 h01 hx0)
  set c : Fin n → k := fun i => b.dualBasis.repr φ i with hc
  have hcφ : ∀ j, c j = φ (b j) := fun j => by simp [hc]
  have hP' := hP
  have he : ∑ j, c j * w j ≠ 0 := by
    intro h0
    apply hP
    simp [ratioPoly, eval_linPoly, h0]
  rw [eval_ratioPoly Q x₀ w c he] at hP'
  have hQs := right_ne_zero_of_mul hP'
  set a := ∑ j, c j * x₀ j
  set e := ∑ j, c j * w j
  refine ⟨b.equivFun.symm (x₀ - (a / e) • w), Set.mem_iUnion₂.2 ⟨φ, hφD, ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, ← hcφ, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
    have : ∑ j, (x₀ j - a / e * w j) * c j = a - a / e * e := by
      simp only [sub_mul, Finset.sum_sub_distrib, a, e, mul_comm (c _), Finset.mul_sum, mul_assoc]
    rw [this]; field_simp; ring
  · have : (fun i => b.repr (b.equivFun.symm (x₀ - (a / e) • w)) i) = x₀ - (a / e) • w := by
      have h := b.equivFun.apply_symm_apply (x₀ - (a / e) • w)
      rw [Module.Basis.equivFun_apply] at h
      exact h
    rw [this]; exact hQs

end KLOS.Ji

end
