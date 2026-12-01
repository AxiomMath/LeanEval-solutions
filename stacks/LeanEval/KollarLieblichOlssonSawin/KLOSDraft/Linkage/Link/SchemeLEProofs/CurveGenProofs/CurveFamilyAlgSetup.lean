module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

set_option maxSynthPendingDepth 3

/-!
# The ring `B[T']` and the map `ψ : k[T] → B[T']` of the generic hyperplane section

For a `k`-algebra `B`, `b₀ ∈ B`, `b : Fin n → B` and an index `j` with `b j = 1`, let `A = B[T_i : i ≠ j]`
and `ψ : k[T_1,…,T_n] → A` send `T_i ↦ T_i` (`i ≠ j`) and `T_j ↦ −(b₀ + Σ_{i≠j} b_i T_i)`.
For `a ∈ kⁿ` put `ζ_a = b₀ + Σ aᵢ bᵢ ∈ B`.  We prove

* `B/(ζ_a) ≃+* A/ψ(𝔪_a)A`, where `𝔪_a = ker (eval a)`;
* `ψ` is injective as soon as no `ζ_a` with `h(a) ≠ 0` is a unit for any nonzero `h`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.Link.SLE.Gen

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {n : ℕ}

/-- The index set of the variables other than `j`. -/
abbrev OtherIdx (j : Fin n) : Type := {i : Fin n // i ≠ j}

/-- `b₀ + Σ_{l ≠ j} b_l T_l ∈ B[T']`. -/
def zetaPoly (j : Fin n) (b₀ : B) (b : Fin n → B) : MvPolynomial (OtherIdx j) B :=
  C b₀ + ∑ l : OtherIdx j, C (b l) * X l

/-- `ψ : k[T] → B[T']`, `T_i ↦ T_i` for `i ≠ j`, `T_j ↦ −zetaPoly`. -/
def psi (j : Fin n) (b₀ : B) (b : Fin n → B) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (OtherIdx j) B :=
  MvPolynomial.aeval fun i => if h : i = j then -(zetaPoly j b₀ b) else X ⟨i, h⟩

/-- Evaluation of `B[T']` at the point `a'` of `kⁿ⁻¹` induced by `a`. -/
def etaEval (j : Fin n) (a : Fin n → k) : MvPolynomial (OtherIdx j) B →ₐ[B] B :=
  MvPolynomial.aeval fun l => algebraMap k B (a l.1)

/-- The element `ζ_a = b₀ + Σ aᵢ bᵢ`. -/
def zetaElt (b₀ : B) (b : Fin n → B) (a : Fin n → k) : B := b₀ + ∑ i, a i • b i

theorem psi_X_ne (j : Fin n) (b₀ : B) (b : Fin n → B) (l : OtherIdx j) :
    psi (k := k) j b₀ b (X l.1) = X l := by
  simp [psi, l.2]

theorem psi_X_self (j : Fin n) (b₀ : B) (b : Fin n → B) :
    psi (k := k) j b₀ b (X j) = -(zetaPoly j b₀ b) := by
  simp [psi]

theorem etaEval_zetaPoly (j : Fin n) (b₀ : B) (b : Fin n → B) (a : Fin n → k) :
    etaEval j a (zetaPoly j b₀ b) = b₀ + ∑ l : OtherIdx j, a l.1 • b l.1 := by
  simp only [zetaPoly, etaEval, map_add, aeval_C, map_sum, map_mul, aeval_X,
    Algebra.algebraMap_self_apply]
  congr 1
  exact Finset.sum_congr rfl (fun l _ => by rw [Algebra.smul_def, mul_comm])

theorem zetaElt_eq (j : Fin n) (b₀ : B) (b : Fin n → B) (hj : b j = 1) (a : Fin n → k) :
    zetaElt b₀ b a = a j • (1 : B) + etaEval j a (zetaPoly j b₀ b) := by
  rw [etaEval_zetaPoly, zetaElt]
  have : ∑ i, a i • b i = a j • b j + ∑ l : OtherIdx j, a l.1 • b l.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase j) (p := fun x => x ≠ j)
      (fun x => by simp) (fun i => a i • b i)
  rw [this, hj]; abel

/-- `η_a ∘ ψ ≡ eval a` modulo `ζ_a`. -/
theorem etaEval_psi_mod (j : Fin n) (b₀ : B) (b : Fin n → B) (hj : b j = 1) (a : Fin n → k)
    (h : MvPolynomial (Fin n) k) :
    Ideal.Quotient.mk (Ideal.span {zetaElt b₀ b a}) (etaEval j a (psi (k := k) j b₀ b h)) =
      Ideal.Quotient.mk (Ideal.span {zetaElt b₀ b a}) (algebraMap k B (eval a h)) := by
  have hζ : Ideal.Quotient.mk (Ideal.span {zetaElt b₀ b a}) (zetaElt b₀ b a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let I := Ideal.span {zetaElt b₀ b a}
  let f1 : MvPolynomial (Fin n) k →ₐ[k] B ⧸ I :=
    ((Ideal.Quotient.mkₐ k I).comp ((etaEval (k := k) (B := B) j a).restrictScalars k)).comp
      (psi (k := k) j b₀ b)
  let f2 : MvPolynomial (Fin n) k →ₐ[k] B ⧸ I :=
    ((Ideal.Quotient.mkₐ k I).comp (Algebra.ofId k B)).comp (MvPolynomial.aeval a)
  have : f1 = f2 := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [f1, f2, AlgHom.comp_apply, psi_X_self, map_neg, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      have h1 : Ideal.Quotient.mk I (a i • (1 : B) + etaEval i a (zetaPoly i b₀ b)) = 0 := by
        rw [← zetaElt_eq i b₀ b hj a]; exact hζ
      rw [map_add] at h1
      have h2 : Algebra.ofId k B (a i) = a i • (1 : B) := Algebra.algebraMap_eq_smul_one _
      change -(Ideal.Quotient.mk I) (etaEval i a (zetaPoly i b₀ b)) = (Ideal.Quotient.mk I) (algebraMap k B (a i))
      rw [Algebra.algebraMap_eq_smul_one]
      exact neg_eq_of_add_eq_zero_left h1
    · simp only [f1, f2, AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [psi_X_ne j b₀ b ⟨i, hij⟩]
      simp [etaEval]
  have := congrArg (fun F => F h) this
  simpa [f1, f2] using this

/-- `ψ` is injective as soon as no nonvanishing-polynomial family `ζ_a` consists of units. -/
theorem psi_injective (j : Fin n) (b₀ : B) (b : Fin n → B) (hj : b j = 1)
    (hnu : ∀ h : MvPolynomial (Fin n) k, h ≠ 0 →
      ∃ a : Fin n → k, eval a h ≠ 0 ∧ ¬ IsUnit (zetaElt b₀ b a)) :
    Function.Injective (psi (k := k) j b₀ b) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  by_contra h0
  obtain ⟨a, ha, hnun⟩ := hnu h h0
  have key := etaEval_psi_mod j b₀ b hj a h
  rw [hh, map_zero, map_zero] at key
  have hmem : algebraMap k B (eval a h) ∈ Ideal.span {zetaElt b₀ b a} :=
    Ideal.Quotient.eq_zero_iff_mem.mp key.symm
  have hu : IsUnit (algebraMap k B (eval a h)) := (IsUnit.mk0 _ ha).map _
  apply hnun
  have : Ideal.span {zetaElt b₀ b a} = ⊤ := (Ideal.eq_top_iff_one _).mpr
    (by obtain ⟨u, hu'⟩ := hu.exists_right_inv
        have := Ideal.mul_mem_right u _ hmem
        rwa [hu'] at this)
  exact Ideal.span_singleton_eq_top.mp this

/-- The ideal `ψ(𝔪_a)·B[T']`, `𝔪_a = ker (eval a)`. -/
def fibreIdeal (j : Fin n) (b₀ : B) (b : Fin n → B) (a : Fin n → k) :
    Ideal (MvPolynomial (OtherIdx j) B) :=
  Ideal.map ((psi (k := k) j b₀ b : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (OtherIdx j) B) :
    MvPolynomial (Fin n) k →+* MvPolynomial (OtherIdx j) B) (RingHom.ker (eval a))

theorem X_sub_C_mem_fibreIdeal (j : Fin n) (b₀ : B) (b : Fin n → B) (a : Fin n → k)
    (l : OtherIdx j) : (X l - C (algebraMap k B (a l.1)) : MvPolynomial (OtherIdx j) B) ∈
      fibreIdeal j b₀ b a := by
  have hmem : (X l.1 - C (a l.1) : MvPolynomial (Fin n) k) ∈ RingHom.ker (eval a) := by
    simp [RingHom.mem_ker]
  have := Ideal.mem_map_of_mem ((psi (k := k) j b₀ b : MvPolynomial (Fin n) k →ₐ[k]
    MvPolynomial (OtherIdx j) B) : MvPolynomial (Fin n) k →+* MvPolynomial (OtherIdx j) B) hmem
  have e : (X l - C (algebraMap k B (a l.1)) : MvPolynomial (OtherIdx j) B) =
      (psi (k := k) j b₀ b) (X l.1 - C (a l.1)) := by
    simp [psi_X_ne]
  rw [e]
  exact this

theorem sub_C_etaEval_mem (j : Fin n) (b₀ : B) (b : Fin n → B) (a : Fin n → k)
    (P : MvPolynomial (OtherIdx j) B) :
    P - C (etaEval j a P) ∈ fibreIdeal j b₀ b a := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p l hp =>
    have h2 := X_sub_C_mem_fibreIdeal (k := k) j b₀ b a l
    have := Ideal.add_mem _ (Ideal.mul_mem_right (X l) _ hp)
      (Ideal.mul_mem_left _ (C (etaEval j a p)) h2)
    convert this using 1
    simp only [map_mul, etaEval, aeval_X]
    ring

/-- **The fibre of `ψ` over `a` is `B/(ζ_a)`.** -/
theorem exists_ringEquiv_fibre (j : Fin n) (b₀ : B) (b : Fin n → B) (hj : b j = 1)
    (a : Fin n → k) :
    Nonempty ((B ⧸ Ideal.span {zetaElt b₀ b a}) ≃+*
      (MvPolynomial (OtherIdx j) B ⧸ fibreIdeal (k := k) j b₀ b a)) := by
  let I := fibreIdeal (k := k) j b₀ b a
  let J := Ideal.span {zetaElt b₀ b a}
  -- `α : B → A/I`
  have hα : ∀ x ∈ J, ((Ideal.Quotient.mk I).comp (C : B →+* MvPolynomial (OtherIdx j) B)) x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp only [RingHom.comp_apply, map_mul]
    have : (C (zetaElt b₀ b a) : MvPolynomial (OtherIdx j) B) ∈ I := by
      have h1 := X_sub_C_mem_fibreIdeal (k := k) j b₀ b a
      have hjm : (X j - C (a j) : MvPolynomial (Fin n) k) ∈ RingHom.ker (eval a) := by
        simp [RingHom.mem_ker]
      have h2 := Ideal.mem_map_of_mem ((psi (k := k) j b₀ b : MvPolynomial (Fin n) k →ₐ[k]
        MvPolynomial (OtherIdx j) B) : MvPolynomial (Fin n) k →+* MvPolynomial (OtherIdx j) B) hjm
      have e : (C (zetaElt b₀ b a) : MvPolynomial (OtherIdx j) B) =
          -(psi (k := k) j b₀ b) (X j - C (a j)) - ∑ l : OtherIdx j, C (b l.1) * (X l - C (algebraMap k B (a l.1))) := by
        rw [zetaElt_eq j b₀ b hj a, etaEval_zetaPoly]
        simp only [map_sub, map_neg, psi_X_self, zetaPoly, mul_sub, Finset.sum_sub_distrib, map_add, map_sum,
          map_mul, MvPolynomial.algHom_C]
        have h1 : (algebraMap k (MvPolynomial (OtherIdx j) B)) (a j) = C (a j • (1 : B)) := by
          simp [MvPolynomial.algebraMap_eq, Algebra.smul_def]
        have h2 : ∀ x : OtherIdx j, (C (a x.1 • b x.1) : MvPolynomial (OtherIdx j) B) =
            C (b x.1) * C (algebraMap k B (a x.1)) := by
          intro x; rw [Algebra.smul_def, mul_comm, map_mul]
        simp only [h1, h2]; ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.neg_mem_iff _ |>.mpr h2)
        (Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_left _ _ (h1 l)))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr this, mul_zero]
  let α : B ⧸ J →+* MvPolynomial (OtherIdx j) B ⧸ I :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk I).comp C) hα
  let β0 : MvPolynomial (OtherIdx j) B →+* B ⧸ J :=
    (Ideal.Quotient.mk J).comp
      ((etaEval (k := k) (B := B) j a : MvPolynomial (OtherIdx j) B →ₐ[B] B) : _ →+* B)
  have hβ : ∀ x ∈ I, β0 x = 0 := by
    intro x hx
    have hle : I ≤ RingHom.ker β0 := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro h hh
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have := etaEval_psi_mod j b₀ b hj a h
      have hh' : eval a h = 0 := hh
      rw [hh', map_zero, map_zero] at this
      exact this
    exact hle hx
  let β : MvPolynomial (OtherIdx j) B ⧸ I →+* B ⧸ J := Ideal.Quotient.lift I β0 hβ
  refine ⟨RingEquiv.ofRingHom α β ?_ ?_⟩
  · apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun P => ?_
    show α (β (Ideal.Quotient.mk I P)) = Ideal.Quotient.mk I P
    have h1 : β (Ideal.Quotient.mk I P) = Ideal.Quotient.mk J (etaEval j a P) :=
      Ideal.Quotient.lift_mk _ _ _
    rw [h1]
    have h2 : α (Ideal.Quotient.mk J (etaEval j a P)) = Ideal.Quotient.mk I (C (etaEval j a P)) :=
      Ideal.Quotient.lift_mk _ _ _
    rw [h2]
    exact (Ideal.Quotient.eq.mpr (sub_C_etaEval_mem j b₀ b a P)).symm
  · apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun x => ?_
    show β (α (Ideal.Quotient.mk J x)) = Ideal.Quotient.mk J x
    have h1 : α (Ideal.Quotient.mk J x) = Ideal.Quotient.mk I (C x) :=
      Ideal.Quotient.lift_mk _ _ _
    rw [h1]
    have h2 : β (Ideal.Quotient.mk I (C x)) = Ideal.Quotient.mk J (etaEval j a (C x)) :=
      Ideal.Quotient.lift_mk _ _ _
    rw [h2]
    simp [etaEval]

end KLOS.Link.SLE.Gen

end
