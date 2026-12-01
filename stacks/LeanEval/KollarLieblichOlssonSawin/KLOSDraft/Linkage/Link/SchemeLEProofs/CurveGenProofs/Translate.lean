module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# General members of `W ⊕ k a₀` restrict to a nonzero polynomial on the translate `a₀ + W`

If `P` is scale invariant and holds for general members of `V = W + k a₀`, then there is a nonzero
polynomial `G` in the coordinates of a basis of `W` such that `P (a₀ + w)` holds whenever
`G(coords w) ≠ 0`.
-/

@[expose] public noncomputable section

open MvPolynomial Module

namespace KLOS.Link.SLE.Gen

open KLOS.Bertini

theorem exists_poly_of_isGeneral_translate {k E ι : Type*} [Field k] [Infinite k]
    [AddCommGroup E] [Module k E] [Fintype ι] [DecidableEq ι] (W : Submodule k E) (a₀ : E)
    [FiniteDimensional k ↥(W ⊔ Submodule.span k {a₀})] (b : Basis ι k W) (P : E → Prop)
    (hP : IsGeneral (k := k) (V := ↥(W ⊔ Submodule.span k {a₀})) (fun v => P v))
    (hsc : ∀ c : k, c ≠ 0 → ∀ v, P v → P (c • v)) :
    ∃ G : MvPolynomial ι k, G ≠ 0 ∧
      ∀ a : ι → k, eval a G ≠ 0 → P (a₀ + ∑ i, a i • (b i : E)) := by
  classical
  obtain ⟨F, hF, hFP⟩ := hP
  let V := ↥(W ⊔ Submodule.span k {a₀})
  let d := Module.finrank k V
  let a₀' : V := ⟨a₀, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  let b' : ι → V := fun i => ⟨(b i : E), Submodule.mem_sup_left (b i).2⟩
  let α : Fin d → k := fun j => coords a₀' j
  let β : ι → Fin d → k := fun i j => coords (b' i) j
  let e : Fin d → Polynomial (MvPolynomial ι k) := fun j =>
    Polynomial.X * Polynomial.C (MvPolynomial.C (α j) + ∑ i, MvPolynomial.C (β i j) * MvPolynomial.X i)
  let Q : Polynomial (MvPolynomial ι k) := MvPolynomial.aeval e F
  -- evaluation of `Q`
  have hevalQ : ∀ (a : ι → k) (t : k),
      Polynomial.eval t (Q.map (MvPolynomial.eval a)) =
        eval (fun j => t * (α j + ∑ i, a i * β i j)) F := by
    intro a t
    let φ : Polynomial (MvPolynomial ι k) →ₐ[k] k :=
      Polynomial.aevalTower (MvPolynomial.aeval a : MvPolynomial ι k →ₐ[k] k) t
    have h1 : Polynomial.eval t (Q.map (MvPolynomial.eval a)) = φ Q := by
      have : (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (MvPolynomial.eval a)) = φ.toRingHom := by
        apply Polynomial.ringHom_ext
        · intro r; simp [φ]
        · simp [φ]
      have := congrArg (fun g => g Q) this
      simpa using this
    rw [h1]
    have h2 : φ (MvPolynomial.aeval e F) = MvPolynomial.aeval (fun j => φ (e j)) F := by
      have := congrArg (fun g => g F) (MvPolynomial.comp_aeval (R := k) (σ := Fin d) e φ)
      simpa using this
    change φ (MvPolynomial.aeval e F) = _
    rw [h2]
    have h3 : (fun j => φ (e j)) = fun j => t * (α j + ∑ i, a i * β i j) := by
      funext j; simp [φ, e, mul_comm]
    rw [h3]
    rfl
  -- coordinates
  have hcoords : ∀ (a : ι → k) (t : k),
      coords (t • (a₀' + ∑ i, a i • b' i)) = fun j => t * (α j + ∑ i, a i * β i j) := by
    intro a t; funext j
    simp only [coords, α, β, map_smul, map_add, map_sum, Finsupp.smul_apply, Finsupp.add_apply,
      Finsupp.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
  have hcoe : ∀ (a : ι → k) (t : k),
      ((t • (a₀' + ∑ i, a i • b' i) : V) : E) = t • (a₀ + ∑ i, a i • (b i : E)) := by
    intro a t
    rw [SetLike.val_smul, AddMemClass.coe_add, AddSubmonoidClass.coe_finset_sum]
    simp only [SetLike.val_smul, a₀', b']
    rfl
  -- a point of `{F ≠ 0}` lying on a line through the translate
  have hcoord_surj : ∀ x : Fin d → k, ∃ v : V, coords v = x := by
    intro x
    refine ⟨(Module.finBasis k V).repr.symm (Finsupp.equivFunOnFinite.symm x), ?_⟩
    funext j
    simp [coords]
  have key : ∃ v : V, eval (coords v) F ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ ∃ w ∈ W, (v : E) = c • a₀ + w := by
    by_cases ha : a₀ ∈ W
    · have hex : ∃ x : Fin d → k, eval x F ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hF (MvPolynomial.funext (fun x => by simpa using hcon x))
      obtain ⟨x, hx⟩ := hex
      obtain ⟨v, rfl⟩ := hcoord_surj x
      refine ⟨v, hx, 1, one_ne_zero, (v : E) - a₀, ?_, by simp⟩
      have hv : (v : E) ∈ W := by
        have hle : W ⊔ Submodule.span k {a₀} ≤ W :=
          sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
        exact hle v.2
      exact W.sub_mem hv ha
    · have hnot : a₀' ∉ W.comap (Submodule.subtype (W ⊔ Submodule.span k {a₀})) := ha
      obtain ⟨g, hg0, hgW⟩ := Submodule.exists_le_ker_of_notMem hnot
      let L : MvPolynomial (Fin d) k :=
        ∑ j, MvPolynomial.C (g ((Module.finBasis k V) j)) * MvPolynomial.X j
      have hL : ∀ s : V, eval (coords s) L = g s := by
        intro s
        simp only [L, map_sum, map_mul, eval_C, eval_X, coords]
        have h := congrArg g ((Module.finBasis k V).sum_repr s)
        simp only [map_sum, map_smul, smul_eq_mul] at h
        rw [← h]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hL0 : L ≠ 0 := by
        intro h0
        have := hL a₀'
        rw [h0] at this
        simp at this
        exact hg0 this.symm
      have hex : ∃ x : Fin d → k, eval x (F * L) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact mul_ne_zero hF hL0 (MvPolynomial.funext (fun x => by simpa using hcon x))
      obtain ⟨x, hx⟩ := hex
      obtain ⟨v, rfl⟩ := hcoord_surj x
      rw [map_mul] at hx
      have hFv := left_ne_zero_of_mul hx
      have hLv := right_ne_zero_of_mul hx
      rw [hL] at hLv
      obtain ⟨w, hw, u, hu, hvu⟩ := Submodule.mem_sup.mp v.2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      refine ⟨v, hFv, c, ?_, w, hw, by rw [← hvu, add_comm]⟩
      rintro rfl
      apply hLv
      have hwv : (⟨w, Submodule.mem_sup_left hw⟩ : V) ∈ W.comap (Submodule.subtype _) := hw
      have h1 : v = ⟨w, Submodule.mem_sup_left hw⟩ := by
        apply Subtype.ext; simp [← hvu]
      rw [h1]
      exact hgW hwv
  obtain ⟨v, hFv, c, hc, w, hw, hvw⟩ := key
  have hex : ∃ (a : ι → k) (t : k), t ≠ 0 ∧
      eval (fun j => t * (α j + ∑ i, a i * β i j)) F ≠ 0 := by
    refine ⟨fun i => c⁻¹ * b.repr ⟨w, hw⟩ i, c, hc, ?_⟩
    rw [← hcoords]
    have : c • (a₀' + ∑ i, (c⁻¹ * b.repr ⟨w, hw⟩ i) • b' i) = v := by
      apply Subtype.ext
      have hw' : w = ∑ i, (b.repr ⟨w, hw⟩ i) • (b i : E) := by
        have h2 := congrArg (fun z : W => (z : E)) (b.sum_repr ⟨w, hw⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
        exact h2.symm
      rw [hcoe, hvw]
      conv_rhs => rw [hw']
      rw [smul_add, Finset.smul_sum]
      refine congrArg (c • a₀ + ·) (Finset.sum_congr rfl (fun i _ => ?_))
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [this]; exact hFv
  have hQ : Q ≠ 0 := by
    intro h0
    obtain ⟨a, t, -, ht⟩ := hex
    apply ht
    rw [← hevalQ, h0]; simp
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hQ, fun a ha => ?_⟩
  have hq : Q.map (MvPolynomial.eval a) ≠ 0 := by
    intro h0
    apply ha
    have := congrArg (fun p => Polynomial.coeff p Q.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have : ∃ t, Polynomial.eval t (Polynomial.X * Q.map (MvPolynomial.eval a)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : Polynomial.X * Q.map (MvPolynomial.eval a) = 0 :=
      Polynomial.funext (fun t => by simpa using hcon t)
    exact hq ((mul_eq_zero.mp h0).resolve_left Polynomial.X_ne_zero)
  obtain ⟨t, ht⟩ := this
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at ht
  have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
  have hFt := right_ne_zero_of_mul ht
  rw [hevalQ, ← hcoords] at hFt
  have hPs := hFP _ hFt
  have hPs' : P (t • (a₀ + ∑ i, a i • (b i : E))) := by
    rw [← hcoe]; exact hPs
  have := hsc t⁻¹ (inv_ne_zero ht0) _ hPs'
  simpa [smul_smul, inv_mul_cancel₀ ht0] using this

end KLOS.Link.SLE.Gen

end
