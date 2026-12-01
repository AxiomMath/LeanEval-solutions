module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.Density

set_option maxSynthPendingDepth 3

/-!
# Linear algebra for `exists_hilbert_member`
-/

@[expose] public noncomputable section

open KLOS.Bertini

namespace KLOS.Link.Lift.HP

/-- **Cofinitely many members along every line.**  `P` a scale-invariant property which holds for
general members of `U = W + k a₀`.  Then some `a₀ + w₀`, `w₀ ∈ W`, satisfies: for every `b ∈ W`, `P` holds
for all but finitely many members `a₀ + w₀ + c b` of the line.
(Proof: `F` the polynomial with `F ≠ 0 → P`.  `P'(v) := ∃ c ≠ 0, F(coords(c v)) ≠ 0` is scale invariant and
general (`F` itself) and `P' → P`; `exists_affine_translate` gives `w₀` with `P'(a₀ + w₀)`; for fixed `b`
the function `λ ↦ F(coords(c(a₀+w₀) + λ c b))` is a polynomial in `λ`, nonzero at `0`, so has finitely many
roots.) -/
theorem exists_line_cofinite {k : Type*} [Field k] [Infinite k] {A : Type*} [AddCommGroup A]
    [Module k A] (U W : Submodule k A) [FiniteDimensional k U] (a₀ : A)
    (hspan : U = W ⊔ Submodule.span k {a₀}) (P : A → Prop)
    (hP : IsGeneral (k := k) (V := U) (fun v => P v))
    (hscale : ∀ (c : k), c ≠ 0 → ∀ v : A, P v → P (c • v)) :
    ∃ w₀ ∈ W, ∀ b ∈ W, {c : k | ¬ P (a₀ + w₀ + c • b)}.Finite := by
  classical
  obtain ⟨F, hF0, hF⟩ := hP
  let P' : A → Prop := fun v => ∃ h : v ∈ U, ∃ c : k, c ≠ 0 ∧
    MvPolynomial.eval (coords (c • (⟨v, h⟩ : U))) F ≠ 0
  have hP'gen : IsGeneral (k := k) (V := U) (fun v => P' v) :=
    ⟨F, hF0, fun s hs => ⟨s.2, 1, one_ne_zero, by simpa using hs⟩⟩
  have hP'scale : ∀ (c : k), c ≠ 0 → ∀ v : A, P' v → P' (c • v) := by
    rintro c hc v ⟨h, c', hc', hne⟩
    refine ⟨U.smul_mem c h, c' * c⁻¹, mul_ne_zero hc' (inv_ne_zero hc), ?_⟩
    convert hne using 3
    ext
    simp [smul_smul, hc]
  obtain ⟨w₀, hw₀, hw⟩ := exists_affine_translate U W a₀ hspan P' hP'gen hP'scale
  refine ⟨w₀, hw₀, fun b hb => ?_⟩
  obtain ⟨hU, c, hc, hne⟩ := hw
  have hbU : b ∈ U := hspan ▸ Submodule.mem_sup_left hb
  let u : U := ⟨a₀ + w₀, hU⟩
  let b' : U := ⟨b, hbU⟩
  have hfin := KLOS.Bertini.Red.finite_poly_zeros_on_line (k := k) (V := U) F (c • u) (c • b') 0
    (by simpa [u] using hne)
  refine hfin.subset fun t ht => ?_
  simp only [Set.mem_setOf_eq] at ht ⊢
  by_contra hz
  apply ht
  have e : c • u + t • c • b' = c • (u + t • b') := by
    simp [smul_add, smul_comm t c]
  rw [e] at hz
  have h1 := hF _ hz
  have h2 : P (c • (a₀ + w₀ + t • b)) := by simpa [u, b', smul_add] using h1
  have := hscale c⁻¹ (inv_ne_zero hc) _ h2
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- A finite family of proper subspaces does not cover a subspace over an infinite field. -/
theorem exists_not_mem_finite_union {k : Type*} [Field k] [Infinite k] {A : Type*} [AddCommGroup A]
    [Module k A] (W : Submodule k A) {ι : Type*} (s : Finset ι) (K : ι → Submodule k A)
    (hK : ∀ i ∈ s, ¬ W ≤ K i) : ∃ b ∈ W, ∀ i ∈ s, b ∉ K i := by
  classical
  let K' : s → Submodule k W := fun i => (K i).comap W.subtype
  have hne : ∀ i, K' i ≠ ⊤ := by
    intro i h
    apply hK i.1 i.2
    intro x hx
    have : (⟨x, hx⟩ : W) ∈ K' i := by rw [h]; trivial
    exact this
  have h := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (Finset.univ : Finset s) K' hne (by
    rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _)
  obtain ⟨q, -, hq⟩ := Set.exists_of_ssubset h
  refine ⟨q, q.2, fun i hi hqi => hq ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, hqi⟩

end KLOS.Link.Lift.HP

end
