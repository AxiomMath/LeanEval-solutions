module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji, Bertini-type irreducibility for linear systems (Ji §2.4: Thm 2.8, Lemma 2.13, Cor 2.15)

Lena Ji, *The Noether–Lefschetz theorem in arbitrary characteristic*, arXiv 2107.12962.

* `bertini_irreducible_not_pencil` (Ji Thm 2.8 = FOV 3.4.10): a linear system not composed with a
  pencil and with base locus of codimension `≥ 2` has an irreducible general member.  This is
  `KLOS.Bertini.bertini_irreducible` (book 10.1.15) after translating "codimension of the base
  locus `≥ 2`" into `IsMobile`.
* `reducible_members_codim_two` (Ji Lemma 2.13 for `r = 1`, Cor 2.15 for `r ≤ n - 1`): the
  reducible complete intersections of `r` members of `|L₀^d|` lie in a closed subset of codimension
  `≥ 2` of the parameter space.  We state "closed subset of codimension `≥ 2`" in the equivalent
  elementary form: for a *general pair* of `r`-tuples `(s, t)` every combination `a s + b t`,
  `(a, b) ≠ 0` (a general line of the parameter space) has irreducible complete intersection.
* `irreducible_fibre_over_divisor` (consequence for `q : X' → ℙᵐ`, used for Ji Lemma 3.3): for a
  general `(m+1)`-tuple `σ` of sections of `L₀^d` the preimage of every prime divisor of `ℙᵐ` under
  the graph closure `q` is irreducible.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section Reducible

variable {L₀ : X.Modules} [IsInvertibleModule X L₀]

/-- **Ji Lemma 2.13 (`r = 1`) and Cor 2.15 (`r ≤ n - 1`)**, `k` algebraically closed, for `X` normal projective of
dimension `n ≥ 2`, `L₀` very ample, `d ≥ 2` (and `d ≥ 3` if `(X, L₀) = (ℙ², 𝒪(1))`, i.e.
`n = 2` and `h⁰(L₀) = 3`).  Let `W = Γ(X, L₀^d)`.  The `r`-tuples `s ∈ Wʳ` whose complete
intersection `Z(s₁, …, s_r)` is reducible lie in a closed subset of codimension `≥ 2` of `Wʳ`;
equivalently (elementary form, `k` infinite): for a *general pair* `(s, t)` of `r`-tuples (a general
line of `Wʳ`) every member `a s + b t`, `(a, b) ≠ (0, 0)`, of the line has irreducible complete
intersection.  Ji's proof: conormal variety / dual variety, Enriques–Severi–Zariski,
Grothendieck's connectedness theorem (SGA 2 XIII 2.1), and `bertini_irreducible_not_pencil` for the
systems of members singular at a point. -/
theorem reducible_members_codim_two_of_isAlgClosed [IsAlgClosed k] (hX : NPVar X k f) [IsProper f] {n : ℕ} (hn : 2 ≤ n)
    (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) {d : ℕ} (hd : 2 ≤ d)
    (hexc : 3 ≤ d ∨ ¬ (n = 2 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3))
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V]
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    IsGeneral (k := k)
      (V := (Fin r → V) × (Fin r → V))
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) →
        IsIrreducible (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
          (sec (a • st.1 i + b • st.2 i)))) := by
  have hset : Setup213 f L₀ n d V := ⟨hX, inferInstance, hn, hdim, hV, hd, hexc⟩
  rcases Nat.lt_or_ge 1 r with hr1 | hr1
  · exact avoided_ci_reducible hset hr1 hrn
  · obtain rfl : r = 1 := le_antisymm hr1 hr
    have h1 := avoided_reducible (k := k) hset
    let e : ((Fin 1 → V) × (Fin 1 → V)) ≃ₗ[k] (V × V) :=
      LinearEquiv.prodCongr (LinearEquiv.funUnique (Fin 1) k _) (LinearEquiv.funUnique (Fin 1) k _)
    refine (IsGeneral.of_linearEquiv e h1).mono fun st hst a b hab => ?_
    have := hst a b hab
    have h0 : (⋂ i : Fin 1, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
        (sec (a • st.1 i + b • st.2 i))) = locus (a • st.1 0 + b • st.2 0) :=
      by ext x; simp [locus, Fin.forall_fin_one]
    rw [h0]
    simpa [e] using this


/-- **Descent of Ji 2.13/2.15 from `k̄` to `k`.**  The statement of
`reducible_members_codim_two` for an arbitrary field `k` (char `0`) follows from
`reducible_members_codim_two_of_isAlgClosed` for the base change `X_K`, `K = AlgebraicClosure k`.
Route: (1) the hypotheses are stable under `⊗_k K`: `NPVar` (`X_K` normal projective geometrically
integral, char `0`; see `npvar_bc` in `KernelExt.lean`), dimension, very ampleness of `L₀`, `h⁰`
(flat base change), `ContainsVeronese`, and the exceptional case; `V_K = K ⊗ V ⊆ Γ(X_K, L_K)`;
(2) **polynomial descent** (pure algebra): if `F ∈ K[x₁..x_N]` is nonzero, write
`F = Σⱼ cⱼ Fⱼ` with `(cⱼ)` `k`-linearly independent and `Fⱼ ∈ k[x]`; for a `k`-point `v`,
`F(v) = 0 ⇒ Fⱼ(v) = 0 ∀ j`, so any nonzero `Fⱼ` is a nonzero polynomial over `k` with
`Fⱼ(v) ≠ 0 ⇒ F(v) ≠ 0`; (3) for a `k`-point `(s, t)` and `(a, b) ∈ k²`, the complete intersection
of `a s + b t` on `X_K` maps onto the one on `X` (`X_K → X` surjective, compatible with zero loci of
pulled-back sections), and the continuous image of an irreducible set is irreducible. -/
theorem reducible_members_codim_two_of_baseChange (hX : NPVar X k f) [IsProper f] {n : ℕ} (hn : 2 ≤ n)
    (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) {d : ℕ} (hd : 2 ≤ d)
    (hexc : 3 ≤ d ∨ ¬ (n = 2 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3))
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V]
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    IsGeneral (k := k)
      (V := (Fin r → V) × (Fin r → V))
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) →
        IsIrreducible (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
          (sec (a • st.1 i + b • st.2 i)))) := by
  obtain ⟨L, _, V', _, hV', φ, hinj, hspan, hdim, -, hloc⟩ :=
    exists_setup213_bc (⟨hX, inferInstance, hn, hdim, hV, hd, hexc⟩ : Setup213 f L₀ n d V)
      (AlgebraicClosure k)
  haveI := hV'.isProper
  have hA := reducible_members_codim_two_of_isAlgClosed (k := AlgebraicClosure k)
    hV'.npvar hV'.two_le hV'.dim_eq
    hV'.two_le_d hV'.exc V' hV'.veronese hr hrn
  refine IsGeneral.of_semilinear (prodPiMap φ r) (prodPiMap_span φ hspan r) ?_ ?_ hA
  · simp [Module.finrank_prod, Module.finrank_pi_fintype, hdim]
  · rintro ⟨s, t⟩ hst a b hab
    have hab' : (algebraMap k (AlgebraicClosure k) a, algebraMap k (AlgebraicClosure k) b) ≠ (0, 0) := by
      intro h
      apply hab
      simp only [Prod.mk.injEq, map_eq_zero] at h ⊢
      exact h
    have := hst _ _ hab'
    refine isIrreducible_of_preimage_baseChange f (AlgebraicClosure k) ?_
    convert this using 1
    rw [Set.preimage_iInter]
    refine Set.iInter_congr fun i => ?_
    have h1 : φ (a • s i + b • t i) = algebraMap k (AlgebraicClosure k) a • φ (s i) +
        algebraMap k (AlgebraicClosure k) b • φ (t i) := by
      simp [map_add, LinearMap.map_smulₛₗ]
    have h2 := hloc (a • s i + b • t i)
    rw [h1] at h2
    exact h2.symm

/-- **Ji Lemma 2.13 (`r = 1`) and Cor 2.15 (`r ≤ n - 1`)**, for `X` normal projective of
dimension `n ≥ 2`, `L₀` very ample, `d ≥ 2` (and `d ≥ 3` if `(X, L₀) = (ℙ², 𝒪(1))`, i.e.
`n = 2` and `h⁰(L₀) = 3`).  Let `W = Γ(X, L₀^d)`.  The `r`-tuples `s ∈ Wʳ` whose complete
intersection `Z(s₁, …, s_r)` is reducible lie in a closed subset of codimension `≥ 2` of `Wʳ`;
equivalently (elementary form, `k` infinite): for a *general pair* `(s, t)` of `r`-tuples (a general
line of `Wʳ`) every member `a s + b t`, `(a, b) ≠ (0, 0)`, of the line has irreducible complete
intersection.  Ji's proof: conormal variety / dual variety, Enriques–Severi–Zariski,
Grothendieck's connectedness theorem (SGA 2 XIII 2.1), and `bertini_irreducible_not_pencil` for the
systems of members singular at a point. -/
theorem reducible_members_codim_two (hX : NPVar X k f) [IsProper f] {n : ℕ} (hn : 2 ≤ n)
    (hdim : topologicalKrullDim X = (n : WithBot ℕ∞)) {d : ℕ} (hd : 2 ≤ d)
    (hexc : 3 ≤ d ∨ ¬ (n = 2 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3))
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V]
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n - 1) :
    IsGeneral (k := k)
      (V := (Fin r → V) × (Fin r → V))
      (fun st => ∀ a b : k, (a, b) ≠ (0, 0) →
        IsIrreducible (⋂ i, KLOS.Bertini.zeroLocus (tensorPowModule X L₀ (d : ℤ))
          (sec (a • st.1 i + b • st.2 i)))) :=
  reducible_members_codim_two_of_baseChange hX hn hdim hd hexc V hV hr hrn

end Reducible

section Fibre

variable {L₀ : X.Modules} [IsInvertibleModule X L₀]

/-- **Irreducibility of preimages of prime divisors** (used for Ji Lemma 3.3 / S1).
`X` normal projective of dimension `m + 1`, `m ≥ 1`, `L₀` very ample, `L = L₀^d` with `d ≥ 2`
(`d ≥ 3` if `(X, L₀) = (ℙ², 𝒪(1))`).  For a *general* `(m+1)`-tuple `σ` of sections of `L`
(equivalently a general linear system `V = ⟨σ⟩` of projective dimension `m`), for every graph
closure `X'` of `σ` (`IsGraphClosure`, `q : X' ⟶ ℙᵐ`) and every prime divisor `Δ = closure {y}`
of `ℙᵐ` (`y` of coheight `1`), the preimage `q⁻¹(Δ)` is irreducible.
Proof sketch: by `reducible_members_codim_two` (`r = m`) the fibres over the codim-one point `y`
are irreducible (so `q⁻¹(y)` is irreducible); components of `q⁻¹(Δ)` not dominating `Δ` lie over
a proper closed subset of `Δ` and have fibre dimension `≥ 2`, impossible for general `σ`
(equidimensionality of `q`, base locus finite in the regular locus). -/
theorem irreducible_fibre_over_divisor (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 1 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) {d : ℕ} (hd : 2 ≤ d)
    (hexc : 3 ≤ d ∨ ¬ (m = 1 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3))
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    IsGeneral (k := k) (V := Fin (m + 1) → V)
      (fun τ => ∀ (X' : Scheme.{u}) (p : X' ⟶ X)
        (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))),
        IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q →
        ∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
          IsIrreducible (q ⁻¹' closure {y})) := by
  have hset : Setup213 f L₀ (m + 1) d V :=
    ⟨hX, inferInstance, by omega, hdim, hV, hd, by simpa using hexc⟩
  refine ((general_graphClosure_fibres hset).and (general_irreducible_fibre hset hm)).mono ?_
  rintro τ ⟨⟨hfin, -, hfib⟩, hirr⟩ X' p q hG y hy
  exact irreducible_preimage_closure hG ((hG.dim_eq hX hfin (by rw [hdim]; exact_mod_cast Nat.le_add_left 1 m)).trans hdim) (hfib X' p q hG)
    hy (hirr X' p q hG y hy)

end Fibre

end KLOS.Ji

end
