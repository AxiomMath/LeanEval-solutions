module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Embed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.PolyRank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.LisciWiring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.CurveDescentProof

set_option maxSynthPendingDepth 3

/-!
# Residue fields and `k`-points: book 10.2.7–10.2.9, 8.7.8, 8.7.10, 8.7.11 (Query 4)

The topological predicate `Q4` (`Defs.lean`) is equivalent to `ResidueIso`: the reduced `0`-dimensional
subschemes of `X^ns` supported on `Z₁`, `Z₂` are `k`-isomorphic (gap G9 of ch8.md is covered in
`residueEmbeds_of_embedPred`: both `k(p) = k[Z]` and `k(p) = k[W] = k` are treated).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

/-! ### Layer 4d: Weil-restriction input of 10.2.9 -/

/-- **Claim 10.2.7** (linear algebra; difficulty: easy–medium).  `K/k` finite separable with
`k`-basis `b`; `A = ∑ b_j A_j` with `A_j ∈ Mat_{r×n}(k)` runs through `Hom_K(K^n, K^r)`.  There is a
nonzero polynomial `P` in the entries of the `A_j` such that `P(A_j) ≠ 0` implies: for distinct
`k`-embeddings `σ₁ ≠ σ₂ : K → k̄` the `2r × n` matrix with blocks `σ₁(A), σ₂(A)` has rank
`min(2r, n)`, i.e. `codim (ker A_{σ₁} ∩ ker A_{σ₂}) = min(2r, n)`.  (Book proof: reduce to `n = 2r`,
then the determinant is `(σ₂α − σ₁α)^r det A det C` for `A = A`, `B = αC`, `α` primitive.) -/
theorem exists_poly_rank_two_embeddings (K : Type u) [Field K] [Algebra k K] [Module.Finite k K]
    [Algebra.IsSeparable k K] (b : Module.Basis (Fin (Module.finrank k K)) k K) (r n : ℕ) :
    ∃ P : MvPolynomial (Fin (Module.finrank k K) × Fin r × Fin n) k, P ≠ 0 ∧
      ∀ A : Fin (Module.finrank k K) → Matrix (Fin r) (Fin n) k,
        MvPolynomial.eval (fun i => A i.1 i.2.1 i.2.2) P ≠ 0 →
        ∀ σ₁ σ₂ : K →ₐ[k] AlgebraicClosure k, σ₁ ≠ σ₂ →
          (Matrix.of fun (a : Fin 2 × Fin r) (c : Fin n) =>
            (if a.1 = 0 then σ₁ else σ₂) (∑ j, b j * algebraMap k K (A j a.2 c)) :
              Matrix (Fin 2 × Fin r) (Fin n) (AlgebraicClosure k)).rank = min (2 * r) n :=
  Res.exists_poly_rank' b r n

/-- **Lemma 10.2.9** with `r = 1` and characteristic `0` (difficulty: hard; book 10.2.8 =
globalisation of 10.2.7 through Weil restriction `R_{K/k}|M_i|`, then descent of
`∪_σ W₁^σ` from `K_p = k(p)` to `k`).  `X` normal projective of dimension `n ≥ 3`, `p, q` closed
points, `p` nonsingular, with a `k`-embedding `k(p) ↪ k(q)`.  Then there is an irreducible curve `Z ∋ p, q`
with `k[Z] → k(p)` bijective and `Z` regular at (the point `z` over) `p`. -/
theorem exists_curve_through_points {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n)
    (hn : 3 ≤ n) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (hE : ResidueEmbeds f p q) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ topologicalKrullDim Z = 1 ∧ q ∈ Z ∧
      ∃ z : redSub Z, redSubι Z z = p ∧ Function.Bijective ((redSub Z).Γevaluation z).hom ∧
        IsRegularLocalRing ((redSub Z).presheaf.stalk z) := by
  by_cases hpq : p = q
  · subst hpq
    have hφ : Res.resHom f p ≫ 𝟙 (X.residueField p) = Res.resHom f p := Category.comp_id _
    obtain ⟨W, hWc, hWi, hWd, hsec, hpt, hcl, w, hw, hb, hr⟩ :=
      Res.exists_curve_over_residue f hX hdim hn p p hp hq hpns (𝟙 _) hφ
        (Or.inr (by
          have : Res.resPt f p p (𝟙 _) hφ = Res.resSec f p := by
            unfold Res.resPt Res.resSec
            simp
            rfl
          rw [this]))
    exact Res.curve_of_descent p p f (𝟙 _) hφ W hWc hWi hWd hsec hpt hcl w hw hb hr
  · obtain ⟨φ, hφ⟩ := Res.exists_resHom_of_embeds f p q hE
    obtain ⟨W, hWc, hWi, hWd, hsec, hpt, hcl, w, hw, hb, hr⟩ :=
      Res.exists_curve_over_residue f hX hdim hn p q hp hq hpns φ hφ (Or.inl hpq)
    exact Res.curve_of_descent p q f φ hφ W hWc hWi hWd hsec hpt hcl w hw hb hr

/-! ### Layer 4e: general `L`-isci's through a point (Bertini; difficulty: medium–hard) -/

/-- Generic `L`-isci `W` of dimension `r` through a regular point `p` of a curve `Z`, meeting `Z`
only at `p`, transversally (so that `Z ∩ W` is reduced): count `n > 1 + r` and tangent spaces
(book 8.7.8, 8.7.10 `(1) ⇒ (2)`).  Uses Bertini 10.1.2–10.1.5, 10.1.16. -/
theorem exists_lisci_transversal {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X}
    (h₀ : saOf X H₀ H₀) (Z : Set X) (hZ : IsClosed Z ∧ IsIrreducible Z)
    (hZd : topologicalKrullDim Z = 1) (p : X) (hp : IsClosed {p}) (hpns : p ∈ nonsingularLocus X)
    (z : redSub Z) (hz : redSubι Z z = p) (hzreg : IsRegularLocalRing ((redSub Z).presheaf.stalk z)) :
    ∃ W : Set X, IsLisci (saOf X) n r H₀ W ∧ Z ∩ W = {p} ∧ IsReduced (interSch Z W) := by
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  haveI : CharZero k := h.np.charZero
  haveI : IsProper f := isProper_of_isProjectiveHom h.np.proj
  obtain ⟨W, hWl, hQ, -⟩ := Res.exists_lisci_of_bertini h h₀ p hp hpns r hr (by have := h.lt; omega)
    (fun W => Z ∩ W = {p} ∧ IsReduced (interSch Z W))
    (fun L _ hL => Res.bertini_points_transversal f L h.np h.dim hL p hp hpns Z hZ hZd z hz hzreg
      (n - r) (by have := h.lt; omega))
  exact ⟨W, hWl, hQ⟩

/-- Two general `L`-isci's, a curve `Z` and an `r`-fold `W`, through a nonsingular closed point `p`
with `Z ∩ W = {p}` reduced (book 8.7.8 `(1) ⇒ (2)`). -/
theorem exists_lisci_pair {n r : ℕ} (h : Hr X k f n r) {H₀ : CodimOne X} (h₀ : saOf X H₀ H₀)
    (p : X) (hp : IsClosed {p}) (hpns : p ∈ nonsingularLocus X) :
    ∃ Z W : Set X, IsLisci (saOf X) n 1 H₀ Z ∧ IsLisci (saOf X) n r H₀ W ∧ Z ∩ W = {p} ∧
      IsReduced (interSch Z W) := by
  haveI : CharZero k := h.np.charZero
  obtain ⟨Z, hZl, -, -, z, hz, hzreg⟩ := Res.exists_lisci_of_bertini h h₀ p hp hpns 1 one_pos
    (by have := h.lt; omega) (fun _ => True) (fun L _ _ => ⟨0, fun _ _ _ => KLOS.Bertini.isGeneral_true _ (fun _ => trivial)⟩)
  obtain ⟨hZc, hZi, hZd, -⟩ := id hZl
  obtain ⟨W, hWl, hZW, hred⟩ := exists_lisci_transversal h h₀ Z ⟨hZc, hZi⟩ (by exact_mod_cast hZd)
    p hp hpns z hz hzreg
  exact ⟨Z, W, hZl, hWl, hZW, hred⟩

/-! ### Layer 4f: small algebra/scheme lemmas -/

/-- (Hypotheses `IsClosed Z`, `IsClosed W` added: `redSub`/`interSch` live on the closures.)
If `Z ∩ W` is reduced with underlying set `{p}` (`p` closed) then `Γ(Z∩W) ≅ κ(p)` over `k`
(difficulty: easy–medium: a finite reduced `k`-scheme with one point is `Spec κ(p)`). -/
theorem gamma_inter_equiv_residue (Z W : Set X) (p : X) (hp : IsClosed {p})
    (hZ : IsClosed Z) (hW : IsClosed W) (hZW : Z ∩ W = {p}) (hred : IsReduced (interSch Z W)) :
    letI := gammaAlg (ιT Z W ≫ f)
    letI := residueAlg f p
    Nonempty (Γ(interSch Z W, ⊤) ≃ₐ[k] X.residueField p) :=
  Res.gamma_inter_equiv_residue_aux Z W p hZ hW hZW hred

/-- For `q ∈ Z`, `Z` closed, there is a `k`-algebra map `k[Z] → κ(q)` (evaluation at `q`)
(difficulty: easy). -/
theorem exists_algHom_gamma_residue (Z : Set X) (hZ : IsClosed Z) (q : X) (hq : q ∈ Z) :
    letI := gammaAlg (redSubι Z ≫ f)
    letI := residueAlg f q
    Nonempty (Γ(redSub Z, ⊤) →ₐ[k] X.residueField q) := by
  obtain ⟨z, rfl⟩ : q ∈ Set.range (redSubι Z) := by
    rw [Res.range_redSubι_of_closed hZ]; exact hq
  letI := gammaAlg (redSubι Z ≫ f)
  letI := residueAlg f (redSubι Z z)
  letI := residueAlg (redSubι Z ≫ f) z
  exact ⟨((Res.residueAlgEquiv (f := f) (redSubι Z) z).symm : _ →ₐ[k] _).comp
    (Res.gammaEvalAlgHom (redSubι Z ≫ f) z)⟩

/-- Residue fields of closed points of a scheme of finite type over `k` are finite over `k`
(Nullstellensatz; difficulty: easy, probably in Mathlib/Stacks). -/
theorem residueField_finite {n r : ℕ} (h : Hr X k f n r) (x : X) (hx : IsClosed {x}) :
    letI := residueAlg f x
    Module.Finite k (X.residueField x) :=
  haveI := locallyOfFiniteType_of_isProjectiveHom h.np.proj
  Res.finite_residueField_of_closed x hx

/-- Two `k`-embeddings of finite field extensions in opposite directions give an isomorphism
(difficulty: easy). -/
theorem algEquiv_of_algHoms {K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Module.Finite k K] [Module.Finite k L] (φ : K →ₐ[k] L) (ψ : L →ₐ[k] K) :
    Nonempty (K ≃ₐ[k] L) := by
  have h1 : Module.finrank k K ≤ Module.finrank k L :=
    LinearMap.finrank_le_finrank_of_injective (f := φ.toLinearMap) φ.injective
  have h2 : Module.finrank k L ≤ Module.finrank k K :=
    LinearMap.finrank_le_finrank_of_injective (f := ψ.toLinearMap) ψ.injective
  have : Function.Bijective φ.toLinearMap :=
    ⟨φ.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm h1 h2)).1 φ.injective⟩
  exact ⟨AlgEquiv.ofBijective φ this⟩

/-! ### Layer 4g: C-8.7.8, C-8.7.10 -/

/-- **C-8.7.8** (recognising `k`-points; difficulty: medium, from `freeLinking_iff_condThree`,
`lisci_geomConnected`, `exists_lisci_pair`). -/
theorem kPointPred_iff {n r : ℕ} [CharZero k] (h : Hr X k f n r) (p : X) (hp : IsClosed {p})
    (hpns : p ∈ nonsingularLocus X) : KPointPred (saOf X) n r p ↔ IsKPoint f p := by
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  constructor
  · rintro ⟨H₀, h₀, Z, W, hZl, hWl, hZW, hF⟩
    obtain ⟨hZc, hZi, hZd, -⟩ := id hZl
    obtain ⟨hWc, hWi, hWd, -⟩ := id hWl
    have hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ) := by
      rw [hZW]; exact Res.dim_singleton p
    have hcZ := lisci_geomConnected h Nat.one_pos H₀ Z hZl
    have hcW := lisci_geomConnected h hr H₀ W hWl
    obtain ⟨hred, hbij⟩ := (freeLinking_iff_condThree h h₀ Z W ⟨hZc, hZi⟩ ⟨hWc, hWi⟩
      hZd.ge hWd.ge hdim hcW).1 hF
    obtain ⟨e⟩ := gamma_inter_equiv_residue (f := f) Z W p hp hZc hWc hZW hred
    unfold IsKPoint
    letI := residueAlg f p
    letI := gammaAlg (redSubι Z ≫ f)
    letI := gammaAlg (redSubι W ≫ f)
    letI := gammaAlg (ιT Z W ≫ f)
    intro y
    rcases hbij with hb | hb
    · let g := Res.appTopAlgHom (k := k) (S := redSub Z) (T := interSch Z W)
        (Limits.pullback.fst (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub Z)
        (redSubι Z ≫ f) (ιT Z W ≫ f) (by unfold ιT; exact (Category.assoc _ _ _).symm)
      obtain ⟨z, hz⟩ := hb.2 (e.symm y)
      obtain ⟨c, rfl⟩ := hcZ.2 z
      refine ⟨c, ?_⟩
      have h1 : g (algebraMap k _ c) = algebraMap k _ c := g.commutes c
      have h2 : g (algebraMap k _ c) = e.symm y := hz
      rw [← e.commutes c, ← h1, h2, e.apply_symm_apply]
    · let g := Res.appTopAlgHom (k := k) (S := redSub W) (T := interSch Z W)
        (Limits.pullback.snd (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub W)
        (redSubι W ≫ f) (ιT Z W ≫ f)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (snd_comp_eq Z W)))
      obtain ⟨z, hz⟩ := hb.2 (e.symm y)
      obtain ⟨c, rfl⟩ := hcW.2 z
      refine ⟨c, ?_⟩
      have h1 : g (algebraMap k _ c) = algebraMap k _ c := g.commutes c
      have h2 : g (algebraMap k _ c) = e.symm y := hz
      rw [← e.commutes c, ← h1, h2, e.apply_symm_apply]
  · intro hk
    obtain ⟨H₀, h₀⟩ := exists_saSelf h
    obtain ⟨Z, W, hZl, hWl, hZW, hred⟩ := exists_lisci_pair h h₀ p hp hpns
    refine ⟨H₀, h₀, Z, W, hZl, hWl, hZW, ?_⟩
    obtain ⟨hZc, hZi, hZd, -⟩ := id hZl
    obtain ⟨hWc, hWi, hWd, -⟩ := id hWl
    have hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ) := by
      rw [hZW]; exact Res.dim_singleton p
    have hcZ := lisci_geomConnected h Nat.one_pos H₀ Z hZl
    have hcW := lisci_geomConnected h hr H₀ W hWl
    obtain ⟨e⟩ := gamma_inter_equiv_residue (f := f) Z W p hp hZc hWc hZW hred
    refine ((freeLinking_iff_condThree h h₀ Z W ⟨hZc, hZi⟩ ⟨hWc, hWi⟩
      hZd.ge hWd.ge hdim hcW).2 ⟨hred, Or.inl ?_⟩)
    unfold IsKPoint at hk
    letI := residueAlg f p
    letI := gammaAlg (redSubι Z ≫ f)
    letI := gammaAlg (ιT Z W ≫ f)
    let g := Res.appTopAlgHom (k := k) (S := redSub Z) (T := interSch Z W)
      (Limits.pullback.fst (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub Z)
      (redSubι Z ≫ f) (ιT Z W ≫ f) (by unfold ιT; exact (Category.assoc _ _ _).symm)
    have hcomp : (g : _ → _) ∘ algebraMap k Γ(redSub Z, ⊤) = algebraMap k Γ(interSch Z W, ⊤) :=
      funext g.commutes
    have hB : Function.Bijective (algebraMap k Γ(interSch Z W, ⊤)) := by
      have : algebraMap k Γ(interSch Z W, ⊤) = e.symm ∘ algebraMap k (X.residueField p) :=
        funext fun c => (e.symm.commutes c).symm
      rw [this]
      exact e.symm.bijective.comp ⟨(algebraMap k _).injective, hk⟩
    rw [← hcomp] at hB
    exact (Function.Bijective.of_comp_iff _ hcZ).1 hB

/-- **C-8.7.10, `(2) ⇒ (1)`** (gap G9 covered: `k(p) = k[Z]` embeds in `k(q)` via evaluation at
`q ∈ Z`; `k(p) = k[W] = k` embeds trivially).  Uses `freeLinking_iff_condThree`,
`lisci_geomConnected`, `gamma_inter_equiv_residue`, `exists_algHom_gamma_residue`. -/
theorem residueEmbeds_of_embedPred {n r : ℕ} [CharZero k] (h : Hr X k f n r) (p q : X)
    (hp : IsClosed {p}) (hq : IsClosed {q}) (hpns : p ∈ nonsingularLocus X)
    (hE : EmbedPred (saOf X) n r p q) : ResidueEmbeds f p q := by
  obtain ⟨H₀, h₀, Z, W, hZc, hZi, hZd, hWl, hZW, hqZ, hF⟩ := hE
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨hWc, hWi, hWd, -⟩ := id hWl
  have hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ) := by
    rw [hZW]; exact Res.dim_singleton p
  have hc := lisci_geomConnected h hr H₀ W hWl
  obtain ⟨hred, hbij⟩ := (freeLinking_iff_condThree h h₀ Z W ⟨hZc, hZi⟩ ⟨hWc, hWi⟩
    hZd.ge hWd.ge hdim hc).1 hF
  obtain ⟨e⟩ := gamma_inter_equiv_residue (f := f) Z W p hp hZc hWc hZW hred
  obtain ⟨ev⟩ := exists_algHom_gamma_residue (f := f) Z hZc q hqZ
  unfold ResidueEmbeds
  letI := residueAlg f p
  letI := residueAlg f q
  letI := gammaAlg (redSubι Z ≫ f)
  letI := gammaAlg (redSubι W ≫ f)
  letI := gammaAlg (ιT Z W ≫ f)
  rcases hbij with hb | hb
  · -- `k[Z] ≅ k[Z ∩ W] ≅ κ(p)`
    let g := Res.appTopAlgHom (k := k) (S := redSub Z) (T := interSch Z W)
      (Limits.pullback.fst (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub Z)
      (redSubι Z ≫ f) (ιT Z W ≫ f) (by unfold ιT; exact (Category.assoc _ _ _).symm)
    exact ⟨ev.comp ((AlgEquiv.ofBijective g hb).trans e).symm.toAlgHom⟩
  · -- `k[W] = k`, so `κ(p) ≅ k`
    let g := Res.appTopAlgHom (k := k) (S := redSub W) (T := interSch Z W)
      (Limits.pullback.snd (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub W)
      (redSubι W ≫ f) (ιT Z W ≫ f) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (snd_comp_eq Z W)))
    have e2 := (AlgEquiv.ofBijective (Algebra.ofId k Γ(redSub W, ⊤)) hc).symm
    exact ⟨(Algebra.ofId k (X.residueField q)).comp
      (e2.toAlgHom.comp ((AlgEquiv.ofBijective g hb).symm.toAlgHom.comp e.symm.toAlgHom))⟩

/-- **C-8.7.10, `(1) ⇒ (2)`**.  Uses `exists_curve_through_points` (10.2.9), `exists_lisci_transversal`,
`freeLinking_iff_condThree`, `exists_saSelf`. -/
theorem embedPred_of_residueEmbeds {n r : ℕ} [CharZero k] (h : Hr X k f n r) (p q : X)
    (hp : IsClosed {p}) (hq : IsClosed {q}) (hpns : p ∈ nonsingularLocus X)
    (hE : ResidueEmbeds f p q) : EmbedPred (saOf X) n r p q := by
  have hr : 0 < r := by rcases h.adm with rfl | ⟨rfl, _⟩ <;> norm_num
  have hn : 3 ≤ n := by have := h.lt; omega
  obtain ⟨H₀, h₀⟩ := exists_saSelf h
  obtain ⟨Z, hZc, hZi, hZd, hqZ, z, hz, hzb, hzr⟩ :=
    exists_curve_through_points h.np h.dim hn p q hp hq hpns hE
  obtain ⟨W, hWl, hZW, hred⟩ := exists_lisci_transversal h h₀ Z ⟨hZc, hZi⟩ hZd p hp hpns z hz hzr
  obtain ⟨hWc, hWi, hWd, -⟩ := id hWl
  have hdim : topologicalKrullDim (Z ∩ W : Set X) = (0 : ℕ) := by
    rw [hZW]; exact Res.dim_singleton p
  have hcW := lisci_geomConnected h hr H₀ W hWl
  refine ⟨H₀, h₀, Z, W, hZc, hZi, hZd, hWl, hZW, hqZ, ?_⟩
  exact (freeLinking_iff_condThree h h₀ Z W ⟨hZc, hZi⟩ ⟨hWc, hWi⟩
    hZd.ge hWd.ge hdim hcW).2
    ⟨hred, Or.inl (Res.fst_appTop_bijective hZc hWc hZW hred z hz hzb)⟩

/-- **C-8.7.10**: `k(p) ↪ k(q)` iff the topological predicate `EmbedPred` holds (`p`, `q` closed,
`p` nonsingular). -/
theorem embedPred_iff {n r : ℕ} [CharZero k] (h : Hr X k f n r) (p q : X) (hp : IsClosed {p})
    (hq : IsClosed {q}) (hpns : p ∈ nonsingularLocus X) :
    EmbedPred (saOf X) n r p q ↔ ResidueEmbeds f p q :=
  ⟨residueEmbeds_of_embedPred h p q hp hq hpns, embedPred_of_residueEmbeds h p q hp hq hpns⟩

/-! ### C-8.7.11 (Query 4) -/

/-- **C-8.7.11** (Query Q4).  For finite sets `Z₁, Z₂` of closed nonsingular points the topological
predicate `Q4` holds iff the reduced `0`-dimensional subschemes are `k`-isomorphic. -/
theorem q4_iff_residueIso {n r : ℕ} [CharZero k] (h : Hr X k f n r) (Z₁ Z₂ : Set X)
    (h₁ : ∀ x ∈ Z₁, IsClosed {x} ∧ x ∈ nonsingularLocus X)
    (h₂ : ∀ x ∈ Z₂, IsClosed {x} ∧ x ∈ nonsingularLocus X) :
    Q4 (saOf X) n r Z₁ Z₂ ↔ ResidueIso f Z₁ Z₂ := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun x => ?_⟩
    have hx := h₁ x.1 x.2
    have hy := h₂ (β x).1 (β x).2
    have e₁ := (embedPred_iff h x.1 (β x).1 hx.1 hy.1 hx.2).1 (hβ x).1
    have e₂ := (embedPred_iff h (β x).1 x.1 hy.1 hx.1 hy.2).1 (hβ x).2
    have := residueField_finite h x.1 hx.1
    have := residueField_finite h (β x).1 hy.1
    letI := residueAlg f x.1
    letI := residueAlg f (β x).1
    obtain ⟨φ⟩ := e₁
    obtain ⟨ψ⟩ := e₂
    exact algEquiv_of_algHoms φ ψ
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun x => ?_⟩
    have hx := h₁ x.1 x.2
    have hy := h₂ (β x).1 (β x).2
    letI := residueAlg f x.1
    letI := residueAlg f (β x).1
    obtain ⟨e⟩ := hβ x
    exact ⟨(embedPred_iff h x.1 (β x).1 hx.1 hy.1 hx.2).2 ⟨e.toAlgHom⟩,
      (embedPred_iff h (β x).1 x.1 hy.1 hx.1 hy.2).2 ⟨e.symm.toAlgHom⟩⟩

end Link

end KLOS

end
