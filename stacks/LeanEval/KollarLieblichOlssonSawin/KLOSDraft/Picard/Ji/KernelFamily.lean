module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Linear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PnIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelC2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrictPicU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyDom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelBertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilyGC
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.LefschetzProof.Algebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ChangeOfBasis
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilySPSmooth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelFamilySPProj

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Kernel, (c1): the family of admissible subspaces (helpers for `exists_admissible_family`)

`exists_admissible_family` (`Ji/Kernel.lean`) is split as follows (Ji Lemma 3.2).

* `isDenseSet_iUnion_span_range` (iv, proved): if `S ⊆ Wʳ⁺¹` is Zariski dense then
  `⋃_{τ ∈ S} span τ` is dense in `W`.
* `exists_generic_good_tuples` (i), assembled from `exists_generic_lin_indep_dominant` (i-a, proved below),
  `exists_generic_geomConnected` (i-c, proved below) and the existing `general_graphClosure_fibres`,
  `irreducible_fibre_over_divisor`.
* (i-a) `exists_generic_lin_indep_dominant`: general tuples are linearly independent with
  dominant graph map.
* `exists_generic_geomConnected` (i-c): for general tuples the normalised graph closure `q` has
  geometrically connected fibres over a nonempty open of `ℙᵐ`.
* `exists_settingPn` (ii): from a graph closure with geometrically connected generic fibre of
  dimension one, build `SettingPn` data `T → U ⊊ ℙᵐ` with `Pic U` torsion.
* `exists_generic_span_inter` (iii, proved): for general tuples `σ`, `B ∩ span σ` is generic in `span σ`.

Finiteness of the base locus, its regularity and irreducibility of preimages of prime divisors
for general tuples are already in `Ji/BertiniDecomp.lean` / `Ji/Bertini.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini

universe u

namespace KLOS.Ji

/-! ### (iv) Density of the union of spans -/

section Dense

variable {k : Type*} [Field k] [Infinite k]

/-- **(iv)** If `S` is Zariski dense in `W^{r+1}` then the union of the spans of the tuples in `S`
is Zariski dense in `W`: a nonzero polynomial `P` on `W` gives the nonzero polynomial `P ∘ pr₀`
on `W^{r+1}`, which is nonzero at some `τ ∈ S`, and `τ 0 ∈ span τ`. -/
theorem isDenseSet_iUnion_span_range {W : Type*} [AddCommGroup W] [Module k W] {r : ℕ}
    (S : Set (Fin (r + 1) → W)) (hS : IsDenseSet (k := k) S) :
    IsDenseSet (k := k) (⋃ τ ∈ S, (Submodule.span k (Set.range τ) : Set W)) := by
  intro n b P hP
  haveI : Module.Finite k W := Module.Finite.of_basis b
  let b' := Module.finBasis k (Fin (r + 1) → W)
  let F : (Fin (Module.finrank k (Fin (r + 1) → W)) → k) →ₗ[k] (Fin n → k) :=
    b.equivFun.toLinearMap ∘ₗ (LinearMap.proj 0) ∘ₗ b'.equivFun.symm.toLinearMap
  obtain ⟨x, hx⟩ : ∃ x : Fin n → k, MvPolynomial.eval x P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun x => by simpa using h x)
  have hF : ∀ w : Fin (r + 1) → W, F (b'.equivFun w) = b.equivFun (w 0) := fun w => by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.coe_proj, Function.eval]
  have hP' : Lsim.substLin F P ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (b'.equivFun (fun _ => b.equivFun.symm x))) h0
    rw [Lsim.eval_substLin, hF] at this
    simp only [LinearEquiv.apply_symm_apply, map_zero] at this
    exact hx this
  obtain ⟨τ, hτ, hτP⟩ := hS _ b' _ hP'
  refine ⟨τ 0, Set.mem_iUnion₂.2 ⟨τ, hτ, Submodule.subset_span ⟨0, rfl⟩⟩, ?_⟩
  rw [Lsim.eval_substLin] at hτP
  have : F (fun i => b'.repr τ i) = fun i => b.repr (τ 0) i := by
    have h := hF τ
    simpa only [Module.Basis.equivFun_apply] using h
  rwa [this] at hτP

end Dense


/-! ### Generic linear independence -/

section LinInd

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- A nonempty Zariski-open subset of a finite-dimensional vector space is contained in the
nonvanishing locus of a nonzero polynomial, i.e. it is generic. -/
theorem isGenericSet_of_isZariskiOpen {S : Set V} (hS : IsZariskiOpen (k := k) S)
    (hne : S.Nonempty) : IsGenericSet (k := k) S := by
  obtain ⟨n, b, T, hT⟩ := hS
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∉ Sᶜ := fun h => h hx
  rw [hT] at hx'
  simp only [Set.mem_setOf_eq, not_forall] at hx'
  obtain ⟨p, hp, hp0⟩ := hx'
  refine ⟨n, b, p, fun h => hp0 (by simp [h]), fun v hv => ?_⟩
  by_contra hvS
  have : v ∈ Sᶜ := hvS
  rw [hT] at this
  exact hv (this p hp)

/-- If `r + 1 ≤ dim V`, a general `(r+1)`-tuple of vectors of `V` is linearly independent. -/
theorem isGenericSet_linearIndependent [FiniteDimensional k V] {r : ℕ}
    (h : r + 1 ≤ Module.finrank k V) :
    IsGenericSet (k := k) {τ : Fin (r + 1) → V | LinearIndependent k τ} := by
  classical
  set N := Module.finrank k V with hN
  let b0 := Module.finBasis k V
  let ι : Fin (r + 1) → Fin N := Fin.castLE h
  have hι : Function.Injective ι := Fin.castLE_injective h
  let A : (Fin (r + 1) → V) →ₗ[k] (Fin N → V) :=
    ∑ i, (LinearMap.single k (fun _ : Fin N => V) (ι i)).comp (LinearMap.proj i)
  let c0 : Fin N → V := fun j => if j ∈ Set.range ι then 0 else b0 j
  have hA : ∀ (τ : Fin (r + 1) → V) (j : Fin N),
      A τ j = ∑ i, if ι i = j then τ i else 0 := by
    intro τ j
    simp only [A, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_single,
      LinearMap.coe_proj, Function.eval, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : ι i = j
    · subst hij; simp
    · simp [Pi.single_apply, Ne.symm hij, hij]
  have hAι : ∀ τ i, (A τ + c0) (ι i) = τ i := by
    intro τ i
    simp only [Pi.add_apply, hA, c0]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hι.eq_iff, hi']
    · simp
  have hO := (isZariskiOpen_linearIndependent (k := k) (V := V) (by omega)).preimage_affine A c0
  refine KLOS.Lefschetz.IsGenericSet.mono (isGenericSet_of_isZariskiOpen hO ⟨fun i => b0 (ι i), ?_⟩) ?_
  · have : A (fun i => b0 (ι i)) + c0 = b0 := by
      funext j
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨i, rfl⟩ := hj
        exact hAι _ i
      · simp only [Pi.add_apply, hA, c0, hj, if_false]
        rw [Finset.sum_eq_zero (fun i _ => if_neg (fun e => hj ⟨i, e⟩)), zero_add]
    show LinearIndependent k (A (fun i => b0 (ι i)) + c0)
    rw [this]; exact b0.linearIndependent
  · intro τ hτ
    have := (hτ : LinearIndependent k (A τ + c0)).comp ι hι
    have e : ((A τ + c0) ∘ ι) = τ := funext fun i => hAι τ i
    rw [e] at this
    exact this

end LinInd

/-! ### (i) General tuples -/

section Tuples

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L₀ : X.Modules} [IsInvertibleModule X L₀] {d : ℕ}

/-- **(i-a-1) Enough sections** (Ji Lemma 3.2).  For `dim X = m + 1` and `L₀` very ample, `d ≥ 1`,
the space `Γ(X, L₀^d)` has dimension `≥ m + 1` (indeed `≥ m + 2`).

Proof sketch: the sections `s₀,…,s_N` of `L₀` giving the closed immersion `X ↪ ℙᴺ` span a subspace
`Σ ⊆ Γ(L₀)` with `dim Σ = r + 1` such that `X ↪ ℙʳ` (nondegenerate), so `r ≥ dim X = m + 1`.  Since
`X` is integral, multiplication by a nonzero section of `L₀^{d-1}` (e.g. `s₀^{d-1}`) is an injective
`k`-linear map `Γ(L₀) → Γ(L₀^d)`, whence `dim Γ(L₀^d) ≥ r + 1 ≥ m + 2`. -/
theorem le_finrank_Wd (hX : NPVar X k f) [IsProper f] {m : ℕ}
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 1 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    m + 1 ≤ Module.finrank k V := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.irreducible
  have hbf : IsBaseFree V := fun x => by
    obtain ⟨t, ht, ht'⟩ := hV.exists_not_vanAt hd x
    exact ⟨t, ht, notMem_zeroLocus_of_notMem_vanAt f _ x t ht'⟩
  have := Fam.finrank_ge_of_baseFree (isAmple_tpow_of_veryAmple' L₀ hL₀ hd) V hbf hdim
  omega

/-- **(i-a-2-1) Dominance from a finite base locus** (Ji Lemma 3.2, dimension count).  Let `X` be a
normal projective variety of dimension `m + 1`, `L` ample, and `σ₀,…,σ_m ∈ Γ(X, L)` with finite base
locus `B`.  Then `φ_σ : X ∖ B ⟶ ℙᵐ` is dominant.

Proof (`Fam.isDominant_graphMap_aux`): every irreducible closed `D ⊆ X` of dimension `≥ r + 1` has
image `closure φ_σ(D ∩ U)` of dimension `≥ r`, by induction on `r`: some `σᵢ` does not vanish
identically on `D` (the base locus is finite), a component `D'` of `D ∩ Z(σᵢ)` has dimension
`≥ dim D - 1` (`dim_inter_zeroLocus_ge`, `L` ample), and `φ_σ(D' ∩ U)` lies in the coordinate
hyperplane `Hᵢ` while `φ_σ(D ∩ U) ⊄ Hᵢ`. -/
theorem isDominant_graphMap_of_baseLocus_finite (hX : NPVar X k f) [IsProper f] {m : ℕ}
    (hm : 1 ≤ m) (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞))
    {L : X.Modules} [IsInvertibleModule X L] (hL : Scheme.Modules.IsAmple X L)
    (σ : Fin (m + 1) → Γ(L, ⊤)) (hfin : (baseLocus σ).Finite) :
    IsDominant (graphMap σ f) := by
  haveI := hX.irreducible
  exact Fam.isDominant_graphMap_aux σ hL hfin hdim

/-- **(i-a-2) Dominance** (Ji Lemma 3.2, dimension count).  For `dim X = m + 1`, `m ≥ 2`, `L₀` very
ample, `d ≥ 2`, a general `(m+1)`-tuple `τ` of sections of `L = L₀^d` defines a dominant rational
map `X ⇢ ℙᵐ`.

Proof: a general tuple has finite base locus (`general_graphClosure_fibres`, Bertini), and a tuple
with finite base locus on an `(m+1)`-dimensional variety defines a dominant map
(`isDominant_graphMap_of_baseLocus_finite`). -/
theorem exists_generic_dominant (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      IsDominant (graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f) := by
  have hexc : 3 ≤ d ∨ ¬ (m = 1 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3) :=
    Or.inr fun h => by omega
  have hset : Setup213 f L₀ (m + 1) d V :=
    ⟨hX, inferInstance, by omega, hdim, hV, hd, by simpa using hexc⟩
  haveI := hX.charZero
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  refine ⟨_, KLOS.Lefschetz.isGenericSet_of_isGeneral (general_graphClosure_fibres hset), ?_⟩
  rintro τ ⟨hfin, -, -⟩
  exact isDominant_graphMap_of_baseLocus_finite hX (by omega) hdim
    (isAmple_tpow_of_veryAmple' L₀ hL₀ (by omega)) _ hfin

/-- **(i-a) Linear independence and dominance**: for `dim X = m + 1`, `m ≥ 2`, `L₀` very ample,
`d ≥ 2`, a general `(m+1)`-tuple `τ` of sections of `L = L₀^d` is linearly independent and defines
a dominant rational map `X ⇢ ℙᵐ`.  Linear independence is the non-vanishing of a minor
(`isGenericSet_linearIndependent`, using `le_finrank_Wd`); dominance is `exists_generic_dominant`. -/
theorem exists_generic_lin_indep_dominant (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      LinearIndependent k τ ∧
      IsDominant (graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f) := by
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  obtain ⟨S, hS, hSd⟩ := exists_generic_dominant hX hm hdim hL₀ hd V hV
  refine ⟨_, KLOS.Lefschetz.IsGenericSet.inter
    (isGenericSet_linearIndependent (le_finrank_Wd hX hdim hL₀ (by omega) V hV)) hS, ?_⟩
  rintro τ ⟨h1, h2⟩
  exact ⟨h1, hSd τ h2⟩

/-- Geometric connectedness of a morphism gives `GeomConnectedFibres`. -/
theorem geomConnectedFibres_of_geometricallyConnected {T U : Scheme.{u}} (π : T ⟶ U)
    (h : GeometricallyConnected π) : KLOS.Neron.GeomConnectedFibres π := by
  intro L _ y
  exact h.geometrically_connectedSpace y (pullback.fst π y) (pullback.snd π y)
    (IsPullback.of_hasPullback π y)

/-- **(i-c-1) Geometrically connected generic fibre** (Ji Lemma 3.2 / Bertini connectedness; the
genuine content of (i-c)).  For a general `(m+1)`-tuple `τ` and any normalised graph closure
`q : X' ⟶ ℙᵐ`, the generic fibre of `q` is geometrically connected over `K = k(ℙᵐ)`.

Proof sketch: `X'` is normal and `q` proper, so `H⁰(X'_η, 𝒪) = K'` is a finite field extension of
`K` inside `k(X)` (Stein factorisation), and `X'_η` is geometrically connected iff `K` is
algebraically closed in `k(X) ⊇ K = k(τᵢ/τ₀)`.  The generic fibre is the complete intersection of
the `m` members `Tⱼ τ₀ − T₀ τⱼ` of `|L|_K` on `X_K` (minus the finite base locus, normalised);
Grothendieck's connectedness theorem (`dim X_K̄ = m + 1`, `L` ample; same argument as
`locus_connected_codim_one`) gives connectedness of the complete intersection, and for general `τ`
the irreducibility statement `reducible_members_codim_two` (Bertini–Jouanolou, Jouanolou Thm 6.3(4))
shows `K` is algebraically closed in `k(X)`.  Note that the statement is false for non-general `τ`
(e.g. `σᵢ = xᵢ²`, where `K` has a nontrivial algebraic extension in `k(X)`). -/
theorem exists_generic_generic_fibre_geomConnected (hX : NPVar X k f) [IsProper f] {m : ℕ}
    (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      ∀ (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))),
        IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q →
        GeometricallyConnected (q.fiberToSpecResidueField (genericPoint _)) := by
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  obtain ⟨S₁, hS₁, h₁⟩ := exists_generic_dominant hX hm hdim hL₀ hd V hV
  obtain ⟨S₂, hS₂, h₂⟩ := GC.exists_generic_geomConnected_genericFibre hX hm hdim hL₀ hd V hV
  refine ⟨_, KLOS.Lefschetz.IsGenericSet.inter hS₁ hS₂, ?_⟩
  rintro τ ⟨hτ₁, hτ₂⟩ X' p q hG
  haveI := hG.isIntegral
  haveI hq : IsDominant q := GC.isDominant_q_of_isGraphClosure hG (h₁ τ hτ₁)
  exact h₂ τ hτ₂ X' p q hG hq

/-- **(i-c) Connected fibres** (Ji Lemma 3.2 / Bertini connectedness).  For a general
`(m+1)`-tuple `τ` and any normalised graph closure `q : X' ⟶ ℙᵐ`, there is a nonempty open
`U₀ ⊆ ℙᵐ` over which all geometric fibres of `q` are connected.

Proof: `exists_generic_generic_fibre_geomConnected` (the generic fibre is geometrically connected)
and [Stacks, Tag 055G] (`geometricallyConnectedAfterShrinking`: a finite type morphism onto an
irreducible base with geometrically connected generic fibre has geometrically connected fibres over
a nonempty open of the base). -/
theorem exists_generic_geomConnected (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      ∀ (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))),
        IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q →
        ∃ U₀ : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty U₀ ∧
          KLOS.Neron.GeomConnectedFibres (q ∣_ U₀) := by
  obtain ⟨S, hS, h⟩ := exists_generic_generic_fibre_geomConnected hX hm hdim hL₀ hd V hV
  refine ⟨S, hS, fun τ hτ X' p q hG => ?_⟩
  haveI : IsProper q := hG.isProper_q
  obtain ⟨V, hV, hconn⟩ := geometricallyConnectedAfterShrinking q inferInstance inferInstance
    inferInstance _ (genericPoint_spec _) (h τ hτ X' p q hG)
  exact ⟨V, hV, geomConnectedFibres_of_geometricallyConnected _ hconn⟩

/-- **(i) General tuples**: for a general `(m+1)`-tuple `τ` of sections of `L = L₀^d`
(`dim X = m + 1`, `m ≥ 2`): `τ` is linearly independent, the base locus is finite and consists of
regular points, `φ_τ` is dominant, and every normalised graph closure `q : X' ⟶ ℙᵐ` has preimages of
prime divisors irreducible and geometrically connected fibres over a nonempty open. -/
theorem exists_generic_good_tuples (hX : NPVar X k f) [IsProper f] {m : ℕ} (hm : 2 ≤ m)
    (hdim : topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞)) (hL₀ : IsVeryAmpleModule f L₀)
    (hd : 2 ≤ d)
    (V : KLOS.Bertini.LinSys f (tensorPowModule X L₀ (d : ℤ))) (hV : ContainsVeronese f L₀ d V)
    [FiniteDimensional k V] :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ τ ∈ S,
      LinearIndependent k τ ∧
      (baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i))).Finite ∧
      (∀ x ∈ baseLocus (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)),
        IsRegularLocalRing (X.presheaf.stalk x)) ∧
      IsDominant (graphMap (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f) ∧
      ∀ (X' : Scheme.{u}) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))),
        IsGraphClosure (L := tensorPowModule X L₀ (d : ℤ)) (fun i => sec (τ i)) f X' p q →
        (∀ y : projectiveSpaceOver m (Spec (.of k)), coheight y = 1 →
          IsIrreducible (q ⁻¹' closure {y})) ∧
        ∃ U₀ : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty U₀ ∧
          KLOS.Neron.GeomConnectedFibres (q ∣_ U₀) := by
  have hexc : 3 ≤ d ∨ ¬ (m = 1 ∧ Module.finrank k (⊤ : KLOS.Bertini.LinSys f L₀) = 3) :=
    Or.inr fun h => by omega
  have hset : Setup213 f L₀ (m + 1) d V :=
    ⟨hX, inferInstance, by omega, hdim, hV, hd, by simpa using hexc⟩
  obtain ⟨S₁, hS₁, h₁⟩ := exists_generic_lin_indep_dominant hX hm hdim hL₀ hd V hV
  obtain ⟨S₂, hS₂, h₂⟩ := exists_generic_geomConnected hX hm hdim hL₀ hd V hV
  have hS₃ := KLOS.Lefschetz.isGenericSet_of_isGeneral (general_graphClosure_fibres hset)
  have hS₄ := KLOS.Lefschetz.isGenericSet_of_isGeneral
    (irreducible_fibre_over_divisor hX (by omega : 1 ≤ m) hdim hd hexc _ (hV))
  haveI := hX.charZero
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  refine ⟨_, KLOS.Lefschetz.IsGenericSet.inter (KLOS.Lefschetz.IsGenericSet.inter
    (KLOS.Lefschetz.IsGenericSet.inter hS₁ hS₂) hS₃) hS₄, ?_⟩
  rintro τ ⟨⟨⟨hτ₁, hτ₂⟩, hfin, hreg, -⟩, hτ₄⟩
  exact ⟨(h₁ τ hτ₁).1, hfin, hreg, (h₁ τ hτ₁).2, fun X' p q hG =>
    ⟨hτ₄ X' p q hG, h₂ τ hτ₂ X' p q hG⟩⟩

end Tuples

/-! ### (ii) `SettingPn` data -/

section Setting

/-! #### Connectedness of fibres is stable under shrinking the base -/

theorem connectedSpace_of_iso {A B : Scheme.{u}} (e : A ≅ B) [ConnectedSpace A] :
    ConnectedSpace B := by
  have hsurj : Function.Surjective e.hom.base := (ConcreteCategory.bijective_of_isIso e.hom.base).2
  exact hsurj.connectedSpace e.hom.base.hom.continuous

theorem connectedSpace_pullback_restrict_iff {T U : Scheme.{u}} (π : T ⟶ U) (W : U.Opens)
    {L : Type u} [Field L] (y : Spec (.of L) ⟶ W) :
    ConnectedSpace ((pullback (π ∣_ W) y : Scheme.{u}) : Type u) ↔
      ConnectedSpace ((pullback π (y ≫ W.ι) : Scheme.{u}) : Type u) := by
  have h1 : IsPullback (pullback.fst (π ∣_ W) y) (pullback.snd (π ∣_ W) y) (π ∣_ W) y :=
    IsPullback.of_hasPullback _ _
  have h2 := (h1.flip.paste_vert (isPullback_morphismRestrict π W)).flip
  let e := h2.isoPullback
  constructor
  · intro h; exact connectedSpace_of_iso e
  · intro h; exact connectedSpace_of_iso e.symm

/-- If the geometric fibres of `π` over an open `W₀` are connected, so are those over any
smaller open `W ≤ W₀`. -/
theorem geomConnectedFibres_restrict_of_le {T U : Scheme.{u}} {π : T ⟶ U} {W₀ W : U.Opens}
    (hle : W ≤ W₀) (h : KLOS.Neron.GeomConnectedFibres (π ∣_ W₀)) :
    KLOS.Neron.GeomConnectedFibres (π ∣_ W) := by
  intro L _ y
  have e := h L (y ≫ U.homOfLE hle)
  rw [connectedSpace_pullback_restrict_iff] at e
  rw [connectedSpace_pullback_restrict_iff]
  have : (y ≫ U.homOfLE hle) ≫ W₀.ι = y ≫ W.ι := by simp
  rw [this] at e
  exact e

/-! #### A point of `ℙᵐ` outside `D₊(X₀)` -/

section PtX0

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {m : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k

/-- The point `V₊(X₀)` (generic point of the hyperplane `X₀ = 0`) of `ℙᵐ`, `m ≥ 1`. -/
def ptX0 (hm : 1 ≤ m) : ProjectiveSpectrum 𝒜 where
  asHomogeneousIdeal :=
    ⟨Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k)},
      Ideal.homogeneous_span 𝒜 _ (by
        rintro x rfl
        exact ⟨1, MvPolynomial.isHomogeneous_X k 0⟩)⟩
  isPrime := by
    change (Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k)}).IsPrime
    rw [Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 0)]
    exact MvPolynomial.X_prime (i := 0)
  not_irrelevant_le h := by
    have h1 : (MvPolynomial.X ⟨1, by omega⟩ : MvPolynomial (Fin (m + 1)) k) ∈
        (HomogeneousIdeal.irrelevant 𝒜) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      have : (MvPolynomial.X ⟨1, by omega⟩ : MvPolynomial (Fin (m + 1)) k) ∈ 𝒜 1 :=
        MvPolynomial.isHomogeneous_X k _
      exact DirectSum.decompose_of_mem_ne 𝒜 this (by norm_num)
    have h2 := h h1
    change _ ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k)} at h2
    rw [Ideal.mem_span_singleton] at h2
    obtain ⟨c, hc⟩ := h2
    have := congrArg (MvPolynomial.eval (Pi.single (⟨1, by omega⟩ : Fin (m + 1)) (1 : k))) hc
    simp [Pi.single_apply, Fin.ext_iff] at this

theorem ptX0_notMem_basicOpen (hm : 1 ≤ m) :
    (ptX0 (k := k) hm : Pn k m) ∉ AlgebraicGeometry.Proj.basicOpen 𝒜
      (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) := by
  intro h
  exact h (Ideal.subset_span rfl)

theorem genericPt_mem_basicOpen :
    (genericPt : Pn k m) ∈ AlgebraicGeometry.Proj.basicOpen 𝒜
      (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) := by
  intro h
  have h' : (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) k) ∈
      (⊥ : HomogeneousIdeal 𝒜).toIdeal := h
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h'
  exact MvPolynomial.X_ne_zero (0 : Fin (m + 1)) h'

end PtX0

/-- **(ii-a-1) Generic smoothness** (Ji, proof of Thm 3.1, S2).  Let `q : X' ⟶ ℙᵐ` be a proper
dominant morphism from a normal integral `X'` over `k` (char `0`) with generic fibre of dimension
one.  Then there is a nonempty open `V ⊆ U₀ ⊆ ℙᵐ` over which (and over every smaller open) `q` is
smooth of relative dimension one.

Proof sketch: by generic flatness (`exists_dense_open_flat_finitePresentation_structureSheaf`)
shrink the base so that `q` is flat of finite presentation.  The generic fibre `X'_η` is a normal
(`X'` is normal and its local rings at points over `η` are those of `X'_η`) one-dimensional
scheme, hence regular, hence smooth over `K = k(ℙᵐ)` (char `0`, `smoothAt_locus_eq_regular_locus`).
A flat morphism with smooth fibre at `x` is smooth at `x`, so the smooth locus (open) of `q`
contains `q⁻¹(η)`; as `q` is proper, the image of its complement is closed and misses `η`, and `V`
is the complement of that image.  Relative dimension one: the relative dimension of a smooth
morphism with irreducible source is locally constant, hence constant, and equals the dimension of
the generic fibre.  Restriction to smaller opens is base change along an open immersion.
Proved in `KernelFamilySPSmooth.lean`. -/
theorem exists_smooth_open {X X' : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {m : ℕ}
    (hm : 1 ≤ m) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    [IsIntegral X'] (hnorm : IsNormalScheme X') [IsProper p] [IsProper q] [IsDominant q]
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (hfib : topologicalKrullDim (q.fiber (genericPoint _)) = 1)
    (U₀ : (projectiveSpaceOver m (Spec (.of k))).Opens) (hU₀ : Nonempty U₀) :
    ∃ V : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty V ∧ V ≤ U₀ ∧
      ∀ V' : (projectiveSpaceOver m (Spec (.of k))).Opens, V' ≤ V →
        SmoothOfRelativeDimension 1 (q ∣_ V') := by
  haveI := hX.charZero
  exact SP.exists_smooth_open_Pn q hnorm hfib U₀ hU₀

/-- **(ii-a-2) Generic projectivity** (Ji, proof of Thm 3.1, S2).  With the hypotheses of
`exists_smooth_open`, there is a nonempty open `V ⊆ ℙᵐ` over which (and over every smaller open) `q`
is projective.

Proof: the generic fibre `X'_η ⟶ Spec 𝒪_{ℙᵐ,η}` is proper of dimension `≤ 1` over a field, hence
H-projective (Tag 0A26, `isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one`); a closed
immersion into `ℙⁿ_K` spreads out over a smaller affine neighbourhood of `η`
(`exists_hom_isProjectiveMorphism_model`, Tags 01ZM and 01ZP: the generic fibre is the limit of the
preimages of the affine neighbourhoods).  No extension of an ample module (hence no regularity of
the total space) is needed.  Projectivity passes to `V' ⊆ V` by restriction.  Proved in
`KernelFamilySPProj.lean`. -/
theorem exists_projective_open {X X' : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {m : ℕ}
    (hm : 1 ≤ m) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    [IsIntegral X'] (hnorm : IsNormalScheme X') [IsProper p] [IsProper q] [IsDominant q]
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (hfib : topologicalKrullDim (q.fiber (genericPoint _)) = 1) :
    ∃ V : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty V ∧
      ∀ V' : (projectiveSpaceOver m (Spec (.of k))).Opens, V' ≤ V →
        IsProjectiveMorphism (q ∣_ V') :=
  SP.exists_projective_open_Pn q hfib

/-- **(ii-a) Generic smoothness and projectivity** (Ji, proof of Thm 3.1, S2).  Let
`q : X' ⟶ ℙᵐ` be a proper dominant morphism from a normal integral `X'` over `k` (char `0`) with
generic fibre of dimension one.  Then there is a nonempty open `V ⊆ U₀ ⊆ ℙᵐ` over which (and over
every smaller open) `q` is smooth of relative dimension one and projective.

Proof: intersect the opens of `exists_smooth_open` and `exists_projective_open` (nonempty opens of
the irreducible `ℙᵐ` meet); both properties are inherited by smaller opens by construction. -/
theorem exists_smooth_projective_open {X X' : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {m : ℕ}
    (hm : 1 ≤ m) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    [IsIntegral X'] (hnorm : IsNormalScheme X') [IsProper p] [IsProper q] [IsDominant q]
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (hfib : topologicalKrullDim (q.fiber (genericPoint _)) = 1)
    (U₀ : (projectiveSpaceOver m (Spec (.of k))).Opens) (hU₀ : Nonempty U₀)
    (hconn : KLOS.Neron.GeomConnectedFibres (q ∣_ U₀)) :
    ∃ V : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty V ∧ V ≤ U₀ ∧
      ∀ V' : (projectiveSpaceOver m (Spec (.of k))).Opens, V' ≤ V →
        SmoothOfRelativeDimension 1 (q ∣_ V') ∧ IsProjectiveMorphism (q ∣_ V') := by
  obtain ⟨V₁, hV₁, hV₁U, hsm⟩ := exists_smooth_open hX hm p q hnorm hq hfib U₀ hU₀
  obtain ⟨V₂, hV₂, hproj⟩ := exists_projective_open hX hm p q hnorm hq hfib
  refine ⟨V₁ ⊓ V₂, ?_, inf_le_left.trans hV₁U, fun V' hV' =>
    ⟨hsm V' (hV'.trans inf_le_left), hproj V' (hV'.trans inf_le_right)⟩⟩
  obtain ⟨a⟩ := hV₁
  obtain ⟨b⟩ := hV₂
  obtain ⟨z, -, hz1, hz2⟩ := (PreirreducibleSpace.isPreirreducible_univ
    (X := projectiveSpaceOver m (Spec (.of k)))) (V₁ : Set _) (V₂ : Set _) V₁.2 V₂.2
    ⟨a.1, trivial, a.2⟩ ⟨b.1, trivial, b.2⟩
  exact ⟨⟨z, hz1, hz2⟩⟩

variable {k : Type u} [Field k] in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **(ii) Smooth locus and `SettingPn`** (Ji, proof of Thm 3.1, S2).  Let `q : X' ⟶ ℙᵐ` be a
proper dominant morphism from a normal integral `X'` over `k` (char `0`), with generic fibre of
dimension one and geometrically connected fibres over a nonempty open `U₀`.  Then there are an
open `U ⊊ ℙᵐ` (in the model `Pn k m`) and `T = q⁻¹(U) ⊆ X'` with `π = q|_T : T ⟶ U` smooth projective
of relative dimension one with geometrically connected fibres (`SettingPn`), `ιT : T ⟶ X'` an open
immersion compatible with `q`, and `Pic U` torsion (indeed `0`).

Proof: by `exists_smooth_projective_open` there is a nonempty open `V ⊆ U₀` over which `q` is smooth
projective.  Put `U = V ∩ D₊(X₀)` (nonempty: both contain the generic point of `ℙᵐ`; `≠ ℙᵐ`: it
misses the point `V₊(X₀)`), `T = q⁻¹(U)`.  `Pic U` is torsion by
`isOfFinAddOrder_picardGroup_of_subset_basicOpen` (`U ⊆ D₊(X₀) ≅ 𝔸ᵐ`, so indeed `Pic U` is a
quotient of `Pic 𝔸ᵐ = 0`).  Geometric connectedness is inherited from `U₀`
(`geomConnectedFibres_restrict_of_le`). -/
theorem exists_settingPn {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {m : ℕ}
    (hm : 1 ≤ m) (p : X' ⟶ X) (q : X' ⟶ projectiveSpaceOver m (Spec (.of k)))
    [IsIntegral X'] (hnorm : IsNormalScheme X') [IsProper p] [IsProper q] [IsDominant q]
    (hq : q ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k) = p ≫ f)
    (hfib : topologicalKrullDim (q.fiber (genericPoint _)) = 1)
    (U₀ : (projectiveSpaceOver m (Spec (.of k))).Opens) (hU₀ : Nonempty U₀)
    (hconn : KLOS.Neron.GeomConnectedFibres (q ∣_ U₀)) :
    ∃ (U T : Scheme.{u}) (j : U ⟶ Pn k m) (π : T ⟶ U) (ιT : T ⟶ X'),
      SettingPn k m U T j π ∧ IsOpenImmersion ιT ∧ ιT ≫ q = π ≫ j ≫ (pnIso k m).hom ∧
      ∀ x : U.picardGroup, IsOfFinAddOrder x := by
  classical
  obtain ⟨V, hVne, hVU₀, hV⟩ := exists_smooth_projective_open hX hm p q hnorm hq hfib U₀ hU₀ hconn
  set e := pnIso k m with he
  let D : (Pn k m).Opens := AlgebraicGeometry.Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (MvPolynomial.X 0)
  let Vp : (projectiveSpaceOver m (Spec (.of k))).Opens := V ⊓ (e.inv ⁻¹ᵁ D)
  have hVp : Vp ≤ V := inf_le_left
  have hinv : ∀ z : (projectiveSpaceOver m (Spec (.of k))), z ∈ Vp → e.inv.base z ∈ D :=
    fun z hz => hz.2
  have hne : Nonempty Vp := by
    obtain ⟨v⟩ := hVne
    have hs : Function.Surjective e.hom.base :=
      (ConcreteCategory.bijective_of_isIso e.hom.base).2
    obtain ⟨x, hx⟩ := hs v.1
    have hW1 : Nonempty (e.hom ⁻¹ᵁ V) := ⟨⟨x, by
      show e.hom.base x ∈ V
      rw [hx]; exact v.2⟩⟩
    have hg1 := genericPt_mem_of_nonempty _ hW1
    let g : Pn k m := genericPt
    refine ⟨⟨e.hom.base g, hg1, ?_⟩⟩
    show e.inv.base (e.hom.base g) ∈ D
    have : e.inv.base (e.hom.base g) = g := by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
    rw [this]
    exact genericPt_mem_basicOpen
  haveI : IsOpenImmersion (Vp.ι ≫ e.inv) := inferInstance
  have hsub : Set.range (Vp.ι ≫ e.inv).base ⊆ (D : Set (Pn k m)) := by
    rintro _ ⟨z, rfl⟩
    exact hinv z.1 z.2
  refine ⟨Vp.toScheme, (q ⁻¹ᵁ Vp).toScheme, Vp.ι ≫ e.inv, q ∣_ Vp, (q ⁻¹ᵁ Vp).ι, ⟨inferInstance,
    hne, ?_, (hV Vp hVp).1, (hV Vp hVp).2,
    geomConnectedFibres_restrict_of_le (hVp.trans hVU₀) hconn⟩, inferInstance, ?_, ?_⟩
  · intro hs
    obtain ⟨z, hz⟩ := hs (ptX0 (k := k) hm)
    exact ptX0_notMem_basicOpen hm (hz ▸ hsub ⟨z, rfl⟩)
  · simp [he]
  · intro x
    exact isOfFinAddOrder_picardGroup_of_subset_basicOpen (MvPolynomial.X 0) (Vp.ι ≫ e.inv)
      one_pos (MvPolynomial.isHomogeneous_X k 0) hsub x

end Setting

/-! ### (iii) Generic intersection with a subspace -/

theorem eval_bind₁_eq {k : Type*} [Field k] {n m : ℕ} (g : Fin n → MvPolynomial (Fin m) k)
    (P : MvPolynomial (Fin n) k) (c : Fin m → k) :
    MvPolynomial.eval c (MvPolynomial.bind₁ g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval c (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section Span

variable {k : Type*} [Field k] [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]

/-- **(iii)** If `B ⊆ V` is generic (`V` finite dimensional) then for a general `(m+1)`-tuple `σ`
which is linearly independent, `B ∩ span σ` is generic in `span σ`.

Proof: let `B ⊇ {P ≠ 0}` in a basis `b` of `V`.  The set `{σ | P(σ₀) ≠ 0}` is generic in `V^{m+1}`
(the polynomial `P ∘ pr₀`, as in `isDenseSet_iUnion_span_range`).  For such a linearly independent
`σ`, `c ↦ P(∑ cᵢ σᵢ)` is a polynomial in the coordinates of the basis `σ` of `span σ`, nonzero
because its value at `c = e₀` is `P(σ₀) ≠ 0`, and `{P ≠ 0} ∩ span σ ⊆ B ∩ span σ`. -/
theorem exists_generic_span_inter {m : ℕ} (B : Set V) (hB : IsGenericSet (k := k) B) :
    ∃ S : Set (Fin (m + 1) → V), IsGenericSet (k := k) S ∧ ∀ σ ∈ S, LinearIndependent k σ →
      IsGenericSet (k := k) {s : Submodule.span k (Set.range σ) | (s : V) ∈ B} := by
  obtain ⟨n, b, P, hP, hPB⟩ := hB
  haveI : Module.Finite k V := Module.Finite.of_basis b
  let b' := Module.finBasis k (Fin (m + 1) → V)
  let F : (Fin (Module.finrank k (Fin (m + 1) → V)) → k) →ₗ[k] (Fin n → k) :=
    b.equivFun.toLinearMap ∘ₗ (LinearMap.proj 0) ∘ₗ b'.equivFun.symm.toLinearMap
  have hF : ∀ w : Fin (m + 1) → V, F (b'.equivFun w) = b.equivFun (w 0) := fun w => by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.coe_proj, Function.eval]
  obtain ⟨x, hx⟩ : ∃ x : Fin n → k, MvPolynomial.eval x P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun x => by simpa using h x)
  have hP' : Lsim.substLin F P ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (b'.equivFun (fun _ => b.equivFun.symm x))) h0
    rw [Lsim.eval_substLin, hF] at this
    simp only [LinearEquiv.apply_symm_apply, map_zero] at this
    exact hx this
  refine ⟨{σ | MvPolynomial.eval (fun i => b'.repr σ i) (Lsim.substLin F P) ≠ 0}, ⟨_, b', _, hP',
    fun v hv => hv⟩, ?_⟩
  intro σ hσ hli
  rw [Set.mem_setOf_eq, Lsim.eval_substLin] at hσ
  have hσ0 : MvPolynomial.eval (fun j => b.repr (σ 0) j) P ≠ 0 := by
    have h := hF σ
    simp only [Module.Basis.equivFun_apply] at h
    rwa [show F (fun i => b'.repr σ i) = fun j => b.repr (σ 0) j from h] at hσ
  let β := Module.Basis.span hli
  let g : Fin n → MvPolynomial (Fin (m + 1)) k := fun j => ∑ i, MvPolynomial.C (b.repr (σ i) j) *
    MvPolynomial.X i
  let R : MvPolynomial (Fin (m + 1)) k := MvPolynomial.bind₁ g P
  have hR : ∀ s : Submodule.span k (Set.range σ),
      MvPolynomial.eval (fun i => β.repr s i) R = MvPolynomial.eval (fun j => b.repr (s : V) j) P := by
    intro s
    rw [eval_bind₁_eq]
    have hs : (s : V) = ∑ i, β.repr s i • σ i := by
      have := congrArg Subtype.val (β.sum_repr s)
      simpa [β, Module.Basis.span_apply] using this.symm
    have hfun : (fun j => MvPolynomial.eval (fun i => β.repr s i) (g j)) =
        fun j => b.repr (s : V) j := by
      funext j
      rw [hs]
      simp [g, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, mul_comm]
    rw [hfun]
  have hR0 : R ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (Pi.single 0 1 : Fin (m + 1) → k)) h0
    rw [eval_bind₁_eq, map_zero] at h1
    apply hσ0
    rw [← h1]
    have hfun : (fun j => MvPolynomial.eval (Pi.single 0 1 : Fin (m + 1) → k) (g j)) =
        fun j => b.repr (σ 0) j := by
      funext j
      simp [g, Pi.single_apply]
    rw [hfun]
  exact ⟨m + 1, β, R, hR0, fun s hs => hPB _ (by rwa [← hR s])⟩

end Span

/-! ### Small helpers -/

section Helpers

/-- A generic set over an infinite field is dense. -/
theorem isDenseSet_of_isGenericSet {k V : Type*} [Field k] [Infinite k] [AddCommGroup V]
    [Module k V] {U : Set V} (hU : IsGenericSet (k := k) U) : IsDenseSet (k := k) U := by
  intro m b' Q hQ
  obtain ⟨n, b, P, hP, hU⟩ := hU
  obtain ⟨P', hP', hPP'⟩ := KLOS.Lsim.exists_poly_of_basis b' b P hP
  obtain ⟨x, hx⟩ : ∃ x : Fin m → k, MvPolynomial.eval x (P' * Q) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hP' hQ (MvPolynomial.funext fun x => by simpa using h x)
  rw [MvPolynomial.eval_mul] at hx
  have key : ⇑(b'.repr (b'.equivFun.symm x)) = x := by
    have := b'.equivFun.apply_symm_apply x
    rw [Module.Basis.equivFun_apply] at this
    exact funext fun i => congrFun this i
  refine ⟨b'.equivFun.symm x, hU _ ?_, ?_⟩
  · have h := hPP' (b'.equivFun.symm x)
    rw [key] at h
    show MvPolynomial.eval (⇑(b.repr (b'.equivFun.symm x))) P ≠ 0
    rw [← h]; exact left_ne_zero_of_mul hx
  · rw [key]; exact right_ne_zero_of_mul hx

/-- A normal projective variety of dimension `≥ 3` has dimension `m + 1` with `m ≥ 2`. -/
theorem exists_dim_succ {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) (hdim : 3 ≤ topologicalKrullDim X) :
    ∃ m : ℕ, 2 ≤ m ∧ topologicalKrullDim X = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  haveI := hX.isIntegral
  have hlt := KLOS.topologicalKrullDim_lt_top_of_isProjectiveHom f hX.proj
  generalize topologicalKrullDim X = e at hdim hlt ⊢
  induction e using WithBot.recBotCoe with
  | bot => exact absurd hdim (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd hlt (by simp)
    | coe n =>
      refine ⟨n - 1, ?_, ?_⟩
      · have : ((3 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hdim
        have : (3 : ℕ∞) ≤ n := WithBot.coe_le_coe.1 this
        have := ENat.coe_le_coe.1 (by exact_mod_cast this : ((3 : ℕ) : ℕ∞) ≤ n)
        omega
      · have : ((3 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hdim
        have : (3 : ℕ∞) ≤ n := WithBot.coe_le_coe.1 this
        have := ENat.coe_le_coe.1 (by exact_mod_cast this : ((3 : ℕ) : ℕ∞) ≤ n)
        have h : n - 1 + 1 = n := by omega
        rw [h]; rfl

end Helpers

end KLOS.Ji

end
