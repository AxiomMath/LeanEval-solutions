module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini

set_option maxSynthPendingDepth 3

/-!
# Bertini for translates (H2) and the "good" general member

* `exists_affine_translate`: if a scale-invariant property `P` holds for the general member of the
  linear system `U = W ⊕ k s₀`, then it holds for some member of the affine translate `s₀ + W`.
* `isGeneral_inter_irreducible` : the general member of a base point free ample system meets a closed
  irreducible subvariety of dimension `≥ 2` in an irreducible set (Bertini 10.1.15 on `W`).
* `isGeneral_good` : general members are nonzero, irreducible, avoid a finite set of closed points
  and meet finitely many subvarieties irreducibly.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

open KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- A nonzero linear form is nonzero at the general point. -/
theorem isGeneral_linearForm {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (φ : V →ₗ[k] k) (hφ : φ ≠ 0) : IsGeneral (k := k) (V := V) (fun v => φ v ≠ 0) := by
  classical
  refine ⟨∑ i, MvPolynomial.C (φ ((Module.finBasis k V) i)) * MvPolynomial.X i, ?_, ?_⟩
  · intro h0
    apply hφ
    apply (Module.finBasis k V).ext
    intro i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) h0
    simpa [MvPolynomial.eval_X, Pi.single_apply] using this
  · intro v hv hφv
    apply hv
    have h1 : φ v = ∑ i, coords (k := k) v i * φ ((Module.finBasis k V) i) := by
      have := congrArg φ ((Module.finBasis k V).sum_repr v)
      simp only [map_sum, map_smul, smul_eq_mul] at this
      exact this.symm
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [← hφv, h1]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- **H2, affine-translate Bertini (linear algebra).**  Let `U = W + k s₀` be a finite-dimensional
subspace, `P` a scale-invariant property which holds for general members of `U`.  Then `P` holds for
some member of `s₀ + W`.  (Proof: `{F ≠ 0}` and `{λ ≠ 0}`, `λ` the coordinate of `s₀`, are nonempty
Zariski opens of `U`, hence meet in a `k`-point as `k` is infinite; rescale by `λ⁻¹`.) -/
theorem exists_affine_translate [Infinite k] {A : Type*} [AddCommGroup A] [Module k A]
    (U W : Submodule k A) [FiniteDimensional k U] (s₀ : A)
    (hspan : U = W ⊔ Submodule.span k {s₀}) (P : A → Prop)
    (hP : IsGeneral (k := k) (V := U) (fun v => P v))
    (hscale : ∀ (c : k), c ≠ 0 → ∀ v : A, P v → P (c • v)) : ∃ w ∈ W, P (s₀ + w) := by
  have hs₀U : s₀ ∈ U := hspan ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  by_cases hs : s₀ ∈ W
  · obtain ⟨v, hv⟩ := hP.exists
    have hvW : (v : A) ∈ W := by
      have h1 : (v : A) ∈ W ⊔ Submodule.span k {s₀} := hspan ▸ v.2
      exact (sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 hs)) h1
    exact ⟨v - s₀, W.sub_mem hvW hs, by simpa using hv⟩
  · let W' : Submodule k U := W.comap U.subtype
    let s' : U := ⟨s₀, hs₀U⟩
    have hs' : s' ∉ W' := hs
    obtain ⟨φ, hφs, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs' inferInstance
    let ψ : U →ₗ[k] k := (φ s')⁻¹ • φ
    have hψs : ψ s' = 1 := by simp [ψ, inv_mul_cancel₀ hφs]
    have hψ0 : ψ ≠ 0 := fun h => by simpa [h] using hψs
    have hψW : ∀ u : U, (u : A) ∈ W → ψ u = 0 := by
      intro u hu
      have : φ u ∈ W'.map φ := ⟨u, hu, rfl⟩
      rw [hφW] at this
      simp [ψ, (Submodule.mem_bot k).1 this]
    have hker : ∀ u : U, ψ u = 0 → (u : A) ∈ W := by
      intro u hu
      have h1 : (u : A) ∈ W ⊔ Submodule.span k {s₀} := hspan ▸ u.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hyU : y ∈ U := hspan ▸ Submodule.mem_sup_left hy
      have : u = ⟨y, hyU⟩ + a • s' := Subtype.ext (by simpa using hyz.symm)
      rw [this, map_add, map_smul, hψs, hψW ⟨y, hyU⟩ hy, zero_add, smul_eq_mul, mul_one] at hu
      rw [hu] at hyz
      simpa [← hyz] using hy
    obtain ⟨v, hvP, hvψ⟩ := (hP.and (isGeneral_linearForm ψ hψ0)).exists
    let v' : U := (ψ v)⁻¹ • v
    have hv'P : P v' := hscale _ (inv_ne_zero hvψ) _ hvP
    have hv'ψ : ψ v' = 1 := by simp [v', inv_mul_cancel₀ hvψ]
    refine ⟨(v' : A) - s₀, hker (v' - s') (by rw [map_sub, hv'ψ, hψs, sub_self]), ?_⟩
    simpa using hv'P

/-- **H2b, Bertini 10.1.15 on a closed subvariety.**  `M` ample, `V` a base point free system of
sections of `M` on the projective variety `X`, `W ⊆ X` closed irreducible of dimension `≥ 2`: for
general `s ∈ V`, `W ∩ Z(s)` is irreducible.  (Restrict `V` to the integral scheme `redSub W`: the image
`V_W` is base point free for the ample `M|_W`, apply `bertini_irreducible_of_ample` to `V_W` and pull
the nonzero polynomial back along the surjection `V → V_W`.) -/
theorem isGeneral_inter_irreducible (h : NPVar X k f) {M : X.Modules} [IsInvertibleModule X M]
    (hM : Scheme.Modules.IsAmple X M) (V : LinSys f M) [FiniteDimensional k V] (hV : IsBaseFree V) (W : Set X)
    (hW : IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (W ∩ locus s)) := by
  haveI := h.isIntegral
  haveI := h.isProper
  haveI := h.charZero
  obtain ⟨hWc, hWi, hWd⟩ := hW
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨W, hWc⟩
  let g : I.subscheme ⟶ X := I.subschemeι
  haveI : IsClosedImmersion g := inferInstance
  haveI hYint : AlgebraicGeometry.IsIntegral I.subscheme :=
    Tuple.Proved.isIntegral_subscheme_vanishingIdeal hWc hWi
  haveI : IsProper (g ≫ f) := inferInstance
  have hrange : Set.range g.base = W := by
    show Set.range I.subschemeι.base = W
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp [I, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  set M' : I.subscheme.Modules := (Scheme.Modules.pullback g).obj M with hM'
  haveI hinvM' : IsInvertibleModule I.subscheme M' :=
    Stacks.Chow.GenuineChern.isInvertible_pullback g _
  have hamp : Scheme.Modules.IsAmple I.subscheme M' :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion g M hM
  let φ : Stacks.Bertini.globalSections k f M →ₗ[k]
      Stacks.Bertini.globalSections k (g ≫ f) M' :=
    { toFun := fun s => pullbackGlobalSections g M s
      map_add' := fun s t => map_add (ConcreteCategory.hom (pullbackGlobalSections g M)) s t
      map_smul' := fun _ s =>
        AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul g M _ s }
  let V' : LinSys (g ≫ f) M' := Submodule.map φ V
  haveI : FiniteDimensional k V' := inferInstance
  have hzl : ∀ (a : Stacks.Bertini.globalSections k f M) (y : ↥I.subscheme),
      y ∈ KLOS.Bertini.zeroLocus M' (secA (φ a)) ↔ g.base y ∈ KLOS.Bertini.zeroLocus M (secA a) := by
    intro a y
    rw [Bertini.Red.mem_zeroLocus_iff_notMem, Bertini.Red.mem_zeroLocus_iff_notMem]
    have := nonvanishingLocus_pullbackGlobalSections g M (secA a)
    exact not_congr (by
      change y ∈ Stacks.Ample.nonvanishingLocus M' (pullbackGlobalSections g M (secA a)) ↔ _
      rw [this]; rfl)
  have hbpf : IsBaseFree V' := by
    intro y
    obtain ⟨s, hsV, hs⟩ := hV (g.base y)
    refine ⟨secA (φ s), ⟨s, hsV, rfl⟩, ?_⟩
    rw [hzl s y]
    exact hs
  have hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim I.subscheme := by
    rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion g, hrange]
    exact hWd
  have hgen := bertini_irreducible_of_ample (g ≫ f) hamp V' hbpf hdim
  haveI : Infinite k := Infinite.of_injective ((↑) : ℕ → k) Nat.cast_injective
  have hsurj : Function.Surjective (LinearMap.submoduleMap φ V) :=
    LinearMap.submoduleMap_surjective φ V
  refine (IsGeneral.comap_surj (k := k) (LinearMap.submoduleMap φ V) hsurj hgen).mono ?_
  intro s hs
  have heq : W ∩ locus s = g.base '' locus (LinearMap.submoduleMap φ V s) := by
    ext x
    constructor
    · rintro ⟨hxW, hx⟩
      rw [← hrange] at hxW
      obtain ⟨y, rfl⟩ := hxW
      exact ⟨y, (hzl s y).2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hrange ▸ ⟨y, rfl⟩, (hzl s y).1 hy⟩
  rw [heq]
  exact hs.image _ g.base.hom.continuous.continuousOn

theorem mem_zeroLocus_iff (M : X.Modules) [IsInvertibleModule X M] (s : Γ(M, ⊤)) (x : X) :
    x ∈ KLOS.Bertini.zeroLocus M s ↔ x ∉ Stacks.Ample.nonvanishingLocus M s := by
  rw [← compl_nonvanishingLocus_eq M s]; rfl

/-- The sections vanishing at `x`, as a `k`-subspace. -/
def vanishAt (M : X.Modules) [IsInvertibleModule X M] (x : X) :
    Submodule k (Stacks.Bertini.globalSections k f M) where
  carrier := {s | x ∉ Stacks.Ample.nonvanishingLocus M (secA s)}
  add_mem' := by
    intro a b ha hb hx
    exact (Stacks.Ample.nonvanishingLocus_add_subset M (secA a) (secA b) hx).elim ha hb
  zero_mem' := by
    intro hx
    have : x ∈ Stacks.Ample.nonvanishingLocus M (0 : Γ(M, ⊤)) := hx
    simp at this
  smul_mem' := by
    intro c a ha
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul]
      intro hx
      have : x ∈ Stacks.Ample.nonvanishingLocus M (0 : Γ(M, ⊤)) := hx
      simp at this
    · have h := zeroLocus_smul M c hc a
      have h1 := (mem_zeroLocus_iff M (secA (c • a)) x)
      have h2 := (mem_zeroLocus_iff M (secA a) x)
      rw [h] at h1
      exact h1.1 ((h2.2 ha))

/-- A single point `x` is avoided by the general member of a base point free system. -/
theorem isGeneral_notMem_locus {M : X.Modules} [IsInvertibleModule X M] (V : LinSys f M)
    [FiniteDimensional k V] (hV : IsBaseFree V) (x : X) :
    IsGeneral (k := k) (V := V) (fun s => x ∉ locus s) := by
  obtain ⟨s, hsV, hsx⟩ := hV x
  let N : Submodule k V := (vanishAt (f := f) M x).comap V.subtype
  have hs' : (⟨s, hsV⟩ : V) ∉ N := fun h => hsx ((mem_zeroLocus_iff M s x).2 h)
  obtain ⟨φ, hφs, hφN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs' inferInstance
  refine (isGeneral_linearForm φ (fun h => hφs (by simp [h]))).mono ?_
  intro v hv hxv
  apply hv
  have : φ v ∈ N.map φ := ⟨v, (mem_zeroLocus_iff M _ x).1 hxv, rfl⟩
  rw [hφN] at this
  exact (Submodule.mem_bot k).1 this

/-- The general member of a nonzero linear system is a nonzero section. -/
theorem isGeneral_ne_zero {M : X.Modules} [IsInvertibleModule X M] (V : LinSys f M)
    [FiniteDimensional k V] (hV : IsBaseFree V) (hne : Nonempty X) :
    IsGeneral (k := k) (V := V) (fun s => sec s ≠ 0) := by
  obtain ⟨x⟩ := hne
  obtain ⟨s, hsV, hsx⟩ := hV x
  have hs0 : (⟨s, hsV⟩ : V) ≠ 0 := by
    intro h0
    apply hsx
    have : s = 0 := congrArg Subtype.val h0
    subst this
    refine (mem_zeroLocus_iff M (0 : Γ(M, ⊤)) x).2 ?_
    intro hx
    simp at hx
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ ⟨s, hsV⟩ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hs0 ((Module.forall_dual_apply_eq_zero_iff k _).1 hc)
  refine (isGeneral_linearForm φ (fun h => hφ (by simp [h]))).mono ?_
  intro v hv h0
  apply hv
  have h1 : (v : Stacks.Bertini.globalSections k f M) = 0 := h0
  have : v = 0 := Subtype.ext h1
  simp [this]

/-- **The good general member**: nonzero, irreducible zero locus, avoiding the finite set `S` of
closed points, meeting each `W ∈ Ws` in an irreducible set. -/
theorem isGeneral_good (h : NPVar X k f) {M : X.Modules} [IsInvertibleModule X M]
    (hM : Scheme.Modules.IsAmple X M) (V : LinSys f M) [FiniteDimensional k V] (hV : IsBaseFree V)
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) (S : Set X) (hS : S.Finite) (Ws : Set (Set X)) (hWs : Ws.Finite)
    (hW : ∀ W ∈ Ws, IsClosed W ∧ IsIrreducible W ∧ (2 : WithBot ℕ∞) ≤ topologicalKrullDim W) :
    IsGeneral (k := k) (V := V) (fun s => sec s ≠ 0 ∧ IsIrreducible (locus s) ∧
      Disjoint (locus s) S ∧ ∀ W ∈ Ws, IsIrreducible (W ∩ locus s)) := by
  haveI := h.isIntegral
  haveI := h.isProper
  haveI := h.charZero
  have h1 := isGeneral_ne_zero V hV ⟨(genericPoint X)⟩
  have h2 := bertini_irreducible_of_ample f hM V hV hdim
  have h3 : IsGeneral (k := k) (V := V) (fun s => ∀ x : S, x.1 ∉ locus s) :=
    haveI : Finite S := hS.to_subtype
    IsGeneral.forall_finite (fun x => isGeneral_notMem_locus V hV x.1)
  have h4 : IsGeneral (k := k) (V := V) (fun s => ∀ W : Ws, IsIrreducible (W.1 ∩ locus s)) :=
    haveI : Finite Ws := hWs.to_subtype
    IsGeneral.forall_finite (fun W => isGeneral_inter_irreducible h hM V hV W.1 (hW W.1 W.2))
  refine (((h1.and h2).and h3).and h4).mono ?_
  rintro s ⟨⟨⟨a, b⟩, c⟩, d⟩
  exact ⟨a, b, Set.disjoint_left.2 (fun x hx hxS => c ⟨x, hxS⟩ hx), fun W hW => d ⟨W, hW⟩⟩

end KLOS.Link.Lift

end
