module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.CodimTwoInvertibleClass

set_option maxSynthPendingDepth 3

/-!
# Ji, S0: class groups of `X'` and `X` (proof of `cl_graph_kernel`)

Let `p : X' ⟶ X` be a morphism of integral locally noetherian schemes which is an isomorphism over
a nonempty open `U ⊆ X` (`IsIso (p ∣_ U)`).  Then `p` identifies the function fields, preserves
the order of vanishing at the points over `U`, is injective on `p ⁻¹ U` and preserves `coheight`.
From these facts we prove `KLOS.Ji.cl_graph_kernel'` (statement of `cl_graph_kernel`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.GraphCl

section General

variable {X X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X']
  [IsLocallyNoetherian X'] (p : X' ⟶ X) (U : X.Opens) [Nonempty U] [IsIso (p ∣_ U)]

instance nonempty_preimage : Nonempty (p ⁻¹ᵁ U) :=
  ⟨(inv (p ∣_ U)) (Classical.arbitrary U)⟩

instance isIntegral_preimage : IsIntegral (p ⁻¹ᵁ U : Scheme.{u}) := inferInstance

instance isDominant_ι_preimage : IsDominant (p ⁻¹ᵁ U).ι :=
  Stacks.Chow.isDominant_of_isOpenImmersion _

instance isDominant_ι : IsDominant U.ι :=
  Stacks.Chow.isDominant_of_isOpenImmersion _

instance isDominant_restrict : IsDominant (p ∣_ U) := inferInstance

theorem ι_restrict_apply (y : (p ⁻¹ᵁ U : Scheme.{u})) :
    U.ι ((p ∣_ U) y) = p ((p ⁻¹ᵁ U).ι y) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]

/-- The identification `K(X) ≅ K(X')` induced by `p`, an isomorphism over `U`. -/
def fieldEquiv : X.functionField ≃+* X'.functionField :=
  ((Stacks.Chow.functionFieldEquiv_openImmersion U.ι).trans
    (Stacks.Chow.functionFieldEquiv_openImmersion (p ∣_ U))).trans
    (Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι).symm

theorem ord_fieldEquiv (g : X.functionField) (x' : X') (hx : p x' ∈ U) :
    X'.ord (fieldEquiv p U g) x' = X.ord g (p x') := by
  have hx' : x' ∈ p ⁻¹ᵁ U := hx
  set y : (p ⁻¹ᵁ U : Scheme.{u}) := ⟨x', hx'⟩ with hy
  have h1 : X'.ord (fieldEquiv p U g) ((p ⁻¹ᵁ U).ι y) =
      (p ⁻¹ᵁ U : Scheme.{u}).ord (Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι
        (fieldEquiv p U g)) y :=
    (Stacks.Chow.ord_functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι _ y).symm
  have h2 : Stacks.Chow.functionFieldEquiv_openImmersion (p ⁻¹ᵁ U).ι (fieldEquiv p U g) =
      Stacks.Chow.functionFieldEquiv_openImmersion (p ∣_ U)
        (Stacks.Chow.functionFieldEquiv_openImmersion U.ι g) := by
    simp [fieldEquiv]
  have h3 := Stacks.Chow.ord_functionFieldEquiv_openImmersion (p ∣_ U)
    (Stacks.Chow.functionFieldEquiv_openImmersion U.ι g) y
  have h4 := Stacks.Chow.ord_functionFieldEquiv_openImmersion U.ι g ((p ∣_ U) y)
  change X'.ord (fieldEquiv p U g) ((p ⁻¹ᵁ U).ι y) = X.ord g (p ((p ⁻¹ᵁ U).ι y))
  rw [h1, h2, h3, h4, ι_restrict_apply]

theorem fieldEquiv_ne_zero {g : X.functionField} (hg : g ≠ 0) : fieldEquiv p U g ≠ 0 := by
  simpa using hg

theorem coheight_eq (x' : X') (hx : p x' ∈ U) : coheight (p x') = coheight x' := by
  have hx' : x' ∈ p ⁻¹ᵁ U := hx
  set y : (p ⁻¹ᵁ U : Scheme.{u}) := ⟨x', hx'⟩ with hy
  have h5 := ι_restrict_apply p U y
  have e1 := coheight_eq_of_isOpenImmersion U.ι (x := (p ∣_ U) y)
  have e2 := coheight_eq_of_isOpenImmersion (p ⁻¹ᵁ U).ι (x := y)
  have e3 := coheight_eq_of_isOpenImmersion (p ∣_ U) (x := y)
  change coheight (p ((p ⁻¹ᵁ U).ι y)) = coheight ((p ⁻¹ᵁ U).ι y)
  rw [← h5, e1, e3, e2]

theorem injOn (x₁ x₂ : X') (h₁ : p x₁ ∈ U) (h₂ : p x₂ ∈ U) (h : p x₁ = p x₂) : x₁ = x₂ := by
  set y₁ : (p ⁻¹ᵁ U : Scheme.{u}) := ⟨x₁, h₁⟩
  set y₂ : (p ⁻¹ᵁ U : Scheme.{u}) := ⟨x₂, h₂⟩
  have h5 := ι_restrict_apply p U
  have : (p ∣_ U) y₁ = (p ∣_ U) y₂ := by
    apply U.ι.isOpenEmbedding.injective
    rw [h5, h5]
    exact h
  have e : ∀ y, (inv (p ∣_ U)) ((p ∣_ U) y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; simp
  have hy : y₁ = y₂ := by rw [← e y₁, ← e y₂, this]
  exact congrArg (p ⁻¹ᵁ U).ι hy

theorem exists_preimage (x : X) (hx : x ∈ U) : ∃ x' : X', p x' = x := by
  set z : (U : Scheme.{u}) := ⟨x, hx⟩
  set y := (inv (p ∣_ U)) z
  have h5 := ι_restrict_apply p U y
  refine ⟨(p ⁻¹ᵁ U).ι y, ?_⟩
  rw [← h5]
  have : (p ∣_ U) y = z := by
    change (p ∣_ U) ((inv (p ∣_ U)) z) = z
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; simp
  rw [this]
  rfl

end General

end KLOS.Ji.GraphCl

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

variable [Stacks.Ample.IsInvertibleModule X L]

variable {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- **(b) Class groups of `X'` and `X`** (Ji Lemma 3.3): see `cl_graph_kernel`. -/
theorem cl_graph_kernel' [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X']
    [IsLocallyNoetherian X'] (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ)) :
    (∀ D : Div X', IsPrincipal X' D → IsPrincipal X (pushDiv p D)) ∧
    (∀ D : Div X, ∃ D' : Div X', pushDiv p D' = D) ∧
    (∀ D : Div X', IsPrincipal X (pushDiv p D) →
      ∃ F : Div X', (∀ i', F i' ≠ 0 → IsExceptional σ p i') ∧ IsPrincipal X' (D - F)) := by
  have hBc : ∀ x : X, coheight x = 1 → x ∈ baseFreeOpen σ := fun x hx hxB => by
    have := hB.2 x hxB
    rw [hx] at this
    exact absurd this (by decide)
  have hiso := hG.isIso_over
  by_cases hne : Nonempty (baseFreeOpen σ)
  swap
  · refine ⟨fun D _ => ⟨1, one_ne_zero, fun x => absurd ⟨⟨x.1, hBc x.1 x.2⟩⟩ hne⟩,
      fun D => ⟨fun _ => 0, funext fun x => absurd ⟨⟨x.1, hBc x.1 x.2⟩⟩ hne⟩,
      fun D _ => ⟨D, fun i' _ => ?_, by rw [sub_self]; exact IsPrincipal.zero⟩⟩
    by_contra h
    exact hne ⟨⟨p i'.1, h⟩⟩
  -- the general API, specialised to `U = X ∖ B`
  set U := baseFreeOpen σ with hU
  have hmem : ∀ x : X, x ∈ U ↔ x ∉ baseLocus σ := fun x => Iff.rfl
  have push : ∀ (D : Div X') (i' : CodimOne X') (hi : p i'.1 ∈ U)
      (hc : coheight (p i'.1) = 1), pushDiv p D ⟨p i'.1, hc⟩ = D i' := by
    intro D i' hi hc
    have h : ∃ i'' : CodimOne X', p i''.1 = (⟨p i'.1, hc⟩ : CodimOne X).1 := ⟨i', rfl⟩
    unfold pushDiv
    rw [dif_pos h]
    congr 1
    refine Subtype.ext (GraphCl.injOn p U _ _ ?_ hi h.choose_spec)
    rw [h.choose_spec]; exact hi
  have pre : ∀ x : CodimOne X, ∃ i' : CodimOne X', p i'.1 = x.1 := by
    intro x
    obtain ⟨x', hx'⟩ := GraphCl.exists_preimage p U x.1 (hBc x.1 x.2)
    refine ⟨⟨x', ?_⟩, hx'⟩
    rw [← GraphCl.coheight_eq p U x' (by rw [hx']; exact hBc x.1 x.2), hx']
    exact x.2
  refine ⟨?_, ?_, ?_⟩
  · rintro D ⟨f', hf0, hf⟩
    refine ⟨(GraphCl.fieldEquiv p U).symm f', by simpa using hf0, fun x => ?_⟩
    obtain ⟨i', hi'⟩ := pre x
    have hx : p i'.1 ∈ U := by rw [hi']; exact hBc x.1 x.2
    obtain ⟨x, hxx⟩ := x
    simp only at hi' ⊢
    subst hi'
    rw [push D i' hx hxx, ← hf i']
    rw [← GraphCl.ord_fieldEquiv p U _ i'.1 hx]
    simp
  · intro D
    refine ⟨fun i' => if hc : coheight (p i'.1) = 1 then D ⟨p i'.1, hc⟩ else 0, funext fun x => ?_⟩
    obtain ⟨i', hi'⟩ := pre x
    have hx : p i'.1 ∈ U := by rw [hi']; exact hBc x.1 x.2
    obtain ⟨x, hxx⟩ := x
    simp only at hi'
    subst hi'
    rw [push _ i' hx hxx]
    simp [hxx]
  · rintro D ⟨g, hg0, hg⟩
    refine ⟨fun i' => D i' - X'.ord (GraphCl.fieldEquiv p U g) i'.1, fun i' hi' => ?_,
      ⟨GraphCl.fieldEquiv p U g, GraphCl.fieldEquiv_ne_zero p U hg0, fun x => ?_⟩⟩
    · by_contra hexc
      have hx : p i'.1 ∈ U := (hmem _).2 hexc
      have hc : coheight (p i'.1) = 1 := by rw [GraphCl.coheight_eq p U _ hx]; exact i'.2
      apply hi'
      beta_reduce
      rw [GraphCl.ord_fieldEquiv p U g _ hx, hg ⟨p i'.1, hc⟩, push D i' hx hc]
      simp
    · simp

end KLOS.Ji

end
