module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.PicRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Bertini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Principle
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2c
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2e

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ji, (V2a), second proof: `exists_function_vertical_relation`

Proof of `KLOS.Ji.exists_function_vertical_relation` (stated in `KernelB2.lean`) under the name
`KLOS.Ji.exists_function_vertical_relation_core`.  The prime divisor `Δ = closure {y}` of `ℙᵐ` is
`V₊(F)` (`KernelB2V2a`); on the open set `U = X ∖ B` the graph map `φ` pulls `x_j/x_a` back to the
ratio `σ_j/σ_a` (`KernelB2V2c*`), and `g = φ^*(F/x_a^d)` has divisor `φ^*Δ - d · div σ_a`
(`KernelB2V2e`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

namespace V2

/-- Two codimension-one points, one in the closure of the other, coincide. -/
theorem eq_of_mem_closure_of_coheight {Y : Scheme.{u}} {a b : Y} (ha : coheight a = 1)
    (hb : coheight b = 1) (h : b ∈ closure {a}) : a = b := by
  by_contra hne
  have hle : a ⤳ b := specializes_iff_mem_closure.2 h
  have hlt : b < a := lt_of_le_not_ge hle (fun h' => hne (hle.antisymm h').eq)
  have := Order.coheight_add_one_le hlt
  rw [ha, hb] at this
  norm_num at this

end V2

section Main

open CategoryTheory.Limits KLOS.Neron

variable {X : Scheme.{u}} {k : Type u} [Field k]
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {f : X ⟶ Spec (.of k)} {m : ℕ}
  {σ : Fin (m + 1) → Γ(L, ⊤)} {X' : Scheme.{u}} {p : X' ⟶ X}
  {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))}

/-- Over `U = X ∖ B`, `q` is `φ ∘ (p|_U)`. -/
theorem V2_q_apply [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    (hG : IsGraphClosure σ f X' p q) (w : (p ⁻¹ᵁ baseFreeOpen σ : Scheme.{u})) :
    q ((p ⁻¹ᵁ baseFreeOpen σ).ι w) = graphMap σ f ((p ∣_ baseFreeOpen σ) w) := by
  haveI := hG.isIso_over
  have e1 : (inv (p ∣_ baseFreeOpen σ)) ((p ∣_ baseFreeOpen σ) w) = w := by
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl
  have := congrArg (fun g => g ((p ∣_ baseFreeOpen σ) w)) hG.compat
  simp only [Scheme.Hom.comp_apply, e1] at this
  exact this

/-- **(V2a) The geometric core of (V2): a rational function on `X'` cutting out a multiple of `Γ`
modulo a hyperplane section** (second proof, see `KernelB2.exists_function_vertical_relation`). -/
theorem exists_function_vertical_relation_core [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral X'] [IsLocallyNoetherian X']
    (hX : NPVar X k f) (hG : IsGraphClosure σ f X' p q) (hB : IsCodimTwo (baseLocus σ))
    (x : CodimOne X') (y : projectiveSpaceOver m (Spec (.of k))) (hy : coheight y = 1)
    (hxy : closure {x.1} = q ⁻¹' closure {y}) :
    ∃ H₀ : Div X, HasDivClass L H₀ ∧ ∃ (n : ℕ) (a : ℤ) (g : X'.functionField), 0 < n ∧ g ≠ 0 ∧
      ∀ (x' : CodimOne X') (i : CodimOne X), p x'.1 = i.1 →
        X'.ord g x'.1 = (n : ℤ) * primeDiv x x' - a * H₀ i := by
  classical
  haveI := hG.isIso_over
  have hiU : ∀ i : CodimOne X, i.1 ∈ (baseFreeOpen σ : Set X) := by
    intro i h
    have := hB.2 i.1 h
    rw [i.2] at this
    norm_num at this
  have hne : Nonempty (baseFreeOpen σ) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : genericPoint X ∈ baseLocus σ := by
      by_contra h
      exact hne.false ⟨genericPoint X, h⟩
    have := hB.2 _ h1
    have h0 : coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.2 (fun b hb => (genericPoint_specializes b).antisymm
        (hb : _ ≤ _) |>.le)
    rw [h0] at this
    norm_num at this
  haveI := hne
  -- the hypersurface `Δ = V₊(F)`
  have hz0 : coheight ((V2.pnE k m).inv y) = 1 := by
    rw [coheight_eq_of_isOpenImmersion (V2.pnE k m).inv]; exact hy
  obtain ⟨d, F, hd, hFh, hF⟩ := V2.exists_form_of_coheight_one ((V2.pnE k m).inv y) hz0
  have hFpt : ∀ u : (baseFreeOpen σ : Scheme.{u}),
      F ∈ V2.pt (V2.piota σ f) u ↔ graphMap σ f u ∈ closure {y} := by
    intro u
    have h1 := hF ((V2.pnE k m).inv (graphMap σ f u))
    have h2 : V2.pt (V2.piota σ f) u = ((V2.pnE k m).inv (graphMap σ f u)).asHomogeneousIdeal.toIdeal := by
      unfold V2.pt V2.piota
      rfl
    rw [h2, ← h1, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure,
      Topology.IsInducing.specializes_iff (V2.pnE k m).inv.isOpenEmbedding.isInducing]
  -- generic points
  haveI : Nonempty (p ⁻¹ᵁ baseFreeOpen σ) := GraphCl.nonempty_preimage p (baseFreeOpen σ)
  have hπη : (p ∣_ baseFreeOpen σ) (genericPoint ((p ⁻¹ᵁ baseFreeOpen σ : X'.Opens) : Scheme.{u})) =
      genericPoint (baseFreeOpen σ : Scheme.{u}) := by
    have h1 := (genericPoint_spec ((p ⁻¹ᵁ baseFreeOpen σ : X'.Opens) : Scheme.{u})).image
      (p ∣_ baseFreeOpen σ).continuous
    have hsurj : Function.Surjective (p ∣_ baseFreeOpen σ) := by
      intro z
      refine ⟨(inv (p ∣_ baseFreeOpen σ)) z, ?_⟩
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    rw [Set.image_univ, Set.range_eq_univ.2 hsurj, closure_univ] at h1
    exact h1.eq (genericPoint_spec _)
  have hFgen : F ∉ V2.pt (V2.piota σ f) (genericPoint (baseFreeOpen σ : Scheme.{u})) := by
    intro hmem
    rw [hFpt, ← hπη, ← V2_q_apply hG, V2.ι_genericPoint (p ⁻¹ᵁ baseFreeOpen σ)] at hmem
    have h2 : genericPoint X' ∈ closure {x.1} := by rw [hxy]; exact hmem
    have h3 : x.1 = genericPoint X' :=
      (specializes_iff_mem_closure.2 h2).antisymm (genericPoint_specializes _) |>.eq
    have h4 : coheight x.1 = 0 := by
      rw [h3]
      exact Order.coheight_eq_zero.2 (fun b hb => ((genericPoint_specializes b).antisymm hb).le)
    rw [x.2] at h4
    exact one_ne_zero h4
  obtain ⟨a, g', hg'0, hga, hcore⟩ := V2.core_X (f := f) σ F hFh hFgen
  have hH : HasDivClass L (fun i : CodimOne X => KLOS.Lsim.ordAt L (KLOS.Lsim.genVal L (σ a)) i.1) :=
    KLOS.ODB.hasDivClass_ordAt L hga
  -- the key equivalence
  have key : ∀ (x' : CodimOne X') (i : CodimOne X), p x'.1 = i.1 →
      (F ∈ V2.pt (V2.piota σ f) (⟨i.1, hiU i⟩ : (baseFreeOpen σ : Scheme.{u})) ↔ x'.1 = x.1) := by
    intro x' i hp
    have hx'U : x'.1 ∈ p ⁻¹ᵁ baseFreeOpen σ := by
      show p x'.1 ∈ baseFreeOpen σ
      rw [hp]; exact hiU i
    set w : (p ⁻¹ᵁ baseFreeOpen σ : Scheme.{u}) := ⟨x'.1, hx'U⟩ with hw
    have hπw : (p ∣_ baseFreeOpen σ) w = (⟨i.1, hiU i⟩ : (baseFreeOpen σ : Scheme.{u})) := by
      apply (baseFreeOpen σ).ι.isOpenEmbedding.injective
      rw [GraphCl.ι_restrict_apply p (baseFreeOpen σ) w]
      exact hp
    refine (hFpt _).trans ?_
    rw [← hπw, ← V2_q_apply hG w]
    show q x'.1 ∈ closure {y} ↔ x'.1 = x.1
    have h1 : q x'.1 ∈ closure {y} ↔ x'.1 ∈ closure {x.1} := by rw [hxy]; rfl
    rw [h1]
    constructor
    · intro h; exact (V2.eq_of_mem_closure_of_coheight x.2 x'.2 h).symm
    · intro h; rw [h]; exact subset_closure rfl
  have hcoh : ∀ i : CodimOne X,
      coheight ((baseFreeOpen σ).ι (⟨i.1, hiU i⟩ : (baseFreeOpen σ : Scheme.{u}))) = 1 :=
    fun i => i.2
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℕ, 0 < n ∧ ∀ (x' : CodimOne X') (i : CodimOne X), p x'.1 = i.1 →
      x'.1 = x.1 →
      (n : ℤ) = X.ord g' i.1 + d * KLOS.Lsim.ordAt L (KLOS.Lsim.genVal L (σ a)) i.1 := by
    by_cases hx : ∃ i₀ : CodimOne X, p x.1 = i₀.1
    · obtain ⟨i₀, hi₀⟩ := hx
      have hpos : 0 < X.ord g' i₀.1 + d * KLOS.Lsim.ordAt L (KLOS.Lsim.genVal L (σ a)) i₀.1 :=
        (hcore ⟨i₀.1, hiU i₀⟩ (hcoh i₀)).2 ((key x i₀ hi₀).2 rfl)
      refine ⟨(X.ord g' i₀.1 + d * KLOS.Lsim.ordAt L (KLOS.Lsim.genVal L (σ a)) i₀.1).toNat,
        by omega, ?_⟩
      intro x' i hp hxx
      have hii : i = i₀ := Subtype.ext (by rw [← hp, ← hi₀, hxx])
      subst hii
      exact Int.toNat_of_nonneg hpos.le
    · exact ⟨1, one_pos, fun x' i hp hxx => absurd ⟨i, by rw [← hp, hxx]⟩ hx⟩
  refine ⟨_, hH, n, d, GraphCl.fieldEquiv p (baseFreeOpen σ) g', hn0,
    GraphCl.fieldEquiv_ne_zero p _ hg'0, ?_⟩
  intro x' i hp
  have hx'U : p x'.1 ∈ baseFreeOpen σ := hp ▸ hiU i
  rw [GraphCl.ord_fieldEquiv p (baseFreeOpen σ) g' x'.1 hx'U, hp]
  by_cases hxx : x'.1 = x.1
  · have hxe : x' = x := Subtype.ext hxx
    have hprim : primeDiv x x' = 1 := by rw [hxe]; simp [primeDiv]
    have h := hn x' i hp hxx
    rw [hprim]
    simp only [mul_one]
    linarith
  · have hxe : x' ≠ x := fun h => hxx (congrArg Subtype.val h)
    have hprim : primeDiv x x' = 0 := by simp [primeDiv, Pi.single_eq_of_ne hxe]
    have hnF : F ∉ V2.pt (V2.piota σ f) (⟨i.1, hiU i⟩ : (baseFreeOpen σ : Scheme.{u})) :=
      fun h => hxx ((key x' i hp).1 h)
    have h := (hcore ⟨i.1, hiU i⟩ (hcoh i)).1 hnF
    have h' : X.ord g' i.1 + d * KLOS.Lsim.ordAt L (KLOS.Lsim.genVal L (σ a)) i.1 = 0 := h
    rw [hprim]
    simp only [mul_zero, zero_sub]
    linarith

end Main

end KLOS.Ji

end
