module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmoothAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmoothAuxPB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmoothAuxFlat

set_option maxSynthPendingDepth 3

/-!
# Generic smoothness of the graph closure: the pieces of `exists_smooth_open`

* `exists_smoothOver_of_rational_fibre` (standalone): a proper morphism `f` that is flat at the points
  over a field-valued point `σ` and has smooth fibre of relative dimension `n` over `σ` is smooth of
  relative dimension `n` over a neighbourhood of `σ`.
* `graphToLine_pullback_member`: the fibre of `Γ ⟶ 𝔸¹_K` over the rational point `u` is the member `C_u`.
* `graphToLine_flat_at`: `Γ ⟶ 𝔸¹_K` is flat at the points over `u ∈ G`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

instance (k : Type u) [Field k] : IsLocallyNoetherian (Line k) :=
  LocallyOfFiniteType.isLocallyNoetherian (Line.toSpec k)

/-- **Spreading of smoothness from a rational fibre.**  Let `f : X ⟶ Y` be proper, `Y` locally
noetherian, `σ : Spec F ⟶ Y` a field-valued point, `f` flat at every point over `σ`, and the fibre
`X ×_Y Spec F ⟶ Spec F` smooth of relative dimension `n`.  Then `f` is smooth of relative dimension
`n` over an open neighbourhood `Ω` of the image of `σ`.

Proof.  At a point `x` over `σ`, `f` is flat and the fibre is smooth of relative dimension `n`, so
`f` is smooth of relative dimension `n` on an open neighbourhood of `x` (flat + lfp + smooth fibre,
cf. `Smooth.of_smooth_fiberToSpecResidueField`, applied to a flat open neighbourhood).  The set `M`
of points of `X` having such a neighbourhood is open and contains `f⁻¹(σ)`; its complement is closed,
its image under the proper (closed) map `f` is closed and misses the image of `σ`; let `Ω` be the
complement of this image. -/
theorem exists_smoothOver_of_rational_fibre {n : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    [IsLocallyNoetherian Y] {F : Type u} [Field F] (σ : Spec (.of F) ⟶ Y)
    (hflat : ∀ (x : X) (s : Spec (.of F)), f.base x = σ.base s → (f.stalkMap x).hom.Flat)
    (hfib : SmoothOfRelativeDimension n (pullback.snd f σ)) :
    ∃ Ω : Y.Opens, (∀ s, σ.base s ∈ Ω) ∧ SmoothOver n f Ω := by
  haveI : LocallyOfFinitePresentation f := inferInstance
  have hsm : Smooth (pullback.snd f σ) := SmoothOfRelativeDimension.smooth n _
  refine exists_smoothOver_of_good_opens f σ ?_
  intro x s hx
  have hfs : Smooth (f.fiberToSpecResidueField (f.base x)) := by
    have := smooth_fiber_of_smooth_pullback f σ hsm s
    rwa [← hx] at this
  obtain ⟨m, V, hxV, hV⟩ := exists_goodOpen_of_formallySmooth_stalk f x
    (stalk_formallySmooth_of_flat_smooth_fiber f x (hflat x s hx) hfs)
  obtain rfl := good_dim_eq f σ hfib V hV x hxV s hx
  exact ⟨V, hxV, hV⟩

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- **The fibre of the graph closure over a rational point is the member.**  The pullback of
`Γ ⟶ 𝔸¹_K` along the rational point `u : Spec K ⟶ 𝔸¹_K` is the member `C_u = Z(s₀ + u s₁) ⊆ S`
(over `Spec K`).  (Base change of the zero scheme `Z(s₀ + t s₁) ⊆ 𝔸¹_S` of the section `s₀ + t s₁`
along `S ≅ 𝔸¹_S ×_{𝔸¹_K} Spec K ⟶ 𝔸¹_S`, where `t ↦ u`: the zero scheme of a section commutes with
base change, `resSec`.) -/
theorem graphToLine_pullback_member (u : K) :
    ∃ e : pullback (graphToLine L s₀ s₁ gS) (ratLine K u) ≅ pencilMember L s₀ s₁ u gS,
      e.hom ≫ (pencilZ L s₀ s₁ u gS).subschemeι ≫ gS = pullback.snd _ _ :=
  graphToLine_pullback_member_aux L s₀ s₁ gS u

/-- **Flatness of the graph closure over the members in `G`.**  For `u ∈ G`, `Γ ⟶ 𝔸¹_K` is flat at
every point over the rational point `u`.

Proof.  `S` is integral and `C_u` is smooth of dimension one (`hG`), so `s_u` does not vanish
identically near any point of `C_u` (otherwise `C_u` would contain a nonempty open of the
two-dimensional `S`), i.e. `s_u` is a non-zero-divisor in every local ring `𝒪_{S,x}` (a domain).  At
`w = (x, u)` the local ring of `Γ` is `𝒪_{𝔸¹_S,w}/(s₀ + t s₁)` and `t - u` is a non-zero-divisor
on it since `(t - u, s₀ + t s₁) = (t - u, s_u)` is a regular sequence; so it is torsion-free, hence
flat, over the dvr `K[t]_{(t - u)}`. -/
theorem graphToLine_flat_at (H : PencilHyp gS L s₀ s₁ r p V G J B) (u : K) (hu : u ∈ G)
    (w : graphZ L s₀ s₁) (s : Spec (.of K))
    (hw : (graphToLine L s₀ s₁ gS).base w = (ratLine K u).base s) :
    ((graphToLine L s₀ s₁ gS).stalkMap w).hom.Flat :=
  graphToLine_flat_at_aux H u hu w s hw

/-- **Generic smoothness of the graph closure.**  `Γ ⟶ 𝔸¹_K` is smooth of relative dimension one
over a nonempty open `Ω ⊆ 𝔸¹_K`.

Proof.  Pick `u ∈ G` (`Gᶜ` is finite and `K` is infinite).  The fibre of `Γ` over `u` is the member
`C_u` (`graphToLine_pullback_member`), smooth of relative dimension one over `K` by `hG`;
`Γ ⟶ 𝔸¹_K` is flat at its points (`graphToLine_flat_at`) and proper
(`isProjectiveMorphism_graphToLine`); apply `exists_smoothOver_of_rational_fibre`. -/
theorem exists_smooth_open (H : PencilHyp gS L s₀ s₁ r p V G J B) :
    ∃ Ω : (Line K).Opens, (Ω : Set (Line K)).Nonempty ∧
      SmoothOver 1 (graphToLine L s₀ s₁ gS) Ω := by
  haveI : CharZero K := H.hS.charZero
  obtain ⟨u, hu⟩ : G.Nonempty := by
    by_contra hG
    rw [Set.not_nonempty_iff_eq_empty] at hG
    have : Gᶜ = Set.univ := by rw [hG, Set.compl_empty]
    have h2 := H.hGcof
    rw [this, Set.finite_univ_iff] at h2
    haveI : Finite K := h2
    exact not_finite K
  haveI := H.isIntegral
  have hproj : IsProjectiveMorphism (graphToLine L s₀ s₁ gS) :=
    isProjectiveMorphism_graphToLine (isProjectiveMorphism_of_isProjectiveHom H.hS.proj) L s₀ s₁
  haveI := isProper_of_isProjectiveMorphism _ hproj
  obtain ⟨e, he⟩ := graphToLine_pullback_member (L := L) (s₀ := s₀) (s₁ := s₁) (gS := gS) u
  have hfib : SmoothOfRelativeDimension 1
      (pullback.snd (graphToLine L s₀ s₁ gS) (ratLine K u)) := by
    rw [← he]
    haveI := (smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1).respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1) e.hom _).2
      (H.hG u hu).2.2.1
  obtain ⟨Ω, hΩ, hsm⟩ := exists_smoothOver_of_rational_fibre (graphToLine L s₀ s₁ gS)
    (ratLine K u) (fun x s hx => graphToLine_flat_at H u hu x s hx) hfib
  exact ⟨Ω, ⟨_, hΩ (Classical.choice inferInstance)⟩, hsm⟩

end

end KLOS.Lsim

end
