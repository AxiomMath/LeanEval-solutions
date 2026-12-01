module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.KModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGraph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadWire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadZeroPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadPolyB

set_option maxSynthPendingDepth 3

/-!
# Wiring of `exists_kModel`

`kModel_core`: from a spreading out `X ≅ X₀ ×_{𝔸¹_k} 𝔸¹_K` of the graph closure `X = Γ` to a
subfield `k` containing `Gᶜ ∪ {u_j}`, produce the `KModel`.  `U₀` is the intersection of the
good open `Ω₀ ⊆ 𝔸¹_k` (smooth with connected geometric fibres) and the complement of the finitely
many `k`-points of `Gᶜ ∪ {u_j}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

open scoped Polynomial

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

theorem kModel_core (H : PencilHyp gS L s₀ s₁ r p V G J B)
    (Pj : J → K[X]) (hPj0 : ∀ j, Pj j ≠ 0)
    (hPj : ∀ (j : J) (w : graphZ L s₀ s₁), (graphToS L s₀ s₁).base w = (B j).1 →
      (graphToLine L s₀ s₁ gS).base w ∉ (Line K).basicOpen (polyAtCoord (Pj j)))
    {k : Type u} [Field k] [Algebra k K] [CharZero k] (fg : Algebra.EssFiniteType ℚ k)
    (hsubG : Gᶜ ⊆ Set.range (algebraMap k K))
    (hsubP : ∀ j n, (Pj j).coeff n ∈ Set.range (algebraMap k K))
    {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ Line k) (hproj₀ : IsProjectiveMorphism f₀)
    (Ψ : graphZ L s₀ s₁ ≅ pullback f₀ (lineBC k K))
    (hΨ : Ψ.hom ≫ pullback.snd f₀ (lineBC k K) = graphToLine L s₀ s₁ gS) :
    Nonempty (KModel L s₀ s₁ gS r p V G J B) := by
  set f := graphToLine L s₀ s₁ gS with hf
  -- smoothness over a nonempty open of `𝔸¹_K`, transported to `pr₂`
  obtain ⟨ΩK, hΩKne, hΩKsm⟩ := exists_smooth_open H
  have hΩKsm' : SmoothOver 1 (pullback.snd f₀ (lineBC k K)) ΩK :=
    (smoothOver_iso Ψ _ ΩK).1 (hΨ ▸ hΩKsm)
  obtain ⟨Ω₀, hΩ₀ne, hΩ₀sm⟩ := exists_smooth_open_of_baseChange f₀ hproj₀ ΩK hΩKne hΩKsm'
  have hgenK : ∀ (E : Type u) [Field E] (y : Spec (.of E) ⟶ Line K),
      (∀ x, y.base x = genericPoint (Line K)) →
        ConnectedSpace (pullback (pullback.snd f₀ (lineBC k K)) y : Scheme.{u}) :=
    fun E _ y hy => (connected_pullback_iso Ψ _ y).1 (hΨ ▸ generic_geomConn H E y hy)
  have hgen₀ := generic_conn_of_baseChange f₀ hgenK
  have hconn₀ := connOver_of_generic f₀ hproj₀ Ω₀ hΩ₀ne hΩ₀sm hgen₀
  -- the polynomials `P̃_j ∈ k[X]` with `P̃_j.map = P_j`
  have hlift : ∀ j, ∃ Pt : k[X], Pt.map (algebraMap k K) = Pj j := fun j =>
    (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (Pj j)).2 (hsubP j))
  choose Pt hPt using hlift
  have hPt0 : ∀ j, Pt j ≠ 0 := fun j h => hPj0 j (by rw [← hPt j, h, Polynomial.map_zero])
  -- remove the zeros of `X - a` (`a ↦ Gᶜ`) and of the `P̃_j`
  set A : Set k := algebraMap k K ⁻¹' Gᶜ with hAdef
  have hA : A.Finite := H.hGcof.preimage (algebraMap k K).injective.injOn
  set Fs : Set k[X] := (fun a => Polynomial.X - Polynomial.C a) '' A ∪ Set.range Pt with hFs
  have hFsfin : Fs.Finite := (hA.image _).union (Set.finite_range Pt)
  have hFs0 : ∀ f ∈ Fs, f ≠ 0 := by
    rintro f (⟨a, -, rfl⟩ | ⟨j, rfl⟩)
    · exact Polynomial.X_sub_C_ne_zero a
    · exact hPt0 j
  set U₀ : (Line k).Opens := Ω₀ ⊓ ⟨(zeroPts Fs)ᶜ, (isClosed_zeroPts Fs hFsfin).isOpen_compl⟩
    with hU₀
  have hne : (U₀ : Set (Line k)).Nonempty :=
    ⟨genericPoint (Line k), genericPoint_mem_of_nonempty Ω₀ hΩ₀ne,
      genericPoint_notMem_zeroPts Fs hFs0⟩
  have hsm : SmoothOver 1 f₀ U₀ := smoothOver_mono inf_le_left hΩ₀sm
  have hconn : ConnOver f₀ U₀ := connOver_mono inf_le_left hconn₀
  have hU₀A : ∀ x ∈ U₀, x ∉ zeroPts Fs := fun x hx => hx.2
  obtain ⟨eU, h1, h2, hrat⟩ := glue_eU (K := K) U₀
  obtain ⟨e, he⟩ := glue_e f₀ U₀ f Ψ hΨ eU h1 h2
  have hsmK : SmoothOver 1 f (glueUo K U₀) := glue_smooth f₀ U₀ f Ψ hΨ hsm
  have hrange : Set.range (e.hom ≫ graphOverToS L s₀ s₁ gS (glueUo K U₀)).base ⊆
      Set.range V.ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact graphOver_range_subset_V H (glueUo K U₀) hsmK _
  refine ⟨{
    k := k
    fg := fg
    U := U₀.toScheme
    T := (f₀ ⁻¹ᵁ U₀).toScheme
    j := glueJ U₀
    π := f₀ ∣_ U₀
    setting := glue_setting f₀ U₀ hne hproj₀ hsm hconn
    Uo := glueUo K U₀
    eU := eU
    eU_over := h1
    e := e
    e_compat := he
    π₁ := IsOpenImmersion.lift V.ι (e.hom ≫ graphOverToS L s₀ s₁ gS (glueUo K U₀)) hrange
    π₁_e := IsOpenImmersion.lift_fac _ _ _
    smooth_W := hsmK
    avoid_B := ?_
    rat_mem := ?_ }⟩
  · intro jj w hw
    have hwU : (lineBC k K).base ((graphToLine L s₀ s₁ gS).base w.1) ∈ U₀ := w.2
    refine hU₀A _ hwU (lineBC_mem_zeroPts (Pt jj) Fs (Or.inr ⟨jj, rfl⟩) _ ?_)
    rw [hPt jj]
    exact hPj jj w.1 hw
  · intro u
    obtain ⟨a, ha1, ha2⟩ := hrat u
    refine ⟨algebraMap k K a, by rw [ha2, ratLine_appTop_coord], ?_⟩
    by_contra hGa
    have hmem : (U₀.ι.base ((u.1).base (default : Spec (.of k)))) ∈ U₀ :=
      ((u.1).base default).2
    have hrl := ratLine_mem_zeroPts a Fs (Or.inl ⟨a, hGa, rfl⟩) default
    refine hU₀A _ hmem ?_
    have := congrArg (fun φ => φ.base default) ha1
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this
    rw [this]
    exact hrl

end KLOS.Lsim

end
