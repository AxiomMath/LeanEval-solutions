module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicClass
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenFibre2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.OpenBad

set_option maxSynthPendingDepth 3

/-!
# `PicOpen`: the open part `W₀ = W ∖ ∪ E_i ≅ V₀ ⊂ V`  (graph of `t = -s₀/s₁`)

The single geometric input for the localisation computation of `PicLoc`: away from the exceptional
divisors `E_i = closure {η_i}` the projection `W → V` is an open immersion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

/-- In an integral noetherian scheme, only finitely many codimension-one points lie outside a nonempty
open (they are generic points of components of the closed complement). -/
theorem codimOne_notMem_finite {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [TopologicalSpace.NoetherianSpace X] (U : X.Opens) (hU : (U : Set X).Nonempty) :
    {b : X | Order.coheight b = 1 ∧ b ∉ U}.Finite := by
  classical
  set Z : Set X := (U : Set X)ᶜ with hZ
  have hC : IsClosed Z := U.2.isClosed_compl
  haveI : TopologicalSpace.NoetherianSpace Z := inferInstance
  have hfin := (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := Z)).to_subtype
  have hgen : genericPoint X ∈ U := by
    obtain ⟨u0, hu0⟩ := hU
    exact (genericPoint_spec X).mem_open_set_iff U.2 |>.2 ⟨u0, Set.mem_univ _, hu0⟩
  have key : ∀ t : X, IsMax t → t ∈ Z → False := by
    intro t ht htZ
    have h0 : t ≤ genericPoint X := by
      show genericPoint X ⤳ t
      rw [specializes_iff_mem_closure, (genericPoint_spec X).def]; trivial
    have h1 : genericPoint X ≤ t := ht h0
    have h2 : genericPoint X ∈ closure {t} := specializes_iff_mem_closure.1 h1
    exact (hC.closure_subset_iff.2 (Set.singleton_subset_iff.2 htZ) h2) hgen
  let f : {b : X | Order.coheight b = 1 ∧ b ∉ U} → irreducibleComponents Z := fun b =>
    ⟨closure {(⟨b.1, b.2.2⟩ : Z)}, by
      refine ⟨isIrreducible_singleton.closure, fun T hT hle => ?_⟩
      have hT' : IsIrreducible (Subtype.val '' T) := hT.image _ continuous_subtype_val.continuousOn
      set t := hT'.genericPoint with ht
      have hgp : IsGenericPoint t (closure (Subtype.val '' T)) :=
        hT'.isGenericPoint_genericPoint_closure
      have hTZ : Subtype.val '' T ⊆ Z := by rintro _ ⟨x, -, rfl⟩; exact x.2
      have htZ : t ∈ Z := hC.closure_subset_iff.2 hTZ hgp.mem
      have hb : b.1 ∈ Subtype.val '' T :=
        ⟨_, hle (subset_closure rfl), rfl⟩
      have hbt : t ⤳ b.1 := by
        rw [specializes_iff_mem_closure, hgp.def]; exact subset_closure hb
      by_cases heq : t = b.1
      · intro x hx
        rw [closure_subtype]
        have : x.1 ∈ closure (Subtype.val '' T) := subset_closure ⟨x, hx, rfl⟩
        rw [← hgp.def, heq] at this
        simpa using this
      · exfalso
        have hle' : b.1 ≤ t := hbt
        have hlt : b.1 < t := lt_of_le_not_ge hle' (fun h => heq (Specializes.antisymm hbt h).eq)
        have h1 := Order.coheight_add_one_le hlt
        rw [b.2.1] at h1
        have h0 : Order.coheight t = 0 := by
          have : Order.coheight t + 1 ≤ 0 + 1 := by simpa using h1
          exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).1 this) bot_le
        exact key t (Order.coheight_eq_zero.1 h0) htZ⟩
  have hinj : Function.Injective f := by
    intro b b' h
    have h' : closure {(⟨b.1, b.2.2⟩ : Z)} = closure {(⟨b'.1, b'.2.2⟩ : Z)} := congrArg Subtype.val h
    have : Inseparable (⟨b.1, b.2.2⟩ : Z) ⟨b'.1, b'.2.2⟩ := by
      rw [inseparable_iff_closure_eq]; exact h'
    have e : (⟨b.1, b.2.2⟩ : Z).1 = (⟨b'.1, b'.2.2⟩ : Z).1 := congrArg (fun z : Z => z.1) this.eq
    exact Subtype.ext e
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)


/-- A finset of the codimension-one points outside a nonempty open. -/
theorem exists_finset_codimOne_notMem {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [TopologicalSpace.NoetherianSpace X] (U : X.Opens) (hU : (U : Set X).Nonempty) :
    ∃ F : Finset (CodimOne X), ∀ b : CodimOne X, b ∈ F ↔ b.1 ∉ U := by
  classical
  have hA := codimOne_notMem_finite U hU
  have hS : {b : CodimOne X | b.1 ∉ U}.Finite :=
    (hA.preimage (Subtype.val_injective.injOn)).subset fun b hb => ⟨b.2, hb⟩
  exact ⟨hS.toFinset, fun b => by simp⟩

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- **Open part of the graph closure** (geometric leaf).  Away from the exceptional divisors the graph
projection `W → V` is an open immersion: `W ∖ ∪ E_i ≅ V₀ := {x ∈ V : s₁(x) ≠ 0, -s₀/s₁(x) ∈ U₀}`
(on `s₁ ≠ 0` the section `t = -s₀/s₁` of `Γ → S` is determined by `x`; over `s₁ = 0` there are no points
of the affine chart, except over the base points; the points over `U₀ᶜ` are removed). -/
structure OpenData (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) where
  V0 : V.toScheme.Opens
  e : (P.W0 η).toScheme ≅ V0.toScheme
  he : (P.W0 η).ι ≫ P.πW = e.hom ≫ V0.ι
  /-- every codimension-one point of `V` outside `V₀` is a generic point of a component of `M_g`
  for an irreducible binary form `g`. -/
  bad_form : ∀ b : CodimOne V.toScheme, b.1 ∉ V0 → ∃ g : MvPolynomial (Fin 2) K,
    g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      IsMinPt (pencilFormZero L s₀ s₁ gS g) (V.ι b.1)

theorem exists_openData (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral V.toScheme] [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hη : EtaSpec P η)
    (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p) :
    Nonempty (OpenData P η) := by
  have hQ : ∀ w ∈ P.W0 η, graphOverToS L s₀ s₁ gS P.Uo w ∉ zeroSetOf L s₁ := by
    intro w hw h1
    have h0 : graphOverToS L s₀ s₁ gS P.Uo w ∈ zeroSetOf L s₀ :=
      graphToS_mem_zeroSetOf_zero ((graphToLine L s₀ s₁ gS ⁻¹ᵁ P.Uo).ι w) h1
    have hr : graphOverToS L s₀ s₁ gS P.Uo w ∈ Set.range p := hbase ▸ ⟨h0, h1⟩
    obtain ⟨i, hi⟩ := P.exists_eta_specializes η hη hpc hbase w hr
    exact (P.mem_W0_iff η w).1 hw i hi
  haveI := isOpenImmersion_graphOver_of_avoid P.Uo (P.W0 η) hQ
  haveI : IsOpenImmersion ((P.W0 η).ι ≫ P.πW) := by
    haveI : IsOpenImmersion (((P.W0 η).ι ≫ P.πW) ≫ V.ι) := by
      rw [Category.assoc, P.πW_ι]; infer_instance
    exact IsOpenImmersion.of_comp _ V.ι
  have hhe : (P.W0 η).ι ≫ P.πW =
      ((P.W0 η).ι ≫ P.πW).isoOpensRange.hom ≫ ((P.W0 η).ι ≫ P.πW).opensRange.ι := by simp
  exact ⟨⟨((P.W0 η).ι ≫ P.πW).opensRange, ((P.W0 η).ι ≫ P.πW).isoOpensRange, hhe,
    P.exists_bad_form η hη hpc hbase _ _ hhe⟩⟩


theorem genericPoint_mem_W0 (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) :
    genericPoint (graphOver L s₀ s₁ gS P.Uo) ∈ P.W0 η := by
  rw [GraphModel.mem_W0_iff]
  intro i hi
  have hmax : IsMax (η i).1 := by
    intro y hy
    have h1 : (η i).1 ⤳ genericPoint (graphOver L s₀ s₁ gS P.Uo) := hi
    have h2 : genericPoint (graphOver L s₀ s₁ gS P.Uo) ⤳ (η i).1 :=
      (genericPoint_spec _).specializes trivial
    have h3 : (η i).1 = genericPoint (graphOver L s₀ s₁ gS P.Uo) := (h1.antisymm h2).eq
    rw [h3]
    exact (genericPoint_spec _).specializes trivial
  have := (η i).2
  rw [Order.coheight_eq_zero.2 hmax] at this
  exact absurd this (by simp)



/-- The point `gen(W) ∈ W₀`. -/
def w0pt (P : GraphModel L s₀ s₁ gS r p V G J B hG) [IsIntegral (graphOver L s₀ s₁ gS P.Uo)]
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) : (P.W0 η).toScheme :=
  ⟨genericPoint (graphOver L s₀ s₁ gS P.Uo), genericPoint_mem_W0 P η⟩

namespace OpenData

variable {P : GraphModel L s₀ s₁ gS r p V G J B hG}
  [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsIntegral V.toScheme]
  {η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)} (od : OpenData P η)

include od in
theorem πW_w0 : P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) = (od.V0.ι (od.e.hom (w0pt P η))) := by
  have := congrArg (fun φ => φ (w0pt P η)) od.he
  exact this

include od in
/-- The graph projection `π_W` maps the generic point to the generic point. -/
theorem πW_generic : P.πW (genericPoint (graphOver L s₀ s₁ gS P.Uo)) = genericPoint V.toScheme := by
  rw [od.πW_w0]
  haveI : Nonempty (P.W0 η).toScheme := ⟨w0pt P η⟩
  haveI : Nonempty od.V0.toScheme := ⟨od.e.hom (w0pt P η)⟩
  have h1 : (P.W0 η).ι (genericPoint (P.W0 η).toScheme) = genericPoint (graphOver L s₀ s₁ gS P.Uo) :=
    genericPoint_eq_of_isOpenImmersion _
  have h2 : w0pt P η = genericPoint (P.W0 η).toScheme := by
    apply (P.W0 η).ι.isOpenEmbedding.injective
    rw [h1]; rfl
  rw [h2, genericPoint_eq_of_isOpenImmersion od.e.hom, genericPoint_eq_of_isOpenImmersion od.V0.ι]

end OpenData


/-- A codimension-one point of `W` outside `W₀` is one of the `η_i`. -/
theorem GraphModel.eq_eta_of_notMem_W0 (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    (η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)) (w : CodimOne (graphOver L s₀ s₁ gS P.Uo))
    (hw : w.1 ∉ P.W0 η) : ∃ i, w = η i := by
  rw [GraphModel.mem_W0_iff] at hw
  simp only [not_forall, not_not] at hw
  obtain ⟨i, hi⟩ := hw
  refine ⟨i, Subtype.ext ?_⟩
  by_contra hne
  have hle : w.1 ≤ (η i).1 := hi
  have hlt : w.1 < (η i).1 := lt_of_le_not_ge hle (fun h => hne (Specializes.antisymm hi h).eq.symm)
  have h1 := Order.coheight_add_one_le hlt
  rw [w.2, (η i).2] at h1
  exact absurd h1 (by norm_num)

namespace OpenData

variable {P : GraphModel L s₀ s₁ gS r p V G J B hG}
  {η : Fin r → CodimOne (graphOver L s₀ s₁ gS P.Uo)} (od : OpenData P η)

/-- A point of `W₀` maps into `V₀`. -/
theorem πW_mem_V0 (w : graphOver L s₀ s₁ gS P.Uo) (hw : w ∈ P.W0 η) : P.πW w ∈ od.V0 := by
  have := congrArg (fun φ => φ (⟨w, hw⟩ : (P.W0 η).toScheme)) od.he
  change P.πW w = od.V0.ι (od.e.hom ⟨w, hw⟩) at this
  rw [this]
  exact (od.e.hom ⟨w, hw⟩).2

/-- A codimension-one point of `W` over (a specialization of) a bad prime divisor is some `η_i`. -/
theorem eq_eta_of_bad (β : CodimOne V.toScheme) (hβ : β.1 ∉ od.V0)
    (w : CodimOne (graphOver L s₀ s₁ gS P.Uo)) (hw : β.1 ⤳ P.πW w.1) : ∃ i, w = η i := by
  apply P.eq_eta_of_notMem_W0 η w
  intro hmem
  exact hβ (hw.mem_open od.V0.2 (od.πW_mem_V0 w.1 hmem))

end OpenData

end

end KLOS.Lsim

end
