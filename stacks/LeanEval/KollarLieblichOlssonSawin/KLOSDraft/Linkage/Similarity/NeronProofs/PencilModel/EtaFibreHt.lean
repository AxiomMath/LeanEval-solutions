module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHtDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHtPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHtLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHtNon

set_option maxSynthPendingDepth 3

/-!
# `EtaFibreHt`: the fibre of `W ⟶ S` over a base point `p_i` and its generic point `η_i`

`Γ ⊂ 𝔸¹_S` is the zero scheme of `s₀ + t s₁`; over a base point `p_i` both `s₀, s₁` vanish, so the
fibre of `Γ` over `p_i` is the whole line `𝔸¹_{κ(p_i)}`, and the fibre of `W = Γ|_{U₀}` is the open
part of it over `U₀ ⊂ 𝔸¹_K`.  It is irreducible, closed, and its generic point has coheight one in `W`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

variable [IsIntegral S] [IsLocallyNoetherian S] [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- The generic point of the fibre of `W` over `p i` has coheight one in `W` (note: `Order.coheight`
on a scheme is the HEIGHT: chains of generizations, `x ≤ y ↔ y ⤳ x`, so this says the fibre is a prime
divisor).  The fibre is an open subscheme of `𝔸¹_{κ(p_i)}`, of dimension one, `W` has dimension two and
is of finite type over the field `K` (dimension formula `ht x + dim closure x = dim W`), and the
fibre is not all of `W`. -/
theorem GraphModel.coheight_generic_fibreSet (P : GraphModel L s₀ s₁ gS r p V G J B hG) (i : Fin r)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)]
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (η : graphOver L s₀ s₁ gS P.Uo) (hη : closure {η} = P.fibreSet i) :
    Order.coheight η = 1 := by
  haveI : IrreducibleSpace (graphOver L s₀ s₁ gS P.Uo) := inferInstance
  haveI : Nonempty (graphOver L s₀ s₁ gS P.Uo) := inferInstance
  have hz : ∀ j, p j ∈ zeroSetOf L s₀ ∧ p j ∈ zeroSetOf L s₁ := fun j => by
    have : p j ∈ zeroSetOf L s₀ ∩ zeroSetOf L s₁ := hbase ▸ ⟨j, rfl⟩
    exact this
  -- two points of `U₀`
  obtain ⟨w, -⟩ := P.exists_pt_ne (p i)
  obtain ⟨hθ₀, θ₁, hθ₁, hne⟩ := exists_ne_generic_mem P.Uo ⟨graphOverToLine L s₀ s₁ gS P.Uo w, w.2⟩
  obtain ⟨w₀, hw₀S, hw₀L⟩ := exists_pt_graphOver (gS := gS) P.Uo (hz i).1 (hz i).2 hθ₀
  obtain ⟨w₁, hw₁S, hw₁L⟩ := exists_pt_graphOver (gS := gS) P.Uo (hz i).1 (hz i).2 hθ₁
  have hw₀ : w₀ ∈ closure {η} := hη ▸ hw₀S
  have hw₁ : w₁ ∈ closure {η} := hη ▸ hw₁S
  set lineW := graphOverToLine L s₀ s₁ gS P.Uo with hlineW
  have h1 : η ⤳ w₀ := specializes_iff_mem_closure.2 hw₀
  have h2 : lineW η ⤳ lineW w₀ := h1.map lineW.continuous
  rw [hw₀L] at h2
  have h3 : genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) ⤳ lineW η :=
    (genericPoint_spec _).specializes (Set.mem_univ _)
  have hηL : lineW η = genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) := (h2.antisymm h3).eq
  have hηw₁ : w₁ ≠ η := by
    intro h; apply hne; rw [← hw₁L, h, hηL]
  letI := specializationOrder (graphOver L s₀ s₁ gS P.Uo)
  have hlt1 : w₁ < η := by
    refine lt_of_le_of_ne ?_ hηw₁
    exact specializes_iff_mem_closure.2 hw₁
  have hlow : (1 : ℕ∞) ≤ Order.height η := by
    exact le_trans le_add_self (Order.height_add_one_le hlt1)
  -- `η` is not the generic point
  obtain ⟨w', hw'⟩ := P.exists_pt_ne (p i)
  have hg : genericPoint (graphOver L s₀ s₁ gS P.Uo) ≠ η := by
    intro h
    apply hw'
    have : w' ∈ closure {η} := by
      rw [← h, (genericPoint_spec _).def]; trivial
    rw [hη] at this
    exact this
  have hlt2 : η < genericPoint (graphOver L s₀ s₁ gS P.Uo) := by
    refine lt_of_le_of_ne ?_ hg.symm
    exact (genericPoint_spec _).specializes (Set.mem_univ _)
  have hlow2 : (1 : ℕ∞) ≤ Order.coheight η := by
    exact le_trans le_add_self (Order.coheight_add_one_le hlt2)
  -- dimension formula
  have hdim := P.topologicalKrullDim_W
  haveI := P.smooth_W_two
  haveI : LocallyOfFiniteType (graphOverToLine L s₀ s₁ gS P.Uo ≫
      (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) := by
    have := SmoothOfRelativeDimension.smooth 2 (graphOverToLine L s₀ s₁ gS P.Uo ≫
      (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)))
    infer_instance
  have hform := KLOS.height_add_coheight_eq (X := graphOver L s₀ s₁ gS P.Uo) (k := K)
    (f := graphOverToLine L s₀ s₁ gS P.Uo ≫ (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))) η
  rw [hdim] at hform
  have h2' : Order.height η + Order.coheight η = 2 := by
    have : ((Order.height η + Order.coheight η : ℕ∞) : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]; exact hform.symm
    exact WithBot.coe_injective this
  have h3' : 1 + Order.coheight η ≤ 1 + 1 := by
    calc 1 + Order.coheight η ≤ Order.height η + Order.coheight η := add_le_add_left hlow _
      _ = 1 + 1 := by rw [h2']; norm_num
  have hle : Order.coheight η ≤ 1 := (ENat.add_le_add_iff_left (by simp)).1 h3'
  exact le_antisymm hle hlow2

end

end KLOS.Lsim

end
