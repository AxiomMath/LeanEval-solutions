module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.RatPtLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoheightClosed
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicWitnessCoh

set_option maxSynthPendingDepth 3

/-!
# `PicWitness`: base points lie on every member, and have codimension one on it
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}

/-- The range of the closed immersion `C_u ⟶ S` is the zero set of the section `s_u`. -/
theorem range_pencilZ (u : K) :
    Set.range (pencilZ L s₀ s₁ u gS).subschemeι = zeroSetOf L (pencilSec L s₀ s₁ u gS) := by
  rw [zeroSetOf_eq_supportSet']
  ext x
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  exact Iff.of_eq (congrArg (x ∈ ·) (Stacks.Chow.zeroSchemeOfSection S L _).range_subschemeι)

/-- Every base point lies on every member of the pencil. -/
theorem mem_zeroSetOf_pencilSec_of_base {x : S} (h0 : x ∈ zeroSetOf L s₀) (h1 : x ∈ zeroSetOf L s₁)
    (u : K) : x ∈ zeroSetOf L (pencilSec L s₀ s₁ u gS) := by
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  rw [mem_zeroSetOf_iff_of_basis _ _ e he a ha] at h0
  rw [mem_zeroSetOf_iff_of_basis _ _ e he b hb] at h1
  rw [mem_zeroSetOf_iff_of_basis _ _ e he (a + stalkAlg gS x u * b)]
  · exact Ideal.add_mem _ h0 (Ideal.mul_mem_left _ _ h1)
  · unfold pencilSec
    rw [map_add, Stacks.ModuleStalk.Γgerm_smul, ha, hb, add_smul, mul_smul]
    rfl

end

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}
  {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

/-- `U(k) ≠ ∅`: `U` is a nonempty open of `ℙ¹_k` (`Setting.nonempty`, `isOpenImmersion`) and `k` is
infinite (`CharZero`), so `U` has a `k`-rational point (alternatively: the infinite set of Néron-good
points, `neron_specialization`). -/
theorem ratPt_nonempty (P : GraphModel L s₀ s₁ gS r p V G J B hG) :
    Nonempty (RatPt (P.j ≫ P1.toSpec P.k)) := by
  haveI := P.instChar
  haveI : Infinite P.k := Infinite.of_injective ((↑) : ℕ → P.k) Nat.cast_injective
  haveI := P.setting.isOpenImmersion
  obtain ⟨x⟩ := P.setting.nonempty
  obtain ⟨a, ha⟩ := KLOS.Neron.Line.exists_sec_range_subset P.k P.j.opensRange ⟨⟨P.j x, x, rfl⟩⟩
  have hr : Set.range (KLOS.Neron.Line.sec P.k a) ⊆ Set.range P.j := by
    rwa [Scheme.Hom.coe_opensRange] at ha
  refine ⟨⟨IsOpenImmersion.lift P.j (KLOS.Neron.Line.sec P.k a) hr, ?_⟩⟩
  rw [← Category.assoc, IsOpenImmersion.lift_fac, KLOS.Neron.Line.sec_comp]

/-- A point `q` of a member `C_u` (`u ∈ G`) lying over a closed point `p_i` of the surface `S` has
codimension one in `C_u`: `C_u` is an integral scheme of dimension one, smooth over `K`
(`hG`), and `q` is closed in it (`p_i` is closed in `S`, `C_u ⟶ S` closed immersion). -/
theorem coheight_basePt (hdim : topologicalKrullDim S = 2)
    (hpc : ∀ i, IsClosed ({p i} : Set S)) (u : K)
    (hu : IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V)
    (q : pencilMember L s₀ s₁ u gS) (i : Fin r)
    (hq : (pencilZ L s₀ s₁ u gS).subschemeι q = p i) : Order.coheight q = 1 := by
  haveI := hu.2.2.1
  refine coheight_eq_one_of_smooth_closed ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) q ?_
  have hcl : IsClosed (Set.range (pencilZ L s₀ s₁ u gS).subschemeι) := (pencilZ L s₀ s₁ u gS).subschemeι.isClosedEmbedding.isClosed_range
  have hemb := (pencilZ L s₀ s₁ u gS).subschemeι.isClosedEmbedding
  rw [hemb.isClosed_iff_image_isClosed, Set.image_singleton, hq]
  exact hpc i

end

end KLOS.Lsim

end
