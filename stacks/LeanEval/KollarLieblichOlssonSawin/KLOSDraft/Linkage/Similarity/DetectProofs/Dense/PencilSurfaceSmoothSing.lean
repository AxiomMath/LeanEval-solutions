module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2(1): general `τ` does not vanish at the finitely many singular points

Let `S` be a good normal projective surface and `L = A^{m₁}|_S` very ample.  The singular locus
`Sing S` is a finite set of closed points (`regLocus_good`).  Since `L` is base point free, for each
singular point `q` the sections `τ` with `τ(q) ≠ 0` form a nonempty Zariski open set, and
`τ ≠ 0` too: this is the generic condition `NoSingP`.  Given `NoSingP τ`, each singular point lies
on at most one member `Z(σ + uτ)` (`zeroSetOf_pencil_inter`: two members meet exactly in the base
locus, which misses `Sing S`); so all but finitely many members avoid `Sing S`
(`finite_hits_sing`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section Pencil

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  (gS : S ⟶ Spec (.of K)) (L : S.Modules)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- The section `τ` is nonzero and does not vanish at any singular point of `S`. -/
def NoSingP (τ : Γ(L, ⊤)) : Prop :=
  (∀ x : S, ¬ IsRegularLocalRing (S.presheaf.stalk x) → x ∉ zeroSetOf L τ) ∧ τ ≠ 0

/-- If `τ(q) ≠ 0` at the finitely many singular points, all but finitely many members avoid them. -/
theorem finite_hits_sing (σ τ : Γ(L, ⊤))
    (hfin : {x : S | ¬ IsRegularLocalRing (S.presheaf.stalk x)}.Finite) (hτ : NoSingP L τ) :
    {u : K | ∃ x : S, ¬ IsRegularLocalRing (S.presheaf.stalk x) ∧
      x ∈ zeroSetOf L (pencilSec L σ τ u gS)}.Finite := by
  classical
  set T : Set K := {u : K | ∃ x : S, ¬ IsRegularLocalRing (S.presheaf.stalk x) ∧
      x ∈ zeroSetOf L (pencilSec L σ τ u gS)}
  let g : K → S := fun u => if h : u ∈ T then h.choose else Classical.arbitrary _
  refine Set.Finite.of_injOn (f := g) (t := {x : S | ¬ IsRegularLocalRing (S.presheaf.stalk x)})
    (fun u hu => ?_) (fun u hu u' hu' hg => ?_) hfin
  · have := hu.choose_spec
    simp only [g, dif_pos hu]
    exact this.1
  · by_contra hne
    have h1 := hu.choose_spec
    have h2 := hu'.choose_spec
    simp only [g, dif_pos hu, dif_pos hu'] at hg
    have hmem : hu.choose ∈ zeroSetOf L (pencilSec L σ τ u gS) ∩
        zeroSetOf L (pencilSec L σ τ u' gS) := ⟨h1.2, hg ▸ h2.2⟩
    rw [Rk.zeroSetOf_pencil_inter gS L σ τ u u' hne] at hmem
    exact hτ.1 _ h1.1 hmem.2

/-- At most one member of a pencil with `τ ≠ 0` is the zero section. -/
theorem pencilSec_eq_zero_subsingleton (σ τ : Γ(L, ⊤)) (hτ : τ ≠ 0) :
    {u : K | pencilSec L σ τ u gS = 0}.Subsingleton := by
  intro u hu u' hu'
  by_contra hne
  have hd : IsUnit (algebraMapΓ gS (u - u')) := (IsUnit.mk0 _ (sub_ne_zero.2 hne)).map _
  have : algebraMapΓ gS (u - u') • τ = 0 := by
    have h := congrArg₂ (· - ·) hu hu'
    simp only [pencilSec, sub_zero] at h
    rw [map_sub, sub_smul]
    rw [← sub_eq_zero] at *
    simpa using h
  obtain ⟨v, hv⟩ := hd
  apply hτ
  have := congrArg (fun t => (↑v⁻¹ : Γ(S, ⊤)) • t) this
  simpa [← hv, smul_smul] using this

end Pencil

section PerSurface

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- If `A^{m₁}` is globally generated on `X`, then `ι^* A^{m₁}` is globally generated on `Zs`. -/
theorem bpf_res_of_gg (m₁ : ℕ) (hgg : KLOS.Ji.CIA.GG A m₁) :
    ∀ z : Zs, ∃ s : Γ(resMod ι A m₁, ⊤), z ∉ zeroSetOf (resMod ι A m₁) s := by
  intro z
  obtain ⟨κ, hκ⟩ := hgg (ι z)
  refine ⟨resSec ι (tpow X A m₁) κ, ?_⟩
  rw [zeroSetOf_resSec]
  intro h
  exact h hκ

/-- Per-surface wiring of leaf B2(1): if `A^{m₁}` is globally generated, a general `τ` is nonzero
and does not vanish at any singular point of the good surface. -/
theorem genQ_noSing (hX : NPVar X k f) (hZ : NPVar Zs k (ι ≫ f))
    (hdim : topologicalKrullDim Zs = 2) (m₁ : ℕ) (hgg : KLOS.Ji.CIA.GG A m₁) :
    GenQ f ι A m₁ (fun _ τ => NoSingP (resMod ι A m₁) τ) := by
  haveI : Infinite k := by haveI := hX.charZero; infer_instance
  haveI := hZ.isProper
  haveI := hZ.irreducible
  haveI := finiteDimensional_Γ_res' ι A hX m₁
  have hbpf := bpf_res_of_gg ι A m₁ hgg
  obtain ⟨hopen, hfin⟩ := regLocus_good hZ hdim
  have hclS : IsClosed {x : Zs | ¬ IsRegularLocalRing (Zs.presheaf.stalk x)} := by
    have := hopen.isClosed_compl
    convert this using 1
    ext x; simp
  haveI : JacobsonSpace Zs := LocallyOfFiniteType.jacobsonSpace (ι ≫ f)
  obtain ⟨z₀, hz₀⟩ : (closedPoints Zs).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := closure_closedPoints (X := Zs)
    rw [h, closure_empty] at this
    exact Set.empty_ne_univ this
  intro σ'
  refine ⟨_, isGeneric_avoid_finite (ι ≫ f) (resMod ι A m₁)
    ({x : Zs | ¬ IsRegularLocalRing (Zs.presheaf.stalk x)} ∪ {z₀}) (hfin.union (Set.finite_singleton _))
    (hclS.union hz₀) hbpf, ?_⟩
  intro τ' hτ'
  refine ⟨fun x hx hxz => Set.disjoint_left.1 hτ' hxz (Or.inl hx), fun h0 => ?_⟩
  refine Set.disjoint_left.1 hτ' ?_ (Or.inr rfl : z₀ ∈ _ ∪ {z₀})
  rw [h0]
  simp [zeroSetOf]

end PerSurface

section Leaf

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf B2(1).**  For general `τ`, `τ ≠ 0` and `τ` does not vanish at any singular point of `S`
(`L = A^{m₁}|_S` is base point free for `m₁` large, uniformly on general surfaces; `Sing S` is
finite). -/
theorem surface_nosing
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs
      (fun Zs _ _ ι _ m₁ => GenQ f ι A m₁ (fun _ τ => NoSingP (resMod ι A m₁) τ)) := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  obtain ⟨M₀, hM₀⟩ := KLOS.Ji.CIA.exists_gg hX A hA
  refine ⟨1, one_pos, 0, fun m' _ => ⟨M₀, Set.univ, ?_, ?_⟩⟩
  · exact isGeneric_univ' f _ (fun j => finiteDimensional_Γ_tpow hX A (m' j))
  · intro s' _ Zs _ _ ι _ hw m₁ hm _
    exact genQ_noSing ι A hX hw.npvar hw.dim2 m₁ (hM₀ m₁ hm)

end Leaf

end KLOS.Lsim.Dense

end
