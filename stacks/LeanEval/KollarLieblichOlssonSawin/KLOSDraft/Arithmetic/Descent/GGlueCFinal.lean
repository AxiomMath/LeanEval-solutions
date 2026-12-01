module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueC5
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueC5a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueC5b

set_option maxSynthPendingDepth 3

/-!
# G3glue-C, final assembly (see `blueprint/B-LNT-G3-glueC.md`)

`trace_allKPoints` (C5) from `closedImage` (C5a), `eqLocus_closed` (C5b) and the scheme-level
helpers of `GlueC5`; the generator lemma and `picTau_mem_trace_of_realizes`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron Stacks.SheafOfModules
open KLOS.Neron.Spec (PtsAt VanishesAt Sections picDegZero EssFT)

open KLOS.Descent.Lnt (GSetting)
open KLOS.Neron.Spec.G
open KLOS.Descent.Glue

universe u

namespace KLOS.Descent.G.Glue

section Nodes

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {h : GSetting k Cb U T cb j π} {K : Type u} [Field K] [Algebra k K]
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {c : Chart (j ≫ cb) Ab} {J : Over (Spec (CommRingCat.of Ab))} [GrpObj J]

section KPoints

open CartesianMonoidalCategory MonObj

variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A] [IsDomain A]
  {J : Over (Spec (CommRingCat.of A))} [GrpObj J] [IsSeparated J.hom]

/-- A point `q ∈ J(A)` is `1` iff its image lies in the image of the unit section. -/
theorem ptsAt_eq_one_iff (q : PtsAt J (algebraMap A A)) :
    q = 1 ↔ Set.range q.left ⊆ Set.range η[J].left := by
  have hu : (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A A)))) :
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A A))) ⟶ 𝟙_ (Over (Spec (CommRingCat.of A)))).left
      = 𝟙 _ := by
    have := Over.w (toUnit (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A A)))))
    simpa [spec_algebraMap_self] using this
  have h1 : (1 : PtsAt J (algebraMap A A)).left = η[J].left := by
    rw [Hom.one_def, Over.comp_left, hu, Category.id_comp]
  constructor
  · rintro rfl
    rw [h1]
  · intro hr
    have hq : q.left ≫ J.hom = 𝟙 _ := by
      have := Over.w q
      simpa [spec_algebraMap_self] using this
    have he : η[J].left ≫ J.hom = 𝟙 _ := by
      have := Over.w η[J]
      simpa using this
    apply Over.OverMorphism.ext
    rw [h1]
    exact section_eq_of_range_subset J.hom q.left η[J].left hq he hr

/-- For a `K`-point `x` of `X`: `ψ₁(x) = ψ₂(x)` (as points of `J(A)`) iff `x` lies in the closed
locus of points over which `ψ₁ = ψ₂` on the whole fibre. -/
theorem evalAt_eq_iff {X : Over (Spec (CommRingCat.of K))}
    (ψ₁ ψ₂ : (baseChangeFun K A).obj X ⟶ J) (x : constPts X K) :
    evalAt (A' := A) ψ₁ (constPtsMap (Algebra.ofId K A) x) =
      evalAt (A' := A) ψ₂ (constPtsMap (Algebra.ofId K A) x) ↔
    Set.range x.left ⊆ {y : X.left | ∀ w, projFst A X w = y → w ∈ eqLocus ψ₁ ψ₂} := by
  set a := constPtsMap (Algebra.ofId K A) x with ha
  set gx := (liftPt (A := A) (A' := A) a).left with hgx
  have hδ : evalAt (A' := A) (ψ₁ * ψ₂⁻¹) a =
      evalAt (A' := A) ψ₁ a * (evalAt (A' := A) ψ₂ a)⁻¹ := by
    have := (evalAtHom (A := A) (A' := A) (J := J) a).map_mul ψ₁ ψ₂⁻¹
    rw [(evalAtHom (A := A) (A' := A) (J := J) a).map_inv ψ₂] at this
    exact this
  have hleft : (evalAt (A' := A) (ψ₁ * ψ₂⁻¹) a).left = gx ≫ (ψ₁ * ψ₂⁻¹).left := rfl
  have h1 : (evalAt (A' := A) ψ₁ a = evalAt (A' := A) ψ₂ a) ↔
      evalAt (A' := A) (ψ₁ * ψ₂⁻¹) a = 1 := by
    rw [hδ, mul_inv_eq_one]
  rw [h1, ptsAt_eq_one_iff, hleft]
  have hproj : ∀ u, projFst A X (gx u) ∈ Set.range x.left := by
    intro u
    have f1 := liftPt_left_fst (A := A) (A' := A) a
    have f3 : a.left = specStruct K A ≫ x.left := rfl
    have : projFst A X (gx u) = x.left (specStruct K A u) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, f1.trans f3]
    rw [this]; exact ⟨_, rfl⟩
  constructor
  · intro hsub y hy w hw
    have : w ∈ Set.range gx := by
      rw [hgx, range_liftPt_ofId]; rw [Set.mem_preimage, hw]; exact hy
    obtain ⟨u, rfl⟩ := this
    have := hsub (Set.mem_range_self u)
    exact this
  · intro hsub z hz
    obtain ⟨u, rfl⟩ := hz
    have := hsub (hproj u) (gx u) rfl
    exact this

end KPoints

open CartesianMonoidalCategory in
/-- **(C5) Dense ⟹ all `K`-points.**  Let `ψ : V × Ū ⟶ 𝒥̄` be a morphism of a smooth `K`-variety
`V` such that `ψ(ρ) ∈ τB(K)` for all `ρ` in a Zariski dense set `S` of `K`-points.  Then
`ψ(ρ) ∈ τB(K)` for all `ρ ∈ V(K)`.  Proof: the locus `Z ⊆ V × B` of `(v, b)` with
`ψ(v) = τ(b)` on the whole of `Ū` is closed (the projection `V × B × Ū → V × B` is flat of finite
presentation, hence open, and `Z` is the complement of the image of the open set where the two
morphisms to the separated `𝒥̄` differ); `B` is proper (abelian variety), so `Z → V` is proper and
its image is closed and contains `S`, hence is `V`; a closed point of `Z` over a `K`-point `ρ` is a
`K`-point since `K = K̄`.  (Alternative: `generic_point_lift` + `weil_extension`, but `b'` lives on
a finite cover of `V`, so the closed-image argument is cleaner.)  Size ≈ 1–1.5k. -/
theorem trace_allKPoints [IsAlgClosed K] [CharZero K] {A : Type u} [CommRing A] [Algebra K A]
    [IsDomain A] [Algebra.Smooth K A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K A).obj B ⟶ J)
    (hτ : IsConstantPair (Over.mk (specStruct K A)) J B τ)
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.Smooth K Rr] [Algebra.FiniteType K Rr]
    (ψ : (baseChangeFun K A).obj (Over.mk (specStruct K Rr)) ⟶ J)
    (S : Set (Rr →ₐ[K] K)) (hS : ∀ f : Rr, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0)
    (hpt : ∀ ρ ∈ S, ∃ b : constPts B K,
      evalAt (A' := A) ψ
        (constPtsMap (Algebra.ofId K A) (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) =
        evalAt (A' := A) τ (constPtsMap (Algebra.ofId K A) b)) :
    ∀ ρ : Rr →ₐ[K] K, ∃ b : constPts B K,
      evalAt (A' := A) ψ
        (constPtsMap (Algebra.ofId K A) (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) =
        evalAt (A' := A) τ (constPtsMap (Algebra.ofId K A) b) := by
  classical
  haveI := hτ.abelianVariety
  haveI : IsSeparated J.hom := ‹IsAbelianScheme J›.toIsProper.toIsSeparated
  let V : Over (Spec (CommRingCat.of K)) := Over.mk (specStruct K Rr)
  let ψ₁ : (baseChangeFun K A).obj (V ⊗ B) ⟶ J := (baseChangeFun K A).map (fst V B) ≫ ψ
  let ψ₂ : (baseChangeFun K A).obj (V ⊗ B) ⟶ J := (baseChangeFun K A).map (snd V B) ≫ τ
  have hZ := eqLocus_closed (K := K) (A := A) (X := V ⊗ B) (J := J) ψ₁ ψ₂
  have key : ∀ (ρ : Rr →ₐ[K] K) (b : constPts B K),
      (evalAt (A' := A) ψ₁ (constPtsMap (Algebra.ofId K A) (lift (constPtsMap ρ (𝟙 V)) b)) =
        evalAt (A' := A) ψ₂ (constPtsMap (Algebra.ofId K A) (lift (constPtsMap ρ (𝟙 V)) b))) ↔
      (evalAt (A' := A) ψ
        (constPtsMap (Algebra.ofId K A) (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) =
        evalAt (A' := A) τ (constPtsMap (Algebra.ofId K A) b)) := by
    intro ρ b
    have e1 : evalAt (A' := A) ψ₁ (constPtsMap (Algebra.ofId K A) (lift (constPtsMap ρ (𝟙 V)) b))
        = evalAt (A' := A) ψ
          (constPtsMap (Algebra.ofId K A) (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr))))) := by
      show evalAt ((baseChangeFun K A).map (fst V B) ≫ ψ) _ = _
      rw [evalAt_map, constPtsMap_comp_right, lift_fst]
    have e2 : evalAt (A' := A) ψ₂ (constPtsMap (Algebra.ofId K A) (lift (constPtsMap ρ (𝟙 V)) b))
        = evalAt (A' := A) τ (constPtsMap (Algebra.ofId K A) b) := by
      show evalAt ((baseChangeFun K A).map (snd V B) ≫ τ) _ = _
      rw [evalAt_map, constPtsMap_comp_right, lift_snd]
    rw [e1, e2]
  have hcl := closedImage (K := K) Rr B _ hZ S hS (fun ρ hρ => by
    obtain ⟨b, hb⟩ := hpt ρ hρ
    exact ⟨b, (evalAt_eq_iff ψ₁ ψ₂ _).1 ((key ρ b).2 hb)⟩)
  intro ρ
  obtain ⟨b, hb⟩ := hcl ρ
  exact ⟨b, (key ρ b).1 ((evalAt_eq_iff ψ₁ ψ₂ _).2 hb)⟩


section Generator

variable (M : KModel h K) (hM : M.OverK)

include hM in
/-- **One generator.**  The restriction to `T_K` of a generator `[L_b] - [L_a]` of
`algTrivSm` lies in the trace subgroup.  (Normalise `𝓛 := L|_{T_K × V} - pr₁^*(L_a)` so that
`𝓛_a = 0`; fibre degree `0` by (C2); `D.Realizes` gives `ψ` with `ψ(a) = Φ(0) = 1`,
`ψ(b) = Φ(𝓛_b)`; `pointwise_trace` gives a dense set of points with value in `τB(K)`,
(C5) all `K`-points.) -/
theorem restr_gen_mem_inTrace [IsAlgClosed K] [CharZero K]
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)]
    (D : RelJacobianK h c J K) (hD : D.Realizes)
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K (K ⊗[k] Ab)).obj B ⟶ Jbar (k := k) K J)
    [IsCommMonObj (Jbar (k := k) K J)] [IsAbelianScheme (Jbar (k := k) K J)]
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) K J) (Jbar.grp (k := k) K J) B _ τ)
    [IsMonHom τ] {x : Lnt.Pic M.S} (hx : x ∈ Lnt.G3.AlgTrivGenSm M.fS) :
    M.restr x ∈ InTrace D B τ := by
  classical
  obtain ⟨Rr, _, _, hdom, hft, hsm, L, a, b, rfl⟩ := hx
  set L₀ := pullbackPicardHom (M.toS hM Rr) L with hL₀
  set 𝓛 := L₀ - pullbackPicardHom (pullback.fst _ _)
    (pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π a) L₀) with h𝓛
  have hs : ∀ ρ : Rr →ₐ[K] K, pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π ρ) 𝓛 =
      pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π ρ) L₀ -
        pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π a) L₀ := by
    intro ρ
    have := pullbackPicardHom_comp_apply (sliceAt (j := j) (cb := cb) K Rr π ρ) (pullback.fst _ _)
      (pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π a) L₀)
    rw [h𝓛, map_sub, ← this, sliceAt_fst, pullbackPicardHom_id]
    rfl
  have h0 : pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π a) 𝓛 = 0 := by
    rw [hs, sub_self]
  have hdeg := famDegZero_of_slice_zero (c := c) h Rr 𝓛 a h0
  obtain ⟨ψ, hψ⟩ := hD Rr 𝓛 hdeg {a, b}
  obtain ⟨hxa, ha⟩ := hψ a (by simp)
  have hΦa : D.Φ (Multiplicative.ofAdd ⟨_, hxa⟩) = 1 := by
    have : (⟨_, hxa⟩ : D.P0) = 0 := Subtype.ext h0
    rw [this]; exact map_one _
  have hψa : evalAt (A' := K ⊗[k] Ab) ψ (ptV Rr a) = 1 := by
    rw [hΦa, map_one] at ha
    have := ofSection_ptsToSections (J := Jbar (k := k) K J)
      (evalAt (A' := K ⊗[k] Ab) ψ (ptV Rr a))
    rw [ha] at this
    rw [← this]
    exact (PtsAt.ofSection (Jbar (k := k) K J) (algebraMap (K ⊗[k] Ab)
      (K ⊗[k] Ab))).map_one
  obtain ⟨S, hS, hpt⟩ := pointwise_trace (Jbar (k := k) K J) B τ hτ Rr ψ a hψa
  obtain ⟨b₀, hb₀⟩ := trace_allKPoints (Jbar (k := k) K J) B τ hτ.isConstantPair Rr ψ S hS hpt b
  obtain ⟨hxb, hb⟩ := hψ b (by simp)
  have hy : M.restr (Lnt.G3.fibreClass M.fS (Lnt.G3.specOver K Rr) L (Lnt.G3.specPt b)
        (Lnt.G3.specPt_comp b) - Lnt.G3.fibreClass M.fS (Lnt.G3.specOver K Rr) L
        (Lnt.G3.specPt a) (Lnt.G3.specPt_comp a)) =
      pullbackPicardHom (sliceAt (j := j) (cb := cb) K Rr π b) 𝓛 := by
    rw [map_sub, restr_fibreClass M hM, restr_fibreClass M hM, hs]
  rw [hy]
  refine ⟨hxb, b₀, ?_⟩
  have e1 : phiPt D ⟨_, hxb⟩ = PtsAt.ofSection _ (baseChangeHom (k := K)
      (A := K ⊗[k] Ab) K) (ptsToSections (evalAt (A' := K ⊗[k] Ab)
        ψ (ptV Rr b))) := by
    simp only [phiPt]; rw [hb]
  rw [e1, hb₀]
  exact (ofSection_ptsToSections_evalAt (Jbar (k := k) K J) B τ b₀).symm

end Generator

/-! ### Step 6: assembly -/

section Assembly

variable (M : KModel h K) (hM : M.OverK)

include hM in
/-- **Assembly of G3** (with the compatibility `D.Realizes` and an ample `H` on the regular
model as explicit hypotheses): there is a fixed multiple `m` with `m • PicTau ⊆ InTrace`. -/
theorem exists_nsmul_picTau_mem_inTrace [IsAlgClosed K] [CharZero K]
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)]
    [IsNoetherian M.S] (H : M.S.Modules)
    [SheafOfModules.IsInvertible M.S.presheaf M.S.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple M.S H)
    (D : RelJacobianK h c J K) (hD : D.Realizes)
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K (K ⊗[k] Ab)).obj B ⟶ Jbar (k := k) K J)
    [IsCommMonObj (Jbar (k := k) K J)] [IsAbelianScheme (Jbar (k := k) K J)]
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) K J) (Jbar.grp (k := k) K J) B _ τ)
    [IsMonHom τ] :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ PicTau M, m • x ∈ InTrace D B τ := by
  haveI := M.isProper
  haveI := M.isIntegral
  have key := Lnt.G3.keyStatement_sm M.fS M.isRegular M.dim H hH
  obtain ⟨m, hm, hx⟩ := exists_nsmul_mem_algTrivSm M.fS M.dim key
  refine ⟨m, hm, ?_⟩
  intro x hxP
  rw [KModel.PicTau_eq] at hxP
  obtain ⟨y, hy, rfl⟩ := hxP
  have hle : Lnt.G3.algTrivSmSubgroup M.fS ≤ (InTrace D B τ).comap M.restr := by
    refine AddSubgroup.closure_le _ |>.2 fun z hz => ?_
    exact restr_gen_mem_inTrace M hM D hD B τ hτ hz
  have h1 := hle (hx y hy)
  have h2 : m • M.restr y = M.restr (m • y) := (map_nsmul _ _ _).symm
  show m • M.restr y ∈ _
  rw [h2]
  exact h1

include hM in
/-- **G3 in the form of `Glue.picTau_mem_trace`**, with extra hypotheses `hM` (coherence of the
model), an ample `H`, and `D.Realizes`. -/
theorem picTau_mem_trace_of_realizes [IsAlgClosed K] [CharZero K]
    [IsDomain (K ⊗[k] Ab)] [Algebra.Smooth K (K ⊗[k] Ab)]
    [IsNoetherian M.S] (H : M.S.Modules)
    [SheafOfModules.IsInvertible M.S.presheaf M.S.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple M.S H)
    (D : RelJacobianK h c J K) (hD : D.Realizes)
    (B : Over (Spec (CommRingCat.of K))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun K (K ⊗[k] Ab)).obj B ⟶ Jbar (k := k) K J)
    [IsCommMonObj (Jbar (k := k) K J)] [IsAbelianScheme (Jbar (k := k) K J)]
    (hτ : @IsMaxConstantPair' _ _ _ _ _ (Jbar (k := k) K J) (Jbar.grp (k := k) K J) B _ τ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x ∈ PicTau M, ∃ (hx : m • x ∈ D.P0) (a : constPts B K),
      PtsAt.ofSection _ (baseChangeHom (k := K) (A := K ⊗[k] Ab) K)
        ((sectionsPullback (inclA (k := k) Ab K) J).symm (D.Φ (Multiplicative.ofAdd ⟨m • x, hx⟩))) =
      traceAt B _ τ a := by
  haveI := hτ.isConstantPair.isMonHom
  obtain ⟨m, hm, hx⟩ := exists_nsmul_picTau_mem_inTrace M hM H hH D hD B τ hτ
  refine ⟨m, hm, fun x hxx => ?_⟩
  obtain ⟨hy, a, ha⟩ := hx x hxx
  exact ⟨hy, a, ha.symm⟩

end Assembly

end Nodes

end KLOS.Descent.G.Glue

end
