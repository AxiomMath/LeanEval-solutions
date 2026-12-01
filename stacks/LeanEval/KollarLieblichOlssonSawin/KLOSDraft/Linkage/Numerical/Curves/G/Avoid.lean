module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Gen
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

set_option maxSynthPendingDepth 3

/-!
# GA, avoidance step: modify a lift by a section vanishing on `C` to avoid finitely many points

Given `t ∈ Γ(X, L^m)` and a reduced closed subscheme `C = I.subscheme`, for `m ≫ 0` there is
`t' ∈ Γ(X, L^m)` with the same restriction to `C` which does not vanish at the finitely many given
points off `C`.  Proof: for `x ∉ C` there is `κ_x ∈ Γ(X, L^m)` vanishing on `C` with `κ_x(x) ≠ 0`
(`KLOS.Serre.exists_nv_of_mem_sectionsVanishingOn`); a vector space over the infinite field `k`
is not a finite union of proper subspaces.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.GProofs

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The complement of the nonvanishing locus is the support of the zero scheme. -/
theorem compl_nonvanishingLocus_eq (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    (s : Γ(M, ⊤)) :
    (Stacks.Ample.nonvanishingLocus M s)ᶜ =
      ((Stacks.Chow.zeroSchemeOfSection X M s).support : Set X) := by
  ext x
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    (inferInstance : Stacks.Ample.IsInvertibleModule X M)
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M s x
  simp only [Set.mem_compl_iff, this, not_not]
  rfl

/-- The sections of `M` vanishing at `x` (germ in `𝔪_x M_x`) form a `k`-subspace. -/
def vanishingAt (f : X ⟶ Spec (.of k)) (M : X.Modules) (x : X) :
    Submodule k (Stacks.Bertini.globalSections k f M) where
  carrier := {s | x ∉ Stacks.Ample.nonvanishingLocus M (show Γ(M, ⊤) from s)}
  zero_mem' := by
    show x ∉ Stacks.Ample.nonvanishingLocus M (0 : Γ(M, ⊤))
    simp
  add_mem' := by
    intro a b ha hb hab
    rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ hab with h | h
    · exact ha h
    · exact hb h
  smul_mem' := by
    intro c a ha hc
    by_cases h0 : c = 0
    · subst h0
      rw [zero_smul] at hc
      change x ∈ Stacks.Ample.nonvanishingLocus M (0 : Γ(M, ⊤)) at hc
      simp at hc
    · rw [KLOS.Serre.nonvanishingLocus_smul_k f M c h0] at hc
      exact ha hc

/-- The reduced ideal sheaf on the support of a reduced closed subscheme is the ideal itself. -/
theorem redIdeal_support_eq (I : X.IdealSheafData) [IsReduced I.subscheme] :
    KLOS.Serre.redIdeal (I.support : Set X) I.support.isClosed = I := by
  have h := Stacks.Chow.ker_eq_vanishingIdeal_support_of_isReduced I.subschemeι
  rw [Scheme.IdealSheafData.ker_subschemeι] at h
  exact h.symm

/-- **(F5b)** Avoidance. -/
theorem exists_avoid (f : X ⟶ Spec (.of k)) [IsProper f] (hk : CharZero k) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hLa : Scheme.Modules.IsAmple X L) (I : X.IdealSheafData) [IsReduced I.subscheme]
    (Sg : Set X) (hSg : Sg.Finite) :
    ∃ M₂ : ℕ, ∀ m : ℕ, M₂ ≤ m → ∀ t : Γ(Nt L m, ⊤), ∃ t' : Γ(Nt L m, ⊤),
      resSec I.subschemeι (Nt L m) t' = resSec I.subschemeι (Nt L m) t ∧
        ∀ x ∈ Sg, x ∉ Set.range I.subschemeι → x ∉ zl L m t' := by
  haveI : Infinite k := CharZero.infinite k
  set T : Set X := (I.support : Set X) with hTdef
  have hT : IsClosed T := I.support.isClosed
  have hIeq : KLOS.Serre.redIdeal T hT = I := redIdeal_support_eq I
  have hrange : Set.range I.subschemeι = T := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨M₀, hM₀⟩ := KLOS.Serre.exists_nv_of_mem_sectionsVanishingOn f L hLa T hT
  refine ⟨M₀, fun m hm t => ?_⟩
  haveI hN : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Nt L m) :=
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible X.presheaf X.ringCatSheaf.2 L m
  haveI : Stacks.Ample.IsInvertibleModule X (Nt L m) := hN
  set V := KLOS.Serre.sectionsVanishingOn f T hT (Nt L m) with hV
  have hS : {x | x ∈ Sg ∧ x ∉ T}.Finite := hSg.subset fun x hx => hx.1
  have hκ : ∀ x ∈ hS.toFinset, ∃ κ : Stacks.Bertini.globalSections k f (Nt L m), κ ∈ V ∧
      x ∈ Stacks.Ample.nonvanishingLocus (Nt L m) (show Γ(Nt L m, ⊤) from κ) := by
    intro x hx
    have hx' : x ∈ {x | x ∈ Sg ∧ x ∉ T} := hS.mem_toFinset.1 hx
    exact hM₀ m hm x hx'.2
  let tt : Stacks.Bertini.globalSections k f (Nt L m) := t
  let Φ : (↥V × k) →ₗ[k] Stacks.Bertini.globalSections k f (Nt L m) :=
    V.subtype.coprod (LinearMap.toSpanSingleton k _ tt)
  let P : X → Subspace k (↥V × k) := fun x => (vanishingAt f (Nt L m) x).comap Φ
  let P0 : Subspace k (↥V × k) := (⊥ : Submodule k k).comap (LinearMap.snd k ↥V k)
  let s : Finset (Subspace k (↥V × k)) := insert P0 (hS.toFinset.image P)
  have htop : ⊤ ∉ s := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · have : ((0 : ↥V), (1 : k)) ∈ P0 := by rw [← h]; trivial
      simp [P0] at this
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
      obtain ⟨κ, hκV, hκnv⟩ := hκ x hx
      have : ((⟨κ, hκV⟩ : ↥V), (0 : k)) ∈ P x := by rw [hxe]; trivial
      apply this
      simpa [Φ] using hκnv
  have hcov := Subspace.biUnion_ne_univ_of_top_notMem htop
  obtain ⟨e, he⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists, s] at he
  have he0 : e ∉ P0 := he P0 (Finset.mem_insert_self _ _)
  have heP : ∀ x ∈ hS.toFinset, e ∉ P x := fun x hx =>
    he (P x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have hc : e.2 ≠ 0 := by
    intro h
    exact he0 (by simp [P0, h])
  set c : k := e.2 with hcdef
  let t'g : Stacks.Bertini.globalSections k f (Nt L m) := c⁻¹ • Φ e
  have hΦ : Φ e = (e.1 : Stacks.Bertini.globalSections k f (Nt L m)) + c • tt := by
    simp [Φ, hcdef]
  have ht'g : t'g = tt + c⁻¹ • (e.1 : Stacks.Bertini.globalSections k f (Nt L m)) := by
    simp only [t'g, hΦ, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
    abel
  have hΦt : Φ e = c • t'g := by
    simp only [t'g, smul_smul, mul_inv_cancel₀ hc, one_smul]
  refine ⟨show Γ(Nt L m, ⊤) from t'g, ?_, ?_⟩
  · have hV0 : ∀ v : Stacks.Bertini.globalSections k f (Nt L m), v ∈ V →
        resSec I.subschemeι (Nt L m) (show Γ(Nt L m, ⊤) from v) = 0 := by
      intro v hv
      have h := (KLOS.Serre.mem_sectionsVanishingOn_iff f T hT (Nt L m) v).1 hv
      have key : ∀ J : X.IdealSheafData, J = I →
          resSec J.subschemeι (Nt L m) (show Γ(Nt L m, ⊤) from v) = 0 →
          resSec I.subschemeι (Nt L m) (show Γ(Nt L m, ⊤) from v) = 0 := by
        rintro J rfl h; exact h
      exact key _ hIeq h
    have hr := KLOS.Serre.restrictionMap_apply_eq_resSec f I (Nt L m)
    set r := Stacks.SectionsVanishingOnSubscheme.restrictionMap k f I (Nt L m) with hrdef
    have hv : c⁻¹ • (e.1 : Stacks.Bertini.globalSections k f (Nt L m)) ∈ V := V.smul_mem _ e.1.2
    have hrv : r (c⁻¹ • (e.1 : Stacks.Bertini.globalSections k f (Nt L m))) = 0 :=
      (hr _).trans (hV0 _ hv)
    have h1 : r t'g = r tt := by rw [ht'g, map_add, hrv, add_zero]
    have h2 := congrArg (fun y => (y : Γ((Scheme.Modules.pullback I.subschemeι).obj (Nt L m), ⊤))) h1
    exact (hr t'g).symm.trans (h2.trans (hr tt))
  · intro x hx hxr
    have hxS : x ∈ hS.toFinset := hS.mem_toFinset.2 ⟨hx, by rwa [← hrange]⟩
    have hnv : x ∈ Stacks.Ample.nonvanishingLocus (Nt L m) (show Γ(Nt L m, ⊤) from Φ e) := by
      by_contra h
      exact heP x hxS h
    rw [hΦt, KLOS.Serre.nonvanishingLocus_smul_k f (Nt L m) c hc t'g] at hnv
    intro hz
    have hz' : x ∈ ((Stacks.Chow.zeroSchemeOfSection X (Nt L m)
        (show Γ(Nt L m, ⊤) from t'g)).support : Set X) := hz
    rw [← compl_nonvanishingLocus_eq (Nt L m) (show Γ(Nt L m, ⊤) from t'g)] at hz'
    exact hz' hnv

end KLOS.GProofs

end
