module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobGeneral
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Height

set_option maxSynthPendingDepth 3

/-!
# Non-vanishing of a general section of `L^n` at a point (helper for `exists_good_section`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini KLOS.Bertini.Step

universe u

namespace KLOS.Lift6410.CS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- For `L` ample and `f` proper, a general section of `L^n` (`n ≫ 0`) does not vanish at `x`. -/
theorem isGeneral_nonvanishing [IsProper f] (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) (x : X) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      IsGeneral (k := k) (V := VS f L (∅ : Set X) n)
        (fun s => x ∉ zeroLocus (tensorPowModule X L n) (sec s)) := by
  obtain ⟨n₀, hn₀⟩ := exists_goodDeg f L hL (∅ : Set X)
  refine ⟨n₀, fun n hn => ?_⟩
  haveI : FiniteDimensional k (VS f L (∅ : Set X) n) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
  obtain ⟨h, -⟩ := hn₀ n hn
  let D : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩
  have hDs : (D.support : Set X) = closure {x} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  obtain ⟨t, ht⟩ : ∃ t : VS f L (∅ : Set X) n, x ∉ zeroLocus (tensorPowModule X L n) (sec t) :=
    exists_sec_notMem_zeroLocus _ n h x (by
      intro hx
      have h0 := Scheme.IdealSheafData.coe_support_vanishingIdeal
        (⟨closure (∅ : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X)
      have : x ∈ ((⟨closure (∅ : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X) : Set X) :=
        h0 ▸ hx
      simpa using this)
  have hnot : ∃ t : VS f L (∅ : Set X) n,
      ¬ (D.support : Set X) ⊆ zeroLocus (tensorPowModule X L n) (sec t) :=
    ⟨t, fun hsub => ht (hsub (by rw [hDs]; exact subset_closure rfl))⟩
  refine (isGeneral_not_subset_zeroLocus_aux (f := f) (L := L) ∅ n D hnot).mono ?_
  intro s hs hx
  apply hs
  rw [hDs]
  exact closure_minimal (Set.singleton_subset_iff.2 hx) (zeroSchemeOfSection X (tensorPowModule X L n) (sec s)).support.isClosed

/-- **Irreducibility of a general section, geometrically irreducible case.**  If
`Y = closure {z}` (reduced) is geometrically irreducible over `k` of dimension `≥ 2`, then for
`n ≫ 0` a general section `σ` of `L^n` has `Y ∩ V(σ)` irreducible (the uniform Bertini step with
`P = ∅`). -/
theorem isGeneral_irreducible_of_GI [CharZero k] [IsProper f] [IsIntegral X]
    (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) (z : X) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({z} : Set X)))
    (hGI : Tuple.GI f (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure ({z} : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X))) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      IsGeneral (k := k) (V := VS f L (∅ : Set X) n)
        (fun σ => IsIrreducible (closure ({z} : Set X) ∩
          zeroLocus (tensorPowModule X L n) (sec σ))) := by
  obtain ⟨n₀, hn₀⟩ := exists_goodDeg f L hL (∅ : Set X)
  refine ⟨n₀, fun n hn => ?_⟩
  haveI : FiniteDimensional k (VS f L (∅ : Set X) n) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
  set D : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure ({z} : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X) with hD
  have hDs : (D.support : Set X) = closure {z} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hdim' : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X) := by rw [hDs]; exact hdim
  have h := isGeneral_step (f := f) L hL (∅ : Set X) Set.finite_empty (by simp) n (hn₀ n hn) D hGI
    hdim' (by simp)
  refine h.mono fun σ hσ' => ?_
  obtain ⟨hσ, -⟩ := hσ'
  have := hσ.isIrreducible
  have e : ((D ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec σ)).support : Set X) =
      closure {z} ∩ zeroLocus (tensorPowModule X L n) (sec σ) := by
    rw [Scheme.IdealSheafData.support_sup, ← hDs]; rfl
  rwa [e] at this


/-- **Irreducibility of a general section** (book 10.1.15 applied to `Y = closure {z}`, not
necessarily geometrically irreducible).  For `Y = closure {z}` of dimension `≥ 2`, `L` ample and
`n ≫ 0`, a general section `σ` of `L^n` has `Y ∩ V(σ)` irreducible.  Proof: the restricted system
`VY` on the integral scheme `Y` is mobile with image of dimension `≥ 2` (`isMobile_VY`,
`imageDimGE_VY`), so `bertini_irreducible` applies; pull back along the surjection `VS → VY`
(`IsGeneral.comap_surj`) and use `locus_resY`. -/
theorem isGeneral_irreducible_of_dim [CharZero k] [IsProper f] [IsIntegral X]
    (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) (z : X) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({z} : Set X))) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      haveI : FiniteDimensional k (VS f L (∅ : Set X) n) :=
        Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
      IsGeneral (k := k) (V := VS f L (∅ : Set X) n)
        (fun σ => IsIrreducible (closure ({z} : Set X) ∩
          zeroLocus (tensorPowModule X L n) (sec σ))) := by
  classical
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨n₀, hn₀⟩ := exists_goodDeg f L hL (∅ : Set X)
  refine ⟨n₀, fun n hn => ?_⟩
  haveI : FiniteDimensional k (VS f L (∅ : Set X) n) :=
    Stacks.Chow.BertiniChain.finiteDimensional_vanishingSections k f _ L n
  set D : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure ({z} : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X) with hD
  have hDs : (D.support : Set X) = closure {z} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hdim' : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (D.support : Set X) := by rw [hDs]; exact hdim
  have hirr : IsIrreducible (D.support : Set X) := by rw [hDs]; exact isIrreducible_singleton.closure
  have hm := hn₀ n hn
  haveI := isIntegral_Yof D hirr
  haveI : IsProper (gY f D) := inferInstance
  haveI : IsInvertibleModule X (tensorPowModule X L n) := isInvertibleModule_tensorPowModule X L n
  haveI : IsInvertibleModule (Yof D) (LY L D n) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback (ιY D) (tensorPowModule X L n)
  haveI : FiniteDimensional k (VY f L D (∅ : Set X) n) := by unfold VY; infer_instance
  have G1 := bertini_irreducible (gY f D) (VY f L D (∅ : Set X) n)
    (isMobile_VY hL (∅ : Set X) Set.finite_empty (by simp) n hm D hirr hdim' (by simp))
    (imageDimGE_VY hL (∅ : Set X) Set.finite_empty (by simp) n hm D hirr hdim' (by simp))
  let r : VS f L (∅ : Set X) n →ₗ[k] VY f L D (∅ : Set X) n := (resY f L D (∅ : Set X) n).rangeRestrict
  have G2 := IsGeneral.comap_surj r (LinearMap.surjective_rangeRestrict _) G1
  refine G2.mono fun σ hσ => ?_
  have key : locus (r σ) = (ιY D) ⁻¹' zeroLocus (tensorPowModule X L n) (sec σ) :=
    locus_resY (f := f) (L := L) D (∅ : Set X) n σ (r σ).2
  rw [key] at hσ
  have := hσ.image _ (ιY D).continuous.continuousOn
  have hDr : ((Dred D).support : Set X) = D.support :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  rwa [Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι, hDr, hDs,
    Set.inter_comm] at this

end KLOS.Lift6410.CS

end
