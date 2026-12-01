module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroSupp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.IntegralMember
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.BertiniMember
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.ZeroIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv

set_option maxSynthPendingDepth 3

/-!
# `exists_prime_of_ample` from a Bertini black box

* `exists_integral_member` (**EXTERNAL**, Bertini cluster: book 10.1.15 + geometric reducedness
  applied to a very ample power `L^n`; `dim X ≥ 2`): some section of some `L^{⊗ n}` has an
  integral zero scheme.
* `ordAt_eq_primeDiv_of_integral'` (`IntegralMember.lean`): a section with integral zero scheme has divisor `[H]` for a
  prime divisor `H` (the support is irreducible of pure codimension one, and the zero scheme is
  generically reduced so the multiplicity is `1`).
* then `HasDivClass (L^n) [H]` (`hasDivClass_ordAt`) and `H` is ample
  (`Lsim.isAmpleDiv_of_ample_section_aux`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim Opposite

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- On an `NPVar` of dimension `≥ 2` and an ample invertible sheaf `L`, some power `L^{⊗ n}`
(`n ≥ 1`) has a section with integral zero scheme (Bertini II 10.1.15 and Bertini for geometric
reducedness, both via `BertiniMember.exists_good_section`). -/
theorem exists_integral_member (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    [IsProper f] (d : ℕ) (hd : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Γ(tpow X L n, ⊤), genVal (tpow X L n) t ≠ 0 ∧
      AlgebraicGeometry.IsIntegral (Stacks.Chow.zeroSchemeOfSection X (tpow X L n) t).subscheme := by
  haveI : CharZero k := hX.charZero
  haveI : Stacks.Ample.IsInvertibleModule X L := inferInstance
  obtain ⟨m, hm, s, ⟨H, hH⟩, hred⟩ := exists_good_section (L := L) hX d hd hdX hL
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := Int.eq_ofNat_of_zero_le (by omega)
  let e : tpow X L n ≅ Stacks.Ample.tensorPowModule X L (n : ℤ) := KLOS.Gen.tpowIso L n
  set t : Γ(tpow X L n, ⊤) := (e.symm.hom.val.app (op ⊤)).hom s with ht
  have hZ : Stacks.Chow.zeroSchemeOfSection X (tpow X L n) t = Stacks.Chow.zeroSchemeOfSection X
      (Stacks.Ample.tensorPowModule X L (n : ℤ)) s := zeroScheme_iso' e.symm s
  have hsupp : ((Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L (n : ℤ)) s).support : Set X) =
      closure {H.1} := hH.symm
  have hgen : genericPoint X ∉ (Stacks.Chow.zeroSchemeOfSection X (tpow X L n) t).support := by
    intro h
    rw [hZ] at h
    exact genericPoint_notMem_closure H (hsupp ▸ h)
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X L n) := inferInstance
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tpow X L n) 1 :=
    KLOS.Bertini.S16.flf_one _
  have ht0 : t ≠ 0 := by
    intro h0
    apply hgen
    rw [h0, KLOS.Bertini.S16.zeroScheme_zero_eq_bot (tpow X L n) 1]
    simp
    trivial
  have hset : zeroSetOf (tpow X L n) t = closure {H.1} := by
    rw [← hsupp, ← hZ]
    exact (zeroSchemeOfSection_support_eq_zeroSetOf_of_ne_zero _ ht0).symm
  refine ⟨n, by omega, t, genVal_ne_zero_of_notMem_zeroSetOf (y := genericPoint X) ?_, ?_⟩
  · rw [hset]; exact genericPoint_notMem_closure H
  · rw [hZ]
    haveI := hred
    have hir : IsIrreducible (Set.range (Stacks.Chow.zeroSchemeOfSection X
        (Stacks.Ample.tensorPowModule X L (n : ℤ)) s).subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact hsupp ▸ isIrreducible_singleton.closure
    haveI := Scheme.IdealSheafData.irreducibleSpace_subscheme X _ hir
    exact isIntegral_of_irreducibleSpace_of_isReduced _

variable [IsIntegral X] [IsLocallyNoetherian X]

theorem exists_prime_of_ample_aux (hX : NPVar X k f) [IsProper f] (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    ∃ (n : ℕ) (H : CodimOne X) (P : X.Modules)
      (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P),
      1 ≤ n ∧ IsAmpleDiv (primeDiv H) ∧
      P = Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ) ∧
        HasDivClass P (1 • primeDiv H) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨n, hn, t, ht, hint⟩ := exists_integral_member hX d hd hdX L hL
  obtain ⟨H, hord⟩ := ordAt_eq_primeDiv_of_integral' (tpow X L n) t ht
    (by simpa using hint)
  have hz : zeroSetOf (tpow X L n) t = closure {H.1} := by
    rw [zeroSetOf_eq_supp ht hord, Lsim.supp_primeDiv]
  refine ⟨n, H, tpow X L n, inferInstance, hn, ?_, rfl, ?_⟩
  · exact isAmpleDiv_of_ample_section_aux H L hL n hn t hz
  · have := hasDivClass_ordAt (tpow X L n) ht
    rw [one_smul]
    convert this using 1
    funext y
    exact (hord y).symm

end KLOS.ODB

end
