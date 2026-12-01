module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Classical
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Exceptional
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Chevalley.LangRootRankOne
public import CFSG.LieType.Chevalley.TwistMapFixed
public import CFSG.LieType.Chevalley.TwistUnipotent
public import CFSG.LinearAlgebra.LinearGroups.Perfect

/-!
# T1-LS: weak Landazuri–Seitz for `²E6` and `³D4`

For a node `i` of the Dynkin diagram fixed by the graph automorphism, the simple-root `SL₂(K)`
restricted to a subfield `F ⊆ K` fixed by the field part `σ` of the twist lands in
`twistedFixedGroup`; being perfect, it lands in its derived subgroup and gives a nontrivial map
to `DerivedCentralQuotient (twistedFixedGroup t K σ)`.

## Main results

* `exists_SL2_hom_twisted`: nontrivial `SL₂(F)` map into the twisted fixed group quotient.
* `lieQuasirandomWeak_twistedExceptional`: the weak Landazuri–Seitz bound for `²E6` and `³D4`.

## Blueprint

Node `LS-tw` of `BLUEPRINT.md`; assembled in `LS/Main.lean`.

## References

* V. Landazuri, G. Seitz, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- A perfect group mapping into `H` gives a nontrivial map to `⁅H,H⁆ / Z(⁅H,H⁆)`
provided the map is nontrivial. -/
theorem exists_hom_derivedCentralQuotient {M : Type} [Group M] (H : Subgroup M) {S : Type*}
    [Group S] (hS : Group.IsPerfect S) (f : S →* M) (hf : ∀ s, f s ∈ H) (hne : ∃ s, f s ≠ 1) :
    ∃ φ : S →* DerivedCentralQuotient H, φ ≠ 1 := by
  have hr : f.range ≤ ⁅H, H⁆ := by
    have h3 : ⁅(⊤ : Subgroup S), ⊤⁆ = ⊤ := hS.commutator_eq_top
    have hH : f.range ≤ H := by rintro _ ⟨x, rfl⟩; exact hf x
    rw [MonoidHom.range_eq_map, ← h3, Subgroup.map_commutator]
    exact Subgroup.commutator_mono (by rwa [← MonoidHom.range_eq_map])
      (by rwa [← MonoidHom.range_eq_map])
  let g : S →* ↥⁅H, H⁆ := f.codRestrict _ (fun s => hr ⟨s, rfl⟩)
  refine ⟨(QuotientGroup.mk' (Subgroup.center ↥⁅H, H⁆)).comp g, fun h => ?_⟩
  have hc : ∀ s, g s ∈ Subgroup.center ↥⁅H, H⁆ := fun s => by
    have := congrArg (fun φ => φ s) h
    simpa [QuotientGroup.eq_one_iff] using this
  have h3 : ⁅(⊤ : Subgroup S), ⊤⁆ = ⊤ := hS.commutator_eq_top
  have hgr : g.range ≤ ⊥ := by
    rw [MonoidHom.range_eq_map]
    conv_lhs => rw [← h3]
    rw [Subgroup.map_commutator, Subgroup.commutator_le]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    rw [Subgroup.mem_bot, commutatorElement_def]
    have := Subgroup.mem_center_iff.1 (hc a) (g b)
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact this.symm
  obtain ⟨s, hs⟩ := hne
  apply hs
  have : g s = 1 := Subgroup.mem_bot.1 (hgr ⟨s, rfl⟩)
  simpa [g] using congrArg Subtype.val this

section SL2
variable (t : TwistTag) (K : Type) [Field K] [Finite K] (σ : K →+* K)

/-- Restricting a simple-root `SL₂` at a graph-fixed node to a `σ`-fixed subfield lands in the
fixed group, and gives a nontrivial map to the derived central quotient. -/
theorem exists_SL2_hom_twisted (i : Fin t.tag.rank) (hi : t.perm i = i)
    (F : Type) [Field F] [Fintype F] (h4 : 4 ≤ Fintype.card F) (ι : F →+* K)
    (hι : ∀ x, σ (ι x) = ι x) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) F →* DerivedCentralQuotient (twistedFixedGroup t K σ),
      φ ≠ 1 := by
  classical
  let ψ : Matrix.SpecialLinearGroup (Fin 2) K →* adjointGroup t.tag K :=
    (simpleRootSL2 t.tag K i).codRestrict _ (fun A => simpleRootSL2_mem_adjointGroup i A)
  let ρ : Matrix.SpecialLinearGroup (Fin 2) F →* adjointGroup t.tag K :=
    ψ.comp (Matrix.SpecialLinearGroup.map ι)
  have hU : ∀ c, ρ (CFSG.LocalAnalysis.ComponentInitial.sl2Upper F c) = xElement i (ι c) := fun c =>
    Subtype.ext (by
      change simpleRootSL2 t.tag K i
          (Matrix.SpecialLinearGroup.map ι (CFSG.LocalAnalysis.ComponentInitial.sl2Upper F c)) = _
      have : Matrix.SpecialLinearGroup.map ι (CFSG.LocalAnalysis.ComponentInitial.sl2Upper F c)
          = CFSG.LocalAnalysis.ComponentInitial.sl2Upper K (ι c) := Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.map_apply_coe]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [CFSG.LocalAnalysis.ComponentInitial.sl2Upper])
      rw [this]
      exact simpleRootSL2_uSL i (ι c))
  have hL : ∀ c, ρ (CFSG.LocalAnalysis.ComponentInitial.sl2Lower F c) = yElement i (ι c) := fun c =>
    Subtype.ext (by
      change simpleRootSL2 t.tag K i
          (Matrix.SpecialLinearGroup.map ι (CFSG.LocalAnalysis.ComponentInitial.sl2Lower F c)) = _
      have : Matrix.SpecialLinearGroup.map ι (CFSG.LocalAnalysis.ComponentInitial.sl2Lower F c)
          = CFSG.LocalAnalysis.ComponentInitial.sl2Lower K (ι c) := Subtype.ext (by
        rw [Matrix.SpecialLinearGroup.map_apply_coe]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [CFSG.LocalAnalysis.ComponentInitial.sl2Lower])
      rw [this]
      exact simpleRootSL2_vSL i (ι c))
  have hρ : (twistC t K σ).comp ρ = ρ := by
    refine MonoidHom.eq_of_eqOn_dense
      (CFSG.LocalAnalysis.ComponentInitial.sl2_closure_upper_lower (K := F)) ?_
    rintro M (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · change twistC t K σ (ρ _) = ρ _
      rw [hU, twistC_xElement, hi, hι]
    · change twistC t K σ (ρ _) = ρ _
      rw [hL, twistC_yElement, hi, hι]
  have hperf : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin 2) F) := by
    refine CFSG.LinearGroups.special_linear_isPerfect le_rfl (Or.inr ?_)
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) (by
      simpa using h4)
    exact ⟨s, hs⟩
  refine exists_hom_derivedCentralQuotient _ hperf
    ((adjointGroup t.tag K).subtype.comp ρ) (fun A => ?_) ⟨CFSG.LocalAnalysis.ComponentInitial.sl2Upper F 1, ?_⟩
  · exact (coe_mem_twistedFixedGroup_iff t K σ (ρ A)).2 (DFunLike.congr_fun hρ A)
  · intro h
    have h1 : ρ (CFSG.LocalAnalysis.ComponentInitial.sl2Upper F 1) = 1 := Subtype.ext h
    rw [hU, map_one] at h1
    exact xElement_ne_one one_ne_zero h1

end SL2

/-- `GF(p^n)` embeds in `GF(p^(n m))` with image fixed by `x ↦ x ^ (p ^ n)`. -/
theorem exists_galoisField_embedding (p : ℕ) [Fact p.Prime] (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    ∃ ι : GaloisField p n →+* GaloisField p (n * m), ∀ x, ι x ^ (p ^ n) = ι x := by
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := GaloisField p n) (L := GaloisField p (n * m))
    (by rw [GaloisField.finrank p hn, GaloisField.finrank p (Nat.mul_ne_zero hn hm)];
        exact dvd_mul_right _ _)
  refine ⟨φ.toRingHom, fun x => ?_⟩
  show φ x ^ (p ^ n) = φ x
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn
  rw [← map_pow, ← hc, FiniteField.pow_card]

open TauCeti in
/-- **Weak Landazuri–Seitz for `²E6` and `³D4`.** -/
theorem lieQuasirandomWeak_twistedExceptional (d : TauCeti.ValidLieTypeIndex)
    (hd : ∃ q, d.1 = .twistedE6 q ∨ d.1 = .trialityD4 q)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* d.Group) :
    ∃ m : ℕ, IsQuasirandom S m ∧
      (d.fieldOrder : ℝ) ^ (((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * m := by
  obtain ⟨idx, hv⟩ := d
  obtain ⟨q, hq⟩ := hd
  haveI hqp : Fact q.p.Prime := ⟨q.prime_p⟩
  have hq2 : 2 ≤ q.card := by rw [PrimePower.card_def]; exact two_le_primePower_card q
  have hrk : NikolovSegal.T1.untwistedRank idx ≤ 8 := by
    rcases hq with rfl | rfl <;> simp [NikolovSegal.T1.untwistedRank]
  have hfq : TauCeti.ValidLieTypeIndex.fieldOrder ⟨idx, hv⟩ = q.card := by
    rcases hq with rfl | rfl <;>
      simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_twistedE6,
        TauCeti.LieTypeIndex.fieldOrder_trialityD4]
  have hrk' : NikolovSegal.T1.untwistedRank (⟨idx, hv⟩ : TauCeti.ValidLieTypeIndex).1 ≤ 8 := hrk
  rw [hfq]
  letI : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField q.p q.exponent) = q.card := by
    rw [← Nat.card_eq_fintype_card]; exact TypeA.card_galoisField q
  have hexp := q.exponent_pos.ne'
  refine weak_of_hom hS e _ _ 2 hq2 le_rfl (GaloisField q.p q.exponent) hF.ge
    (fun _ => by omega) (fun h => by omega) (fun hs => ?_)
  by_cases h4 : 4 ≤ q.card
  swap
  · exfalso
    have h1 : (q.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : q.card ≤ 3)
    have h2 : (q.card : ℝ) ^ (((NikolovSegal.T1.untwistedRank (⟨idx, hv⟩ : TauCeti.ValidLieTypeIndex).1 : ℝ) + 1) / 10) ≤
        (q.card : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q.card))
        (by have : (NikolovSegal.T1.untwistedRank (⟨idx, hv⟩ : TauCeti.ValidLieTypeIndex).1 : ℝ) ≤ 8 := by exact_mod_cast hrk'
            linarith)
    rw [Real.rpow_one] at h2
    linarith
  rcases hq with rfl | rfl
  · obtain ⟨ι, hι⟩ := exists_galoisField_embedding q.p q.exponent 2 hexp two_ne_zero
    haveI : Fintype (GaloisField q.p (q.exponent * 2)) := Fintype.ofFinite _
    have hcard : Nat.card (GaloisField q.p (q.exponent * 2)) = q.card ^ TwistTag.order .E6 := by
      rw [GaloisField.card _ _ (by omega), PrimePower.card_def, ← pow_mul]; rfl
    obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.twistedE6 q hv _ hcard
      (iterateFrobenius _ q.p q.exponent) (fun x => by
        rw [iterateFrobenius_def, PrimePower.card_def])
    obtain ⟨φ, hφ⟩ := exists_SL2_hom_twisted .E6 _ (iterateFrobenius _ q.p q.exponent)
      ⟨1, by decide⟩ (by decide) _ (hF ▸ h4) ι (fun x => by
        rw [iterateFrobenius_def]; exact hι x)
    exact hom_of_equiv b.symm ⟨φ, hφ⟩
  · obtain ⟨ι, hι⟩ := exists_galoisField_embedding q.p q.exponent 3 hexp three_ne_zero
    haveI : Fintype (GaloisField q.p (q.exponent * 3)) := Fintype.ofFinite _
    have hcard : Nat.card (GaloisField q.p (q.exponent * 3)) = q.card ^ TwistTag.order .D4 := by
      rw [GaloisField.card _ _ (by omega), PrimePower.card_def, ← pow_mul]; rfl
    obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.trialityD4 q hv _ hcard
      (iterateFrobenius _ q.p q.exponent) (fun x => by
        rw [iterateFrobenius_def, PrimePower.card_def])
    obtain ⟨φ, hφ⟩ := exists_SL2_hom_twisted .D4 _ (iterateFrobenius _ q.p q.exponent)
      ⟨2, by decide⟩ (by decide) _ (hF ▸ h4) ι (fun x => by
        rw [iterateFrobenius_def]; exact hι x)
    exact hom_of_equiv b.symm ⟨φ, hφ⟩

end NikolovSegal.KeyThm.T1
