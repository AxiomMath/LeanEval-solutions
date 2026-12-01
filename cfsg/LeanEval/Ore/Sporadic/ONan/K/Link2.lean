module

public import LeanEval.Ore.Sporadic.ONan.K.Link

/-!
# O'Nan, class certificate of `L3(7):2`: the link theorem
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.ONK

open Equiv Pointwise CFSG.LeanEval.Ore.CertKitFast CFSG.Sporadic.ON CFSG.Sporadic.ON.Native

/-- **Link.**  The Boolean checks give the class data of the line stabiliser `H`. -/
theorem link (D : CertData) (Pm : Pre) (BE : ℕ)
    (hE : ∀ x σ, D.E.PR x σ ↔ ∀ k : Fin D.n, rd 9 x k.val = (σ k).val)
    (hpts : Pm.ptsOK = true) (hinj : Pm.injOK = true)
    (hTA : Pm.tabOK Pm.TA = true) (hTB : Pm.tabOK Pm.TB = true)
    (hactA : Pm.actOK Pm.wA Pm.TA = true) (hactB : Pm.actOK Pm.wB Pm.TB = true)
    (hrA : rootOK Pm.wA = true) (hrB : rootOK Pm.wB = true)
    (hb : bOK Pm.n BE D.n = true) (hs : sOK Pm.n BE D.n = true)
    (heA : eOK Pm.n BE Pm.TA D.CA = true) (heB : eOK Pm.n BE Pm.TB D.CB = true)
    (hpA : pOK D.n D.CA D.CAi = true) (hpB : pOK D.n D.CB D.CBi = true)
    (hm : D.m ≤ D.n) (hdec : D.decompOK = true) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true) (W : List (List ℕ))
    (hrep : (List.range D.K).all (D.repOK' W) = true) (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true ∨ D.pairOK k j = true)
    (hcard : Nat.card (MulAction.stabilizer J line0) = D.order) (hFC : D.FC = []) :
    ∃ r : Fin D.K → MulAction.stabilizer J line0,
      (∀ k, ((r k : MulAction.stabilizer J line0) : J) = gw (expand Pm.wA Pm.wB (W.getD k []))) ∧
      (∀ k, r k ≠ 1) ∧
      (∀ k, Nat.card (Subgroup.centralizer ({r k} : Set (MulAction.stabilizer J line0))) ≤ D.Nk k) ∧
      (∀ j k, j ≠ k → ¬ IsConj (r j) (r k)) ∧
      D.order ≤ 1 + ∑ k : Fin D.K, D.order / D.Nk k := by
  classical
  -- the action on the points and on the blocks
  obtain ⟨A, hAv, hAa⟩ := perm_of_act hpts hinj Pm.wA Pm.TA hTA hactA
  obtain ⟨B, hBv, hBa⟩ := perm_of_act hpts hinj Pm.wB Pm.TB hTB hactB
  have hℓ : Function.Injective (emb hpts) := emb_inj hpts hinj
  obtain ⟨A', hA'v, hA'i⟩ : ∃ A' : P D.n, (∀ k : Fin D.n, (A' k).val = rd 9 D.CA k.val) ∧
      ∀ k : Fin D.n, (A'⁻¹ k).val = rd 9 D.CAi k.val :=
    ⟨mkPerm hpA, mkPerm_apply hpA, mkPerm_inv_apply hpA⟩
  obtain ⟨B', hB'v, hB'i⟩ : ∃ B' : P D.n, (∀ k : Fin D.n, (B' k).val = rd 9 D.CB k.val) ∧
      ∀ k : Fin D.n, (B'⁻¹ k).val = rd 9 D.CBi k.val :=
    ⟨mkPerm hpB, mkPerm_apply hpB, mkPerm_inv_apply hpB⟩
  have hβA := beta_equiv' hb heA A' hA'v A hAv
  have hβB := beta_equiv' hb heB B' hB'v B hBv
  have ha' := smul_blockSet hAa hβA
  have hb' := smul_blockSet hBa hβB
  have hℓ' : Function.Injective (blockSet (emb hpts) (beta hb)) :=
    blockSet_inj hℓ (beta_surj hb hs)
  set a := gw Pm.wA with ha
  set b := gw Pm.wB with hb_
  have hstab : Subgroup.closure ({a, b} : Set J) ≤ MulAction.stabilizer J line0 := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact gw_stab _ hrA
    · exact gw_stab _ hrB
  haveI : Finite (MulAction.stabilizer J line0) := inferInstance
  -- the certificate
  obtain ⟨Gp, hGp⟩ : ∃ Gp : Subgroup (P D.n), Gp = Subgroup.closure ({A', B'} : Set (P D.n)) :=
    ⟨_, rfl⟩
  have hrange := genHom_range hℓ' ha' hb'
  have hGle : Nat.card (Subgroup.closure ({A', B'} : Set (P D.n))) ≤ D.order := by
    have h1 : Nat.card (genHom hℓ' ha' hb').range ≤
        Nat.card (Subgroup.closure ({a, b} : Set J)) :=
      Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    have h2 : Nat.card (Subgroup.closure ({a, b} : Set J)) ≤
        Nat.card (MulAction.stabilizer J line0) :=
      Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hstab)
    rw [hrange] at h1
    exact le_trans h1 (le_trans h2 hcard.le)
  have G : GenFacts D Gp A' B' :=
    { hmn := hm
      closure := hGp
      hA := (hE D.CA A').2 fun k => (hA'v k).symm
      hAi := (hE D.CAi A'⁻¹).2 fun k => (hA'i k).symm
      hB := (hE D.CB B').2 fun k => (hB'v k).symm
      hBi := (hE D.CBi B'⁻¹).2 fun k => (hB'i k).symm }
  have F : GpFacts D Gp A' B' := GpFacts.ofDecomp G hdec (hGp ▸ hGle)
  obtain ⟨τ, hτv, hτ1, hτc, hτn, hτs⟩ := class_data F hlab hcov hTs hfx W hrep hsum hcls hpair hFC
  -- the isomorphism
  obtain ⟨e0, hec0⟩ := equiv_of_bridge hℓ' ha' hb' (MulAction.stabilizer J line0) hstab
    (by rw [hcard, ← hGp, F.card])
  let e : MulAction.stabilizer J line0 ≃* Gp := e0.trans (MulEquiv.subgroupCongr hGp.symm)
  have hec : ∀ (g : J) (hg : g ∈ Subgroup.closure ({a, b} : Set J)),
      ((e ⟨g, hstab hg⟩ : Gp) : P D.n) = genHom hℓ' ha' hb' ⟨g, hg⟩ := fun g hg => hec0 g hg
  have hmemC : ∀ k : Fin D.K, gw (expand Pm.wA Pm.wB (W.getD k [])) ∈
      Subgroup.closure ({a, b} : Set J) := fun k => by
    rw [gw_expand]; exact evalG_mem_closure a b _
  have hmemS : ∀ k : Fin D.K, gw (expand Pm.wA Pm.wB (W.getD k [])) ∈
      MulAction.stabilizer J line0 := fun k => hstab (hmemC k)
  have he : ∀ k : Fin D.K, e ⟨gw (expand Pm.wA Pm.wB (W.getD k [])), hmemS k⟩ = τ k := by
    intro k
    apply Subtype.ext
    rw [hτv k, hec _ (hmemC k)]
    have : (⟨gw (expand Pm.wA Pm.wB (W.getD k [])), hmemC k⟩ :
        Subgroup.closure ({a, b} : Set J)) =
        ⟨evalG a b (W.getD k []), evalG_mem_closure a b _⟩ := by
      apply Subtype.ext; exact gw_expand _ _ _
    rw [this, genHom_evalG]
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := class_transfer e τ (fun k => D.Nk k)
    (fun k => gw (expand Pm.wA Pm.wB (W.getD k []))) hmemS he hτ1 hτc hτn
  refine ⟨r, hr1, hr2, hr3, hr4, ?_⟩
  have := hτs
  rw [F.card] at this
  exact this

end CFSG.LeanEval.Ore.ONK
