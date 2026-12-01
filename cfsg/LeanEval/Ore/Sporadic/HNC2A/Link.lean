module

public import LeanEval.Ore.Sporadic.HNC2A.Model3
public import LeanEval.Ore.Sporadic.HNC2A.PermW
public import LeanEval.Ore.Sporadic.CertKitFast.Chain
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp
public import LeanEval.Ore.Sporadic.ONan.K.Rep

/-!
# HN, the block `C(2A)`: the link between the certificate for `HS.2` and `Kp`
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier Equiv
open CFSG.LeanEval.Ore.CertKitFast (CertData GenFacts GpFacts P)

/-- **Link.**  From the Boolean checks of the certificate: a quotient `ψ : Kp → Gp` with `CExt`, and
the centraliser bounds for the images of the words `W k`. -/
theorem link (D : CertData) (w : ℕ)
    (hE : ∀ x σ, D.E.PR x σ ↔ ∀ k : Fin D.n, rd w x k.val = (σ k).val)
    (pt : ℕ → ℕ) (hd : EmbData D.n pt (rd w D.CA) (rd w D.CB))
    (hpA : pOKw w D.n D.CA D.CAi = true) (hpB : pOKw w D.n D.CB D.CBi = true)
    (hkill : ∀ i < D.n, evalW zW (pt i) = pt i)
    (h1 : eqB (zW ++ k1w) (k1w ++ zW) = true) (h2 : eqB (zW ++ k2w) (k2w ++ zW) = true)
    (hne : neB zW = true)
    (hm : D.m ≤ D.n) (hdec : D.decompOK = true) (hlab : D.labInvOK = true)
    (hcov : D.coverOK = true) (hTs : D.TsOK = true) (hfx : D.fxOK = true) (W C U : List (List ℕ))
    (hW : ∀ k < D.K, W.getD k [] = U.getD k [] ++ C.getD k [] ++ invE (U.getD k []))
    (hU : ∀ k < D.K, ∀ l ∈ U.getD k [], l < 4)
    (hrep : (List.range D.K).all (D.repOK' W) = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hC : Nat.card (Subgroup.centralizer ({z0} : Set PH)) ≤ 2 * D.order) :
    ∃ (ψ : Kp →* Subgroup.closure ({mkPermW hpA, mkPermW hpB} : Set (P D.n))),
      CExt Kp z0 ψ (2 * D.order) ∧ Nat.card (Subgroup.closure ({mkPermW hpA, mkPermW hpB} : Set (P D.n))) = D.order ∧
      ∃ τ : Fin D.K → Subgroup.closure ({mkPermW hpA, mkPermW hpB} : Set (P D.n)),
        (∀ k : Fin D.K, ψ ⟨wordPH (kExp (C.getD k [])), kExp_mem _⟩ = τ k) ∧ (∀ k, τ k ≠ 1) ∧
        (∀ k : Fin D.K, Nat.card (Subgroup.centralizer ({τ k} : Set _)) ≤ D.Nk k) := by
  classical
  set A : P D.n := mkPermW hpA with hAd
  set B : P D.n := mkPermW hpB with hBd
  have hA : ∀ i : Fin D.n, (A i).val = rd w D.CA i.val := fun i => rfl
  have hB : ∀ i : Fin D.n, (B i).val = rd w D.CB i.val := fun i => rfl
  obtain ⟨hz, hcm, hz1, hk⟩ := cext0 hd A B hA hB hkill h1 h2 hne
  have hle := range_le hz hcm hz1 hk hC
  rw [phi_range] at hle
  have hle' : Nat.card (Subgroup.closure ({A, B} : Set (P D.n))) ≤ D.order := Nat.le_of_mul_le_mul_left hle (by norm_num)
  have G : GenFacts D (Subgroup.closure ({A, B} : Set (P D.n))) A B :=
    { hmn := hm
      closure := rfl
      hA := (hE D.CA A).2 fun k => (hA k).symm
      hAi := (hE D.CAi A⁻¹).2 fun k => (mkPermW_inv_apply hpA k).symm
      hB := (hE D.CB B).2 fun k => (hB k).symm
      hBi := (hE D.CBi B⁻¹).2 fun k => (mkPermW_inv_apply hpB k).symm }
  have F : GpFacts D (Subgroup.closure ({A, B} : Set (P D.n))) A B :=
    GpFacts.ofDecomp G hdec hle'
  have hcard : 2 * D.order ≤ 2 * Nat.card (Subgroup.closure ({A, B} : Set (P D.n))) := by
    rw [F.card]
  have hx := cext hd A B hA hB hkill h1 h2 hne (2 * D.order) hC hcard
  have hx' := hx.restrict (Subgroup.closure ({A, B} : Set (P D.n))) (by rw [phi_range])
  refine ⟨_, hx', F.card, ?_⟩
  have hex : ∀ k : Fin D.K, D.E.PR (D.repC k) (CFSG.LeanEval.Ore.CertKitFast.evalG A B (W.getD k [])) ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0)
        (CFSG.LeanEval.Ore.CertKitFast.evalG A B (W.getD k []) ^ e)) ∧
      CFSG.LeanEval.Ore.CertKitFast.evalG A B (W.getD k []) ≠ 1 ∧ D.ordL.getD k 1 ≤ D.pw :=
    fun k => CFSG.LeanEval.Ore.CertKitFast.rep_spec' F.toGenFacts W hrep k k.2
  have hG : ∀ k : Fin D.K, CFSG.LeanEval.Ore.CertKitFast.evalG A B (W.getD k []) ∈
      Subgroup.closure ({A, B} : Set (P D.n)) := fun k =>
    CFSG.LeanEval.Ore.CertKitFast.evalG_mem F.toGenFacts _
  have hmem : ∀ V : List ℕ, HNC2A.evalG A B V ∈ Subgroup.closure ({A, B} : Set (P D.n)) := fun V =>
    CFSG.LeanEval.Ore.CertKitFast.evalG_mem F.toGenFacts V
  have hconj : ∀ k : Fin D.K, (⟨HNC2A.evalG A B (W.getD k []), hmem _⟩ :
      Subgroup.closure ({A, B} : Set (P D.n))) =
      ⟨HNC2A.evalG A B (U.getD k []), hmem _⟩ * ⟨HNC2A.evalG A B (C.getD k []), hmem _⟩ *
        ⟨HNC2A.evalG A B (U.getD k []), hmem _⟩⁻¹ := by
    intro k
    apply Subtype.ext
    show HNC2A.evalG A B (W.getD k []) = _
    rw [hW k k.2, evalG_append, evalG_append, evalG_invE A B _ (hU k k.2)]
    rfl
  refine ⟨fun k => ⟨HNC2A.evalG A B (C.getD k []), hmem _⟩, fun k => ?_, fun k h => ?_, fun k => ?_⟩
  · apply Subtype.ext
    exact phi_evalG hd A B hA hB (C.getD k [])
  · apply (hex k).2.2.1
    have h' := hconj k
    have h2 : (⟨HNC2A.evalG A B (C.getD k []), hmem _⟩ : Subgroup.closure ({A, B} : Set (P D.n))) = 1 := h
    rw [h2] at h'
    simp only [mul_one, mul_inv_cancel] at h'
    exact congrArg Subtype.val h'
  · have hord : D.ordK k k ≤ D.pw := max_le (hex k).2.2.2 (hex k).2.2.2
    have hc := CFSG.LeanEval.Ore.CertKitFast.cent_card F hlab hcov hTs hfx k k.2 _ (hG k) (hex k).1
      (hex k).2.1 hord (hcls k k.2)
    refine le_trans ?_ hc
    have := card_cent_le_conj
      (⟨HNC2A.evalG A B (C.getD k []), hmem _⟩ : Subgroup.closure ({A, B} : Set (P D.n)))
      ⟨HNC2A.evalG A B (U.getD k []), hmem _⟩
    rw [← hconj k] at this
    exact this

end CFSG.LeanEval.Ore.HNC2A
