module

public import LeanEval.Ore.Sporadic.HNC2A.Model2

/-!
# HN, the block `C(2A)`: the `CExt` structure for `Kp ≤ PH`
-/

public section

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier Equiv
open CFSG.LeanEval.Ore.ONK (genHom genHom_range acts perm perm_spec perm_unique)

variable {n : ℕ} {pt T1 T2 : ℕ → ℕ}

theorem kk1_smul (hd : EmbData n pt T1 T2) (A : Perm (Fin n)) (hA : ∀ i, (A i).val = T1 i)
    (i : Fin n) : kk1 • emb hd i = emb hd (A i) := by
  show (k1p (emb hd i)) = _
  rw [k1p_emb hd i]
  congr 1
  exact Fin.ext (hA i).symm

theorem kk2_smul (hd : EmbData n pt T1 T2) (B : Perm (Fin n)) (hB : ∀ i, (B i).val = T2 i)
    (i : Fin n) : kk2 • emb hd i = emb hd (B i) := by
  show (k2p (emb hd i)) = _
  rw [k2p_emb hd i]
  congr 1
  exact Fin.ext (hB i).symm

/-- the homomorphism `Kp → Perm (Fin n)` -/
@[expose] noncomputable def phi (hd : EmbData n pt T1 T2) (A B : Perm (Fin n))
    (hA : ∀ i, (A i).val = T1 i) (hB : ∀ i, (B i).val = T2 i) : Kp →* Perm (Fin n) :=
  genHom (emb_inj hd) (kk1_smul hd A hA) (kk2_smul hd B hB)

theorem phi_range (hd : EmbData n pt T1 T2) (A B : Perm (Fin n))
    (hA : ∀ i, (A i).val = T1 i) (hB : ∀ i, (B i).val = T2 i) :
    (phi hd A B hA hB).range = Subgroup.closure ({A, B} : Set (Perm (Fin n))) :=
  genHom_range (emb_inj hd) (kk1_smul hd A hA) (kk2_smul hd B hB)

theorem phi_evalG (hd : EmbData n pt T1 T2) (A B : Perm (Fin n))
    (hA : ∀ i, (A i).val = T1 i) (hB : ∀ i, (B i).val = T2 i) (W : List ℕ) :
    phi hd A B hA hB ⟨wordPH (kExp W), kExp_mem W⟩ = evalG A B W := by
  have := genHom_evalG (emb_inj hd) (kk1_smul hd A hA) (kk2_smul hd B hB) W
  have e : (⟨wordPH (kExp W), kExp_mem W⟩ : Kp) =
      ⟨evalG kk1 kk2 W, evalG_mem_closure kk1 kk2 W⟩ := Subtype.ext (wordPH_kExp W)
  rw [e]
  exact this

/-- the central involution -/
@[expose] noncomputable def z0 : PH := wordPH zW

theorem z0_mem : z0 ∈ Kp := kExp_mem zk

/-- the four facts of `CExt` not involving the cardinalities -/
theorem cext0 (hd : EmbData n pt T1 T2) (A B : Perm (Fin n))
    (hA : ∀ i, (A i).val = T1 i) (hB : ∀ i, (B i).val = T2 i)
    (hkill : ∀ i < n, evalW zW (pt i) = pt i)
    (h1 : eqB (zW ++ k1w) (k1w ++ zW) = true) (h2 : eqB (zW ++ k2w) (k2w ++ zW) = true)
    (hne : neB zW = true) :
    ∃ hz : z0 ∈ Kp, (∀ k ∈ Kp, k * z0 = z0 * k) ∧ z0 ≠ 1 ∧
      phi hd A B hA hB ⟨z0, hz⟩ = 1 := by
  have hzl : ∀ l ∈ zW, l < 4 := fun l hl => kExp_lt zk l hl
  have c1 : z0 * kk1 = kk1 * z0 := by
    have := eqB_sound (u := zW ++ k1w) (v := k1w ++ zW)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact hzl l h
        · exact k1w_lt l h)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact k1w_lt l h
        · exact hzl l h) h1
    exact Subtype.ext (by
      show wordPerm zW * wordPerm k1w = wordPerm k1w * wordPerm zW
      simpa [wordPerm_append] using this)
  have c2 : z0 * kk2 = kk2 * z0 := by
    have := eqB_sound (u := zW ++ k2w) (v := k2w ++ zW)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact hzl l h
        · exact k2w_lt l h)
      (fun l hl => by
        rcases List.mem_append.1 hl with h | h
        · exact k2w_lt l h
        · exact hzl l h) h2
    exact Subtype.ext (by
      show wordPerm zW * wordPerm k2w = wordPerm k2w * wordPerm zW
      simpa [wordPerm_append] using this)
  have hle : Kp ≤ Subgroup.centralizer ({z0} : Set PH) := by
    unfold Kp
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha; exact c1
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha; exact c2
  refine ⟨z0_mem, fun k hk => ?_, ?_, ?_⟩
  · have := hle hk
    rw [Subgroup.mem_centralizer_iff] at this
    exact (this z0 (Set.mem_singleton _)).symm
  · intro h
    exact neB_sound hzl hne (congrArg Subtype.val h)
  · have hσ : ∀ i : Fin n, ((⟨z0, z0_mem⟩ : Kp) : PH) • emb hd i = emb hd ((1 : Perm (Fin n)) i) := by
      intro i
      apply Fin.ext
      show (wordPerm zW (emb hd i) : ℕ) = pt i
      rw [wordPerm_val zW hzl]
      exact hkill i i.isLt
    have hmem : z0 ∈ acts (G := PH) (emb hd) := CFSG.LeanEval.Ore.ONK.mem_acts.2 ⟨1, hσ⟩
    exact (perm_unique (G := PH) (emb_inj hd) ⟨z0, hmem⟩ 1 hσ).symm

/-- the `CExt` structure -/
theorem cext (hd : EmbData n pt T1 T2) (A B : Perm (Fin n))
    (hA : ∀ i, (A i).val = T1 i) (hB : ∀ i, (B i).val = T2 i)
    (hkill : ∀ i < n, evalW zW (pt i) = pt i)
    (h1 : eqB (zW ++ k1w) (k1w ++ zW) = true) (h2 : eqB (zW ++ k2w) (k2w ++ zW) = true)
    (hne : neB zW = true) (N : ℕ)
    (hC : Nat.card (Subgroup.centralizer ({z0} : Set PH)) ≤ N)
    (hQ : N ≤ 2 * Nat.card (Subgroup.closure ({A, B} : Set (Perm (Fin n))))) :
    CExt Kp z0 (phi hd A B hA hB) N := by
  obtain ⟨hz, hc, h1', h2'⟩ := cext0 hd A B hA hB hkill h1 h2 hne
  refine ⟨hz, hc, h1', h2', hC, ?_⟩
  rw [phi_range]; exact hQ

end CFSG.LeanEval.Ore.HNC2A
