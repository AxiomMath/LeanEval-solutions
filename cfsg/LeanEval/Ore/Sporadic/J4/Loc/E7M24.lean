module

public import LeanEval.Ore.Sporadic.J4.Loc.E7M24Dat

/-!
# `M24`: `|G24 ∩ C(ξ)| ≤ 42` for `ξ = τ₁ τ₂⁻¹` (class `7A`)

An element `g` commuting with `ξ` is determined by the images of the base `[0,3,17,1,2,4]`
(`g(ξ^k b) = ξ^k g(b)`), and these images lie in the finite list `goodL` of Golay-preserving bijections.
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.KC.J4Five CFSG.KC.J4Count CFSG.KC.J4Q CertificateChecks.KernelJ4Count.Five
  CFSG.QuasithinUnique.Vol2Native.L239.J4Pairs Equiv Subgroup

@[expose] def inv2 : List Nat := [18, 14, 6, 22, 8, 7, 19, 4, 20, 1, 3, 21, 2, 16, 17, 11, 9, 5, 13, 0, 23, 15, 12, 10]

/-- `ξ = τ₁ τ₂⁻¹`, the image in `M24` of `x7` -/
noncomputable abbrev xi7 : Perm (Fin 24) := tauOf 1 * (tauOf 2)⁻¹

theorem pf_inv2 : ∀ i < 24, pf (tauOf 2)⁻¹ i = getN 0 inv2 i := by
  intro i hi
  have hj : getN 0 inv2 i < 24 := by
    revert i; decide +kernel
  have h2 : pf (tauOf 2) (getN 0 inv2 i) = i := by
    rw [pf_tau (k := 2) (by norm_num) _ hj]
    revert i; decide +kernel
  conv_lhs => rw [← h2]
  exact pf_inv_pf _ hj

theorem pf_xi7 : ∀ i < 24, pf xi7 i = getN 0 z7 i := by
  intro i hi
  have hj : pf (tauOf 2)⁻¹ i < 24 := pf_lt _ hi
  rw [pf_mul _ _ hi, pf_tau (k := 1) (by norm_num) _ hj, pf_inv2 i hi]
  revert i; decide +kernel

theorem xi7_fix (x : Nat) (hx : x < 24) : pf xi7 x = x ↔ x ∈ [0, 3, 17] := by
  rw [pf_xi7 x hx]
  revert x; decide +kernel

theorem cover7 : ∀ y < 24, getN 0 decI y < 6 ∧ zPow z7 (getN 0 decK y) (getN 0 base7 (getN 0 decI y)) = y := by
  decide +kernel

theorem pf_bld {g : Perm (Fin 24)} (hc : Commute g xi7) {y : Nat} (hy : y < 24) :
    pf g y = bldL (base7.map (pf g)) y := by
  obtain ⟨hi, hcov⟩ := cover7 y hy
  have hb : getN 0 base7 (getN 0 decI y) < 24 := by revert y; decide +kernel
  unfold bldL
  rw [getN_map _ (by show _ < 6; exact hi), zPow_pf pf_xi7 _ (pf_lt g hb)]
  conv_lhs => rw [← hcov]
  rw [zPow_pf pf_xi7 _ hb, ← pf_mul _ _ hb, ← pf_mul _ _ hb, ← (hc.pow_right (getN 0 decK y)).eq]

theorem comm_of_mem {g : Perm (Fin 24)}
    (hg : g ∈ G24 ⊓ Subgroup.centralizer ({xi7} : Set (Perm (Fin 24)))) : Commute g xi7 := by
  have h := (Subgroup.mem_inf.1 hg).2
  rw [Subgroup.mem_centralizer_singleton_iff] at h
  exact h

theorem card_cent_xi7_le :
    Nat.card ↥(G24 ⊓ Subgroup.centralizer ({xi7} : Set (Perm (Fin 24)))) ≤ 42 := by
  classical
  set Cg := G24 ⊓ Subgroup.centralizer ({xi7} : Set (Perm (Fin 24)))
  have hcomm : ∀ g : Cg, Commute (g : Perm (Fin 24)) xi7 := fun g => comm_of_mem g.2
  have hmemF : ∀ (g : Cg) (f : Nat), f ∈ [0, 3, 17] → pf (g : Perm (Fin 24)) f ∈ [0, 3, 17] := by
    intro g f hf
    have hf24 : f < 24 := by simp at hf; omega
    have hg24 := pf_lt (g : Perm (Fin 24)) hf24
    rw [← xi7_fix _ hg24, ← pf_mul _ _ hf24, ← (comm_of_mem g.2).eq, pf_mul _ _ hf24, (xi7_fix f hf24).2 hf]
  have hmemN : ∀ (g : Cg) (r : Nat), r ∈ [1, 2, 4] → pf (g : Perm (Fin 24)) r ∈ Nn := by
    intro g r hr
    have hr24 : r < 24 := by simp at hr; omega
    have hg24 := pf_lt (g : Perm (Fin 24)) hr24
    have hnF : r ∉ [0, 3, 17] := by simp at hr; simp; omega
    have hnF' : pf (g : Perm (Fin 24)) r ∉ [0, 3, 17] := by
      intro h
      apply hnF
      have e := (xi7_fix _ hg24).2 h
      rw [← pf_mul _ _ hr24, ← (comm_of_mem g.2).eq, pf_mul _ _ hr24] at e
      have := pf_inj (g : Perm (Fin 24)) _ (pf_lt _ hr24) _ hr24 e
      rw [← (xi7_fix r hr24)]
      exact this
    have key : ∀ x < 24, x ∉ [0, 3, 17] → x ∈ Nn := by decide +kernel
    exact key _ hg24 hnF'
  have hperm : ∀ u ∈ [0, 3, 17], ∀ v ∈ [0, 3, 17], ∀ w ∈ [0, 3, 17], u ≠ v → u ≠ w → v ≠ w →
      [u, v, w] ∈ permsF := by decide +kernel
  have hmem : ∀ g : Cg, (base7.map (pf (g : Perm (Fin 24)))) ∈ goodL := by
    intro g
    have hg := Subgroup.mem_inf.1 g.2
    unfold goodL
    rw [List.mem_filter]
    constructor
    · have h0 := hmemF g 0 (by simp)
      have h3 := hmemF g 3 (by simp)
      have h17 := hmemF g 17 (by simp)
      have n1 := hmemN g 1 (by simp)
      have n2 := hmemN g 2 (by simp)
      have n4 := hmemN g 4 (by simp)
      have hinj := pf_inj (g : Perm (Fin 24))
      have d03 : pf (g : Perm (Fin 24)) 0 ≠ pf (g : Perm (Fin 24)) 3 := fun e => by
        have := hinj _ (by norm_num) _ (by norm_num) e; omega
      have d017 : pf (g : Perm (Fin 24)) 0 ≠ pf (g : Perm (Fin 24)) 17 := fun e => by
        have := hinj _ (by norm_num) _ (by norm_num) e; omega
      have d317 : pf (g : Perm (Fin 24)) 3 ≠ pf (g : Perm (Fin 24)) 17 := fun e => by
        have := hinj _ (by norm_num) _ (by norm_num) e; omega
      have hp := hperm _ h0 _ h3 _ h17 d03 d017 d317
      unfold candL
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨_, hp, _, n1, _, n2, _, n4, rfl⟩
    · unfold okL
      rw [Bool.and_eq_true]
      constructor
      · rw [genOK_congr (g := pf (g : Perm (Fin 24))) (fun i hi => (pf_bld (comm_of_mem g.2) hi).symm)]
        exact gen_G24 _ hg.1
      · rw [decide_eq_true_iff]
        have e : (List.range 24).map (bldL (base7.map (pf (g : Perm (Fin 24))))) =
            (List.range 24).map (pf (g : Perm (Fin 24))) :=
          List.map_congr_left fun i hi => (pf_bld (comm_of_mem g.2) (List.mem_range.1 hi)).symm
        rw [e]
        exact (List.nodup_range).map_on fun x hx y hy e =>
          pf_inj (g : Perm (Fin 24)) x (List.mem_range.1 hx) y (List.mem_range.1 hy) e
  have hinj : Function.Injective (fun g : Cg => (⟨base7.map (pf (g : Perm (Fin 24))),
      List.mem_toFinset.2 (hmem g)⟩ : {L // L ∈ goodL.toFinset})) := by
    intro g g' e
    have e' : base7.map (pf (g : Perm (Fin 24))) = base7.map (pf (g' : Perm (Fin 24))) :=
      congrArg Subtype.val e
    apply Subtype.ext
    apply pf_ext
    intro i hi
    rw [pf_bld (comm_of_mem g.2) hi, pf_bld (comm_of_mem g'.2) hi, e']
  calc Nat.card Cg ≤ Nat.card {L // L ∈ goodL.toFinset} := Nat.card_le_card_of_injective _ hinj
    _ = goodL.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ goodL.length := List.toFinset_card_le _
    _ ≤ 42 := card_good

end CFSG.LeanEval.Ore.J4Loc
