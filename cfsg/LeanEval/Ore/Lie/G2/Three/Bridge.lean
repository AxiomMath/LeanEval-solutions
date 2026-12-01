module

public import LeanEval.Ore.Lie.G2.Three.Rho
public import LeanEval.Ore.Lie.G2.Three.Search
public import LeanEval.Ore.Lie.G2.Three.LabData
public import LeanEval.Ore.Lie.G2.Three.SLP
public import LeanEval.Ore.Lie.G2.Three.Decomp

/-!
# G2(3): the group `Gp ≤ Perm (Fin 702)` and the data-to-`Setup` plumbing
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open Equiv CFSG.RankThree.PartTwo.Census.Carrier.G2Three CFSG.LeanEval.Ore.Sporadic

local notation "GL14" => GL (Fin 14) (ZMod 3)

@[expose] noncomputable def Gp : Subgroup P702 := ρ.range

theorem ρ_mem_Gp (g : R3) : ρ g ∈ Gp := MonoidHom.mem_range.2 ⟨g, rfl⟩

theorem mem_Gp_iff (x : P702) : x ∈ Gp ↔ ∃ g, ρ g = x := MonoidHom.mem_range

/-! ### Codes of generators and the SLP -/

@[expose] def CGk (k : ℕ) : ℕ := CG.getD k 0
@[expose] def CGk2 (k : ℕ) : ℕ := mc (CGk k) (CGk k)

@[expose] def E0 : List (ℕ × ℕ) :=
  [(idC, idC), (CGk 0, CGk2 0), (CGk 1, CGk2 1), (CGk 2, CGk2 2), (CGk 3, CGk2 3),
    (CGk2 0, CGk 0), (CGk2 1, CGk 1), (CGk2 2, CGk 2), (CGk2 3, CGk 3)]

@[expose] def Eall : List (ℕ × ℕ) := slpEval E0 prog

theorem cd_ρ_gen_k (k : Fin 4) : cd (ρ (gen4 k)) = CGk k := by
  unfold CGk; exact cd_ρ_gen k

theorem cd_ρ_gen_inv (k : Fin 4) : cd (ρ (gen4 k))⁻¹ = CGk2 k := by
  rw [ρ_inv_gen, cd_mul', cd_ρ_gen_k]; rfl

theorem cd_ρ_genN (k : ℕ) (hk : k < 4) : cd (ρ (gen4 ⟨k, hk⟩)) = CGk k := cd_ρ_gen_k ⟨k, hk⟩

theorem cd_ρ_genN_inv (k : ℕ) (hk : k < 4) : cd (ρ (gen4 ⟨k, hk⟩))⁻¹ = CGk2 k :=
  cd_ρ_gen_inv ⟨k, hk⟩

attribute [irreducible] CGk CGk2

theorem Eall_valid : SlpValid Gp Eall := by
  apply slpEval_valid
  intro e he
  simp only [E0, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Gp.one_mem, by simp [cd_one], by simp [cd_one]⟩
  · exact ⟨ρ (gen4 ⟨0, by omega⟩), ρ_mem_Gp _, cd_ρ_genN 0 (by omega), cd_ρ_genN_inv 0 (by omega)⟩
  · exact ⟨ρ (gen4 ⟨1, by omega⟩), ρ_mem_Gp _, cd_ρ_genN 1 (by omega), cd_ρ_genN_inv 1 (by omega)⟩
  · exact ⟨ρ (gen4 ⟨2, by omega⟩), ρ_mem_Gp _, cd_ρ_genN 2 (by omega), cd_ρ_genN_inv 2 (by omega)⟩
  · exact ⟨ρ (gen4 ⟨3, by omega⟩), ρ_mem_Gp _, cd_ρ_genN 3 (by omega), cd_ρ_genN_inv 3 (by omega)⟩
  · exact ⟨(ρ (gen4 ⟨0, by omega⟩))⁻¹, Gp.inv_mem (ρ_mem_Gp _), cd_ρ_genN_inv 0 (by omega), by rw [inv_inv]; exact cd_ρ_genN 0 (by omega)⟩
  · exact ⟨(ρ (gen4 ⟨1, by omega⟩))⁻¹, Gp.inv_mem (ρ_mem_Gp _), cd_ρ_genN_inv 1 (by omega), by rw [inv_inv]; exact cd_ρ_genN 1 (by omega)⟩
  · exact ⟨(ρ (gen4 ⟨2, by omega⟩))⁻¹, Gp.inv_mem (ρ_mem_Gp _), cd_ρ_genN_inv 2 (by omega), by rw [inv_inv]; exact cd_ρ_genN 2 (by omega)⟩
  · exact ⟨(ρ (gen4 ⟨3, by omega⟩))⁻¹, Gp.inv_mem (ρ_mem_Gp _), cd_ρ_genN_inv 3 (by omega), by rw [inv_inv]; exact cd_ρ_genN 3 (by omega)⟩

@[expose] def TsOf (i : ℕ) : List ℕ := (Tidx.getD i []).map fun k => (Eall.getD k (idC, idC)).1

/-! ### Boolean checks -/

@[expose] def eAt (k : ℕ) : ℕ × ℕ := Eall.getD k (idC, idC)

@[expose] def fixOK : Bool := (List.range 3).all fun i => (Tidx.getD i []).all fun k =>
  (List.range i).all fun j => dg (eAt k).1 j == j

@[expose] def ptsOK : Bool := (List.range 3).all fun i =>
  decide (((Tidx.getD i []).map fun k => dg (eAt k).1 i).Nodup)

@[expose] def oneOK : Bool := (List.range 3).all fun i =>
  (Tidx.getD i []).any fun k => (eAt k).1 == idC

@[expose] def cardOK : Bool :=
  decide (4245696 ≤ (Tidx.getD 0 []).length * ((Tidx.getD 1 []).length * (Tidx.getD 2 []).length))

@[expose] def labInvOK (k : ℕ) : Bool :=
  (List.range 702).all fun p => (List.range 702).all fun q =>
    labf LTabR (dg (CGk k) p) (dg (CGk k) q) == labf LTabR p q

/-! ### The transversal data -/

noncomputable def eperm (k : ℕ) : P702 := Classical.choose (Eall_valid.getD k)

theorem eperm_mem (k : ℕ) : eperm k ∈ Gp := (Classical.choose_spec (Eall_valid.getD k)).1

theorem cd_eperm (k : ℕ) : cd (eperm k) = (eAt k).1 := (Classical.choose_spec (Eall_valid.getD k)).2.1

theorem cd_eperm_inv (k : ℕ) : cd (eperm k)⁻¹ = (eAt k).2 :=
  (Classical.choose_spec (Eall_valid.getD k)).2.2

theorem app_eperm (k j : ℕ) (hj : j < 702) : app (eperm k) j = dg (eAt k).1 j := by
  rw [← cd_eperm, dg_cd _ hj]

open Classical in
noncomputable def Tset (i : ℕ) : Finset P702 := ((Tidx.getD i []).map eperm).toFinset

theorem mem_Tset {i : ℕ} {t : P702} : t ∈ Tset i ↔ ∃ k ∈ Tidx.getD i [], eperm k = t := by
  simp [Tset]

theorem nodup_pts (hpts : ptsOK = true) {i : ℕ} (hi : i < 3) :
    ((Tidx.getD i []).map fun k => dg (eAt k).1 i).Nodup := by
  have h := (List.all_eq_true.1 hpts) i (List.mem_range.2 hi)
  simpa using h

theorem nodup_eperm (hpts : ptsOK = true) {i : ℕ} (hi : i < 3) :
    ((Tidx.getD i []).map eperm).Nodup := by
  have h := nodup_pts hpts hi
  refine List.Nodup.of_map (fun t => app t i) ?_
  rw [List.map_map]
  convert h using 1
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp]
  exact app_eperm k i (by omega)

theorem tData (hfix : fixOK = true) (hpts : ptsOK = true) (hone : oneOK = true)
    (hcard : cardOK = true) (hcardGp : Nat.card Gp = 4245696) : TData Gp Tset := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i _ t ht
    obtain ⟨k, -, rfl⟩ := mem_Tset.1 ht
    exact eperm_mem k
  · intro i hi t ht j hj
    obtain ⟨k, hk, rfl⟩ := mem_Tset.1 ht
    have h := (List.all_eq_true.1 hfix) i (List.mem_range.2 hi)
    have h2 := (List.all_eq_true.1 h) k hk
    have h3 := (List.all_eq_true.1 h2) j (List.mem_range.2 hj)
    rw [app_eperm k j (by omega)]
    simpa using h3
  · intro i hi t ht s hs hts
    obtain ⟨k, hk, rfl⟩ := mem_Tset.1 ht
    obtain ⟨k', hk', rfl⟩ := mem_Tset.1 hs
    rw [app_eperm k i (by omega), app_eperm k' i (by omega)] at hts
    have := List.inj_on_of_nodup_map (nodup_pts hpts hi) hk hk' hts
    rw [this]
  · intro i hi
    have h := (List.all_eq_true.1 hone) i (List.mem_range.2 hi)
    obtain ⟨k, hk, hk1⟩ := List.any_eq_true.1 h
    rw [beq_iff_eq] at hk1
    refine mem_Tset.2 ⟨k, hk, ?_⟩
    apply cd_injective (n := 702)
    rw [cd_eperm, hk1, cd_one]
  · have hc : (Tset 0).card = (Tidx.getD 0 []).length := by
      simp only [Tset]
      rw [List.toFinset_card_of_nodup (nodup_eperm hpts (by omega)), List.length_map]
    have hc1 : (Tset 1).card = (Tidx.getD 1 []).length := by
      simp only [Tset]
      rw [List.toFinset_card_of_nodup (nodup_eperm hpts (by omega)), List.length_map]
    have hc2 : (Tset 2).card = (Tidx.getD 2 []).length := by
      simp only [Tset]
      rw [List.toFinset_card_of_nodup (nodup_eperm hpts (by omega)), List.length_map]
    rw [hc, hc1, hc2, hcardGp]
    simpa [cardOK] using hcard

end CFSG.LeanEval.Ore.G2S
