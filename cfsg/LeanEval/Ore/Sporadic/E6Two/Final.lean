module

public import LeanEval.Ore.Sporadic.E6Two.SSAct
public import LeanEval.Ore.Sporadic.E6Two.PermChk
public import LeanEval.Ore.Sporadic.E6Two.CheckB
public import LeanEval.Ore.Sporadic.E6Two.SS.CheckAll
public import LeanEval.Ore.Sporadic.E6Two.SS.CheckExtra
public import LeanEval.Ore.Sporadic.CertKit.Cover
public import LeanEval.Ore.Sporadic.CertKit.Decomp

/-!
# The cover theorem for the matrix group `G1` from the `CertKit` certificate
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

open CFSG.LeanEval.Ore.CertKit CFSG.LeanEval.Ore.CertKit.E6Two CFSG.KC.Enum CFSG.KS CFSG.KS.Raw
  CFSG.KS.Raw.Orb Equiv

/-- Reduction of a natural number into `Fin n`. -/
@[expose] def ofNatFin (n : ℕ) (hn : 0 < n) (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt x hn⟩

theorem prep_of_fwd (n w P : ℕ) (hn : 0 < n) (αL : List ℕ)
    (h : ∀ x : Fin n, pg w (mask w) P x = αL.getD x.1 0 % n) (σ : Perm (Fin n))
    (hσ : ∀ i, σ i = ofNatFin n hn (αL.getD i.1 0)) : PRep n w P σ := by
  intro x
  rw [hσ x, h x]; rfl

theorem prep_of_inv (n w P : ℕ) (hn : 0 < n) (αL : List ℕ)
    (hlt : ∀ x : Fin n, pg w (mask w) P x < n)
    (hinv : ∀ x : Fin n, αL.getD (pg w (mask w) P x) 0 = x.1) (σ : Perm (Fin n))
    (hσ : ∀ i, σ (ofNatFin n hn (αL.getD i.1 0)) = i) : PRep n w P σ := by
  intro x
  have h1 := hσ ⟨pg w (mask w) P x, hlt x⟩
  have h2 : ofNatFin n hn (αL.getD (pg w (mask w) P x) 0) = x := by
    apply Fin.ext
    show αL.getD (pg w (mask w) P x) 0 % n = x.1
    rw [hinv x]; exact Nat.mod_eq_of_lt x.2
  simp only [h2] at h1
  exact (congrArg Fin.val h1).symm

theorem getD_map_fst (l : List (ℕ × List ℕ)) (n : ℕ) :
    (l.map (·.1)).getD n 0 = (l.getD n (0, [])).1 := by
  by_cases h : n < l.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have h' : l.length ≤ n := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h']

theorem conj_prod_map {M N : Type*} [Group M] [Group N] (ρ : M →* N) (P Q F : M) :
    ρ (P * F * P⁻¹ * (Q * F * Q⁻¹)) = ρ P * ρ F * (ρ P)⁻¹ * (ρ Q * ρ F * (ρ Q)⁻¹) := by
  simp

variable {k : Type*} [Field k] {Gam : Type*} [Group Gam] [Finite Gam]
  {mat : Gam →* Module.End k (Fin 27 →₀ k)} {ω : k} {G : Subgroup Gam} {gens : Fin 24 → Gam}

/-- **The cover theorem for the matrix group.** -/
theorem two_cover_abstract (C : ActCtx mat ω G SSD.data gens) :
    ∀ a ∈ G, ∃ P ∈ G, ∃ Q ∈ G,
      a = P * (gens 0 * gens 15 * gens 6 * gens 22) * P⁻¹ *
        (Q * (gens 0 * gens 15 * gens 6 * gens 22) * Q⁻¹) := by
  classical
  let gG : Fin 24 → G := fun i => ⟨gens i, gens_mem C i⟩
  let ρ := rho C
  have hρ : ∀ (i : Fin 24) (e : Fin 119), (ρ (gG i) e).1 = (sigL i.1).getD e.1 0 := by
    intro i e
    show (rho C ⟨gens i, gens_mem C i⟩ e).1 = _
    rw [rho_gen C i e]
    unfold sigL
    exact (getD_map_fst _ _).symm
  have hlt : ∀ (i : Fin 24) (e : Fin 119), (sigL i.1).getD e.1 0 < 119 := by
    intro i e; rw [← hρ]; exact (ρ (gG i) e).2
  have hmul2 : ∀ (i j : Fin 24) (e : Fin 119), (ρ (gG i * gG j) e).1 =
      (sigL i.1).getD ((sigL j.1).getD e.1 0) 0 := by
    intro i j e
    rw [map_mul, Perm.mul_apply, hρ i, hρ j]
  have hA : ∀ e : Fin 119, (ρ (gG 13 * gG 3) e).1 = alphaL.getD e.1 0 := by
    intro e; rw [hmul2]; exact permA e
  have hB : ∀ e : Fin 119, (ρ (gG 11 * gG 16) e).1 = betaL.getD e.1 0 := by
    intro e; rw [hmul2]; exact permB e
  have hF : ∀ e : Fin 119, (ρ (gG 0 * gG 15 * gG 6 * gG 22) e).1 = fL.getD e.1 0 := by
    intro e
    simp only [map_mul, Perm.mul_apply, hρ]
    exact permF e
  have hn : 0 < data.n := by decide
  let A' : Perm (Fin 119) := ρ (gG 13 * gG 3)
  let B' : Perm (Fin 119) := ρ (gG 11 * gG 16)
  let F' : Perm (Fin 119) := ρ (gG 0 * gG 15 * gG 6 * gG 22)
  have hAn : ∀ i : Fin data.n, A' i = ofNatFin data.n hn (alphaL.getD i.1 0) := by
    intro i
    apply Fin.ext
    show (ρ (gG 13 * gG 3) i).1 = _
    rw [hA i]
    exact (Nat.mod_eq_of_lt (by rw [← hA i]; exact (ρ (gG 13 * gG 3) i).2)).symm
  have hBn : ∀ i : Fin data.n, B' i = ofNatFin data.n hn (betaL.getD i.1 0) := by
    intro i
    apply Fin.ext
    show (ρ (gG 11 * gG 16) i).1 = _
    rw [hB i]
    exact (Nat.mod_eq_of_lt (by rw [← hB i]; exact (ρ (gG 11 * gG 16) i).2)).symm
  have hFn : ∀ i : Fin data.n, F' i = ofNatFin data.n hn (fL.getD i.1 0) := by
    intro i
    apply Fin.ext
    show (ρ (gG 0 * gG 15 * gG 6 * gG 22) i).1 = _
    rw [hF i]
    exact (Nat.mod_eq_of_lt (by rw [← hF i]; exact (ρ (gG 0 * gG 15 * gG 6 * gG 22) i).2)).symm
  have hAinv : ∀ i : Fin data.n, A'⁻¹ (ofNatFin data.n hn (alphaL.getD i.1 0)) = i := by
    intro i; rw [← hAn i]; exact Equiv.symm_apply_apply _ _
  have hBinv : ∀ i : Fin data.n, B'⁻¹ (ofNatFin data.n hn (betaL.getD i.1 0)) = i := by
    intro i; rw [← hBn i]; exact Equiv.symm_apply_apply _ _
  have hCA : data.E.PR data.CA A' := prep_of_fwd _ _ _ hn alphaL pgA A' hAn
  have hCAi : data.E.PR data.CAi A'⁻¹ := prep_of_inv _ _ _ hn alphaL pgAi_lt pgAi _ hAinv
  have hCB : data.E.PR data.CB B' := prep_of_fwd _ _ _ hn betaL pgB B' hBn
  have hCBi : data.E.PR data.CBi B'⁻¹ := prep_of_inv _ _ _ hn betaL pgBi_lt pgBi _ hBinv
  have hCF : data.E.PR (data.Eall.getD fNode (data.E.idC, data.E.idC)).1 F' :=
    prep_of_fwd _ _ _ hn fL pgF F' hFn
  let Gp : Subgroup (Perm (Fin 119)) := Subgroup.closure {A', B'}
  have GF : GenFacts data Gp A' B' :=
    { hmn := by decide
      closure := rfl
      hA := hCA
      hAi := hCAi
      hB := hCB
      hBi := hCBi }
  have hGcard : Nat.card G ≤ 197406720 := by
    have h1 := C.H.card_le gens C.hG C.hgen C.hX24
    have h2 : SSD.data.card = 197406720 := SSD.card_eq
    omega
  have hrange_le : Nat.card ρ.range ≤ 197406720 :=
    le_trans (Nat.card_le_card_of_surjective _ ρ.rangeRestrict_surjective) hGcard
  have hGp_le : Gp ≤ ρ.range := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (rfl | rfl)
    · exact ⟨gG 13 * gG 3, rfl⟩
    · exact ⟨gG 11 * gG 16, rfl⟩
  have hle : Nat.card Gp ≤ data.order :=
    le_trans (Subgroup.card_le_of_le hGp_le) hrange_le
  have GpF : GpFacts data Gp A' B' := GpFacts.ofDecomp GF decompOK_true hle
  obtain ⟨f, hfG, hfc, hcover⟩ := cover_of_certs GpF fNode RNode labInvOK_true coverOK_true TsOK_true
    fxOK_true repOKf_all realOK_true sumOK_true classOK_all pairOK_all
  have hfF : f = F' := data.E.pr_unique hfc hCF
  have hcardGp : Nat.card Gp = 197406720 := GpF.card
  have hGp_eq : Gp = ρ.range :=
    Subgroup.eq_of_le_of_card_ge hGp_le (by rw [hcardGp]; exact hrange_le)
  have hinj : Function.Injective ρ := by
    have hsurj := ρ.rangeRestrict_surjective
    have hbij := hsurj.bijective_of_nat_card_le (by
      have : Nat.card ρ.range = 197406720 := by rw [← hGp_eq]; exact hcardGp
      rw [this]; exact hGcard)
    intro x y h
    exact hbij.1 (Subtype.ext h)
  intro a ha
  have hmem : ρ ⟨a, ha⟩ ∈ Gp := by rw [hGp_eq]; exact ⟨_, rfl⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := hcover _ hmem
  rw [hGp_eq] at hp hq
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  rw [hfF] at hpq
  have key : (⟨a, ha⟩ : G) = P * (gG 0 * gG 15 * gG 6 * gG 22) * P⁻¹ *
      (Q * (gG 0 * gG 15 * gG 6 * gG 22) * Q⁻¹) := by
    apply hinj
    rw [conj_prod_map, hpq]
    exact rfl
  refine ⟨P.1, P.2, Q.1, Q.2, ?_⟩
  exact congrArg Subtype.val key

/-- Assembling the context from the checked data. -/
theorem mkActCtx (hinj : Function.Injective mat) (h2 : (2 : k) = 0) (hω : ω * ω = ω + 1)
    (hG : G = Subgroup.closure (Set.range gens))
    (hgen : ∀ i : Fin 24, PRG mat ω (SSD.data.Xg i) (gens i)) :
    ActCtx mat ω G SSD.data gens := by
  have hX24 : 24 ≤ SSD.data.X.length := by rw [SSD.X_len]; norm_num
  have hgm : ∀ i : Fin 24, gens i ∈ G := fun i => by rw [hG]; exact Subgroup.subset_closure ⟨i, rfl⟩
  refine ⟨⟨hinj, h2, hω, ?_, SSD.tidOK_true, SSD.par_all, SSD.sch_all, SSD.levOK_true,
    SSD.extraOK_true⟩, SSD.fixOK_true, SSD.distOK_true, SSD.m_eq, SSD.len0, hG, hgen, hX24⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
  have hi24 : i < 24 := (by simpa using hi : i < 24 ∧ _).1
  have hx : SSD.data.Xg i = (SSD.data.X.take 24)[i]'hi := by
    unfold SSData.Xg
    rw [getD_of_lt _ _ _ (by rw [SSD.X_len]; omega), List.getElem_take]
  rw [← hx]
  exact ⟨gens ⟨i, hi24⟩, hgm _, hgen ⟨i, hi24⟩⟩

end CFSG.LeanEval.Ore.E6Two
