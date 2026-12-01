module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.NarrowComb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.NarrowSwap
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN

/-! # Structure of the narrow section `N/K` (NS12 Lemma 3.8 setting)

`N ≤ G_s` with `[N,G_s] = N`, `D = N ∩ ⋂ {bad kernels}` with `[D,G_s] ≤ K ≤ D`: then `N/K` is a
central product of pairwise commuting perfect normal subgroups `T_j` of `G/K`, each a *swapped
pair* of quasisimple groups (a bad chief factor `S × S` of `G` with no simple chief factors, so
some generator `gᵢ` interchanges the two components). -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm
open scoped commutatorElement

section Family

variable {G : Type u} [Group G] [Finite G]

theorem normal_iInf' {ι : Sort*} (f : ι → Subgroup G) [∀ i, (f i).Normal] : (⨅ i, f i).Normal :=
  ⟨fun n hn g => by
    simp only [Subgroup.mem_iInf] at hn ⊢
    intro i
    exact (inferInstance : (f i).Normal).conj_mem n (hn i) g⟩

/-- An irredundant family of bad kernels with the same intersection. -/
theorem exists_irred (N : Subgroup G) :
    ∃ (ι : Type u) (_ : Fintype ι) (M : ι → Subgroup G), (∀ j, IsBadBelow N (M j)) ∧
      N ⊓ ⨅ j, M j = N ⊓ ⨅ (M' : Subgroup G) (_ : IsBadBelow N M'), M' ∧
      ∀ j, ¬ (N ⊓ ⨅ l : {l // l ≠ j}, M l ≤ M j) := by
  classical
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  haveI : Fintype (Subgroup G) := Fintype.ofFinite _
  let P : Finset (Subgroup G) → Prop := fun F => (∀ M ∈ F, IsBadBelow N M) ∧
      N ⊓ ⨅ M ∈ F, M = N ⊓ ⨅ (M' : Subgroup G) (_ : IsBadBelow N M'), M'
  have hP : ∃ F, P F := ⟨Finset.univ.filter (IsBadBelow N ·), by simp, by simp⟩
  obtain ⟨F, hF, hmin⟩ := (wellFounded_lt (α := Finset (Subgroup G))).has_min {F | P F} hP
  have hi : (⨅ j : {M // M ∈ F}, (j : Subgroup G)) = ⨅ M ∈ F, M := iInf_subtype
  refine ⟨{M // M ∈ F}, inferInstance, fun j => j.1, fun j => hF.1 j.1 j.2, ?_, ?_⟩
  · rw [hi]; exact hF.2
  · intro j hj
    refine hmin (F.erase j.1) ⟨fun M hM => hF.1 M (Finset.mem_of_mem_erase hM), ?_⟩
      (Finset.erase_ssubset j.2)
    rw [← hF.2]
    apply le_antisymm
    · intro x hx
      rw [Subgroup.mem_inf] at hx ⊢
      refine ⟨hx.1, ?_⟩
      simp only [Subgroup.mem_iInf] at hx ⊢
      intro M hM
      by_cases hMj : M = j.1
      · subst hMj
        refine hj ⟨hx.1, Subgroup.mem_iInf.mpr fun l => ?_⟩
        exact hx.2 l.1.1 (Finset.mem_erase.mpr ⟨fun h => l.2 (Subtype.ext h), l.1.2⟩)
      · exact hx.2 M (Finset.mem_erase.mpr ⟨hMj, hM⟩)
    · exact inf_le_inf_left _ (iInf₂_mono' fun M hM => ⟨M, Finset.mem_of_mem_erase hM, le_rfl⟩)

end Family

section CRT

variable {G : Type u} [Group G]

theorem comm_sup_le (A M : Subgroup G) [M.Normal] : ⁅A ⊔ M, A ⊔ M⁆ ≤ ⁅A, A⁆ ⊔ M := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨a', ha', m', hm', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
  have h : (QuotientGroup.mk' M) ⁅a * m, a' * m'⁆ ∈ ⁅A, A⁆.map (QuotientGroup.mk' M) := by
    refine ⟨⁅a, a'⁆, Subgroup.commutator_mem_commutator ha ha', ?_⟩
    simp [commutatorElement_def, (QuotientGroup.eq_one_iff m).mpr hm,
      (QuotientGroup.eq_one_iff m').mpr hm']
  have := Subgroup.mem_comap.mpr h
  rw [QuotientGroup.comap_map_mk', sup_comm] at this
  exact this

end CRT

theorem narrow_structure {G : Type u} [Group G] [Finite G] {r : ℕ} (g : Fin r → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N K Gs : Subgroup G) [N.Normal] [K.Normal]
    [Gs.Normal] (hKN : K ≤ N) (hNGs : ⁅N, Gs⁆ = N)
    (D : Subgroup G) (hD : D = N ⊓ ⨅ (M : Subgroup G) (_ : IsBadBelow N M), M)
    (hKD : K ≤ D) (hDK : ⁅D, Gs⁆ ≤ K)
    (hns : ∀ M : Subgroup G, IsBadBelow N M →
      ∃ M' : Subgroup G, M < M' ∧ M' < N ∧ ∀ a ∈ N, ∀ m ∈ M', a * m * a⁻¹ ∈ M') :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (T : J → Subgroup (G ⧸ K)),
      (∀ j, (T j).Normal) ∧
      (∀ j, T j ≤ N.map (QuotientGroup.mk' K)) ∧
      (∀ j j', j ≠ j' → ∀ a ∈ T j, ∀ b ∈ T j', Commute a b) ∧
      (∀ x ∈ N, (x : G ⧸ K) ∈ ⨆ j, T j) ∧
      ∀ j, ∃ i, IsSwapPair (T j) ((g i : G) : G ⧸ K) := by
  classical
  obtain ⟨ι, hι, M, hbad, hDeq, hirr⟩ := exists_irred N
  have hMn : ∀ j, (M j).Normal := fun j => (hbad j).1
  have hD' : D = N ⊓ ⨅ j, M j := hD.trans hDeq.symm
  let A : ι → Subgroup G := fun j => N ⊓ ⨅ l : {l // l ≠ j}, M l
  have hAn : ∀ j, (A j).Normal := fun j => by
    haveI : ∀ l : {l // l ≠ j}, (M l).Normal := fun l => hMn l.1
    haveI := normal_iInf' (fun l : {l // l ≠ j} => M l)
    exact inferInstance
  have hAle : ∀ j l, l ≠ j → A j ≤ M l := fun j l h x hx => Subgroup.mem_iInf.mp hx.2 ⟨l, h⟩
  have hAN : ∀ j, A j ≤ N := fun j => inf_le_left
  have hAD : ∀ j, A j ⊓ M j = D := by
    intro j
    ext x
    constructor
    · rintro ⟨hxA, hxM⟩
      rw [hD']
      refine ⟨hxA.1, Subgroup.mem_iInf.mpr fun l => ?_⟩
      by_cases h : l = j
      · subst h; exact hxM
      · exact hAle j l h hxA
    · intro hx
      rw [hD'] at hx
      exact ⟨⟨hx.1, Subgroup.mem_iInf.mpr fun l => Subgroup.mem_iInf.mp hx.2 l.1⟩,
        Subgroup.mem_iInf.mp hx.2 j⟩
  have hAM : ∀ j, A j ⊔ M j = N := by
    intro j
    haveI := hAn j
    haveI := hMn j
    rcases (hbad j).2.2.1 (A j ⊔ M j) inferInstance le_sup_right
      (sup_le (hAN j) (hbad j).2.1.le) with h | h
    · exact absurd (le_sup_left.trans h.le) (hirr j)
    · exact h
  have hper : ∀ j, ⁅A j, A j⁆ ⊔ M j = N := by
    intro j
    haveI := hAn j
    haveI := hMn j
    rcases (hbad j).2.2.1 (⁅A j, A j⁆ ⊔ M j) inferInstance le_sup_right
      (sup_le ((Subgroup.commutator_le_self _).trans (hAN j)) (hbad j).2.1.le) with h | h
    · exfalso
      apply (hbad j).2.2.2.1
      calc ⁅N, N⁆ = ⁅A j ⊔ M j, A j ⊔ M j⁆ := by rw [hAM j]
        _ ≤ ⁅A j, A j⁆ ⊔ M j := comm_sup_le _ _
        _ ≤ M j := h.le
    · exact h
  have hcrt : ∀ s : Finset ι, ∀ n ∈ N, ∃ p ∈ ⨆ j ∈ s, ⁅A j, A j⁆,
      ∃ m ∈ N ⊓ ⨅ l ∈ s, M l, p * m = n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n hn
      exact ⟨1, Subgroup.one_mem _, n, ⟨hn, by simp⟩, one_mul n⟩
    | insert a s ha ih =>
      intro n hn
      obtain ⟨p, hp, m, hm, rfl⟩ := ih n hn
      haveI := hMn a
      obtain ⟨c, hc, m2, hm2, hcm⟩ := Subgroup.mem_sup_of_normal_right.mp ((hper a).ge hm.1)
      have hcA : c ∈ A a := (Subgroup.commutator_le_self _) hc
      refine ⟨p * c, ?_, m2, ⟨(hbad a).2.1.le hm2, ?_⟩, ?_⟩
      · rw [Finset.iSup_insert]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hp) (Subgroup.mem_sup_left hc)
      · refine Subgroup.mem_iInf.mpr fun l => Subgroup.mem_iInf.mpr fun hl => ?_
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact hm2
        · have hla : l ≠ a := fun h => ha (h ▸ hl)
          have hml : m ∈ M l := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hm.2 l) hl
          have hcl : c ∈ M l := hAle a l hla hcA
          have : c⁻¹ * m ∈ M l := Subgroup.mul_mem _ (Subgroup.inv_mem _ hcl) hml
          rw [← hcm] at this
          simpa using this
      · rw [mul_assoc, hcm]
  have hNGs' : N ≤ Gs := by
    have := Subgroup.commutator_le_right N Gs
    rwa [hNGs] at this
  have hDN : ⁅D, N⁆ ≤ K := (Subgroup.commutator_mono le_rfl hNGs').trans hDK
  let mk := QuotientGroup.mk' K
  have hsurj := QuotientGroup.mk'_surjective K
  have hAA : ∀ j l, j ≠ l → A j ⊓ A l ≤ D := by
    intro j l hjl x hx
    rw [hD']
    refine ⟨hAN j hx.1, Subgroup.mem_iInf.mpr fun k => ?_⟩
    by_cases hk : k = j
    · rw [hk]; exact hAle l j hjl hx.2
    · exact hAle j k hk hx.1
  have hcommT : ∀ j l, j ≠ l → ⁅⁅A j, A j⁆, A l⁆ ≤ K := by
    intro j l hjl
    haveI := hAn j
    haveI := hAn l
    have hc : ⁅A j, A l⁆ ≤ D :=
      (le_inf (Subgroup.commutator_le_left _ _) (Subgroup.commutator_le_right _ _)).trans
        (hAA j l hjl)
    have hc' : ⁅A l, A j⁆ ≤ D :=
      (le_inf (Subgroup.commutator_le_right _ _) (Subgroup.commutator_le_left _ _)).trans
        (hAA j l hjl)
    have h1 : ⁅⁅A j, A l⁆, A j⁆ ≤ K := (Subgroup.commutator_mono hc (hAN j)).trans hDN
    have h2 : ⁅⁅A l, A j⁆, A j⁆ ≤ K := (Subgroup.commutator_mono hc' (hAN j)).trans hDN
    exact three_sub K (A j) (A j) (A l) h1 h2
  let T : ι → Subgroup (G ⧸ K) := fun j => ⁅(A j).map mk, (A j).map mk⁆
  have hTn : ∀ j, (T j).Normal := fun j => by
    haveI : ((A j).map mk).Normal := (hAn j).map mk hsurj
    exact Subgroup.commutator_normal _ _
  haveI := hTn
  have hTmap : ∀ j, T j = (⁅A j, A j⁆).map mk := fun j => (Subgroup.map_commutator _ _ _).symm
  have hmemT : ∀ j, ∀ x ∈ ⁅A j, A j⁆, mk x ∈ T j := fun j x hx => by
    rw [hTmap]; exact ⟨x, hx, rfl⟩
  have hTcomm : ∀ j j', j ≠ j' → ∀ a ∈ T j, ∀ b ∈ T j', Commute a b := by
    intro j l hjl a ha b hb
    rw [hTmap] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have : ⁅a', b'⁆ ∈ K := hcommT j l hjl
      (Subgroup.commutator_mem_commutator ha' ((Subgroup.commutator_le_self _) hb'))
    have h1 : mk ⁅a', b'⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr this
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  set P : Subgroup (G ⧸ K) := ⨆ j, T j with hP
  have hPn : P.Normal := inferInstance
  have hPmem : ∀ p ∈ ⨆ j ∈ (Finset.univ : Finset ι), ⁅A j, A j⁆, mk p ∈ P := by
    intro p hp
    have : (⨆ j ∈ (Finset.univ : Finset ι), ⁅A j, A j⁆) ≤ P.comap mk :=
      iSup₂_le fun j _ x hx => Subgroup.mem_iSup_of_mem j (hmemT j x hx)
    exact this hp
  have hcover : ∀ x ∈ N, mk x ∈ P := by
    have hle : ⁅N, Gs⁆ ≤ P.comap mk := by
      rw [Subgroup.commutator_le]
      intro n hn s hs
      obtain ⟨p, hp, m, hm, rfl⟩ := hcrt Finset.univ n hn
      have hmD : m ∈ D := by
        rw [hD']
        refine ⟨hm.1, Subgroup.mem_iInf.mpr fun l => ?_⟩
        exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hm.2 l) (Finset.mem_univ l)
      have hds : mk m * mk s = mk s * mk m := by
        have : ⁅m, s⁆ ∈ K := hDK (Subgroup.commutator_mem_commutator hmD hs)
        have h1 : mk ⁅m, s⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr this
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
        exact h1
      have hpP := hPmem p hp
      show mk ⁅p * m, s⁆ ∈ P
      rw [map_commutatorElement]
      have : ⁅mk (p * m), mk s⁆ = mk p * (mk s * (mk p)⁻¹ * (mk s)⁻¹) := by
        simp only [commutatorElement_def, map_mul, map_inv]
        have h2 : mk m * mk s * (mk m)⁻¹ = mk s := by
          rw [hds]; group
        calc mk p * mk m * mk s * (mk p * mk m)⁻¹ * (mk s)⁻¹
            = mk p * (mk m * mk s * (mk m)⁻¹) * (mk p)⁻¹ * (mk s)⁻¹ := by group
          _ = _ := by rw [h2]; group
      rw [this]
      exact P.mul_mem hpP (hPn.conj_mem _ (P.inv_mem hpP) (mk s))
    intro x hx
    exact hle (hNGs.ge hx)
  refine ⟨ι, hι, inferInstance, T, hTn, fun j => ?_, hTcomm, hcover, fun j => ?_⟩
  · exact (Subgroup.commutator_le_self _).trans (Subgroup.map_mono (hAN j))
  · haveI := hAn j
    haveI := hMn j
    exact narrow_swap g hg K N (M j) (A j) (hKD.trans (hAD j).ge) (by rw [hAD j]; exact hDN)
      (hAN j) (hAM j) (hbad j) (hns _ (hbad j))

end NikolovSegal.RelComm.AcceptSeries
