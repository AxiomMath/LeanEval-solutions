module

public import LeanEval.Ore.Sporadic.E6Two.SSProof

/-!
# The Schreier–Sims order bound for the matrix group
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

open CFSG.LeanEval.Ore.SS

variable {k : Type*} [Field k] {Gam : Type*} [Group Gam] [Finite Gam]
  {mat : Gam →* Module.End k (Fin 27 →₀ k)} {ω : k} {G : Subgroup Gam} {D : SSData}

/-- Hypotheses of the order bound, as one structure. -/
structure SSHyp (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k) (G : Subgroup Gam)
    (D : SSData) : Prop where
  inj : Function.Injective mat
  h2 : (2 : k) = 0
  hω : ω * ω = ω + 1
  gensValid : ∀ c ∈ D.X.take 24, Valid mat ω G c
  tid : D.tidOK = true
  par : ∀ i < D.m, D.parOK i = true
  sch : ∀ i < D.m, ∀ k < D.X.length, D.schOK i k = true
  lev : D.levOK = true
  ex : D.extraOK = true

theorem SSHyp.valid_X (H : SSHyp mat ω G D) : ∀ k < D.X.length, Valid mat ω G (D.Xg k) := by
  intro k hk
  have hex := H.ex
  unfold SSData.extraOK at hex
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hex
  obtain ⟨hlen, hex⟩ := hex
  by_cases hk24 : k < 24
  · apply H.gensValid
    have : D.Xg k = D.X[k] := by unfold SSData.Xg; exact getD_of_lt _ _ _ hk
    rw [this]
    refine List.mem_iff_getElem.2 ⟨k, by simp; omega, ?_⟩
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = 24 + j := ⟨k - 24, by omega⟩
    rw [hex j (by omega)]
    have hall := valid_Eall D H.h2 H.hω H.gensValid
    by_cases hj : D.extraNodes.getD j 0 < D.Eall.length
    · rw [getD_of_lt _ _ _ hj]
      exact hall _ (List.getElem_mem hj)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact valid_idC H.h2

theorem SSHyp.lev_lt (H : SSHyp mat ω G D) : ∀ k < D.X.length, D.lev.getD k 0 < D.m := by
  intro k hk
  have hl := H.lev
  unfold SSData.levOK at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
  obtain ⟨hlen, hl⟩ := hl
  rw [getD_of_lt _ _ _ (by omega)]
  exact hl _ (List.getElem_mem _)

/-- Transversal elements are valid and lie in `⟨Xs i⟩`. -/
theorem SSHyp.T_mem (H : SSHyp mat ω G D) (i : ℕ) (hi : i < D.m) :
    ∀ n, ∀ e < D.lenT i, (D.dep.getD i []).getD e 0 = n →
      Valid mat ω G (D.Tg i e) ∧ dec mat ω G (D.Tg i e) ∈ Subgroup.closure (Xs D mat ω G i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e he hdep
    by_cases he0 : e = 0
    · subst he0
      have h1 := H.tid
      unfold SSData.tidOK at h1
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h1
      have h0 : D.Tg i 0 = idC := (h1 i hi).2
      rw [h0]
      refine ⟨valid_idC H.h2, ?_⟩
      rw [dec_eq mat ω G H.inj G.one_mem (PRG_idC mat ω H.h2)]
      exact one_mem _
    · have hp := H.par i hi
      unfold SSData.parOK at hp
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hp
      rcases hp e he with h0 | ⟨⟨⟨⟨hk, hl⟩, hq⟩, hd⟩, heq⟩
      · exact absurd h0 he0
      · set q := (D.par.getD i []).getD e (0, 0) with hqdef
        obtain ⟨ihv, ihm⟩ := ih _ (by omega) q.2 hq rfl
        have hxv := H.valid_X q.1 hk
        have hv : Valid mat ω G (D.Tg i e) := by rw [heq]; exact valid_mul H.h2 H.hω hxv ihv
        refine ⟨hv, ?_⟩
        obtain ⟨gx, hgx, hgxc⟩ := hxv
        obtain ⟨gt, hgt, hgtc⟩ := ihv
        have e1 : dec mat ω G (D.Xg q.1) = gx := dec_eq mat ω G H.inj hgx hgxc
        have e2 : dec mat ω G (D.Tg i q.2) = gt := dec_eq mat ω G H.inj hgt hgtc
        have e3 : dec mat ω G (D.Tg i e) = gx * gt := by
          rw [heq]
          exact dec_eq mat ω G H.inj (G.mul_mem hgx hgt) (PRG_mul mat ω H.h2 H.hω hgxc hgtc)
        rw [e3]
        refine mul_mem (Subgroup.subset_closure ?_) ?_
        · exact ⟨q.1, hk, hl, e1.symm⟩
        · rw [← e2]; exact ihm

theorem SSHyp.chain_ex (H : SSHyp mat ω G D) : ∀ (s : List ℕ) (j0 : ℕ),
    (∀ j < s.length, s.getD j 0 < D.lenT (j0 + j)) → j0 + s.length ≤ D.m →
    ∃ g ∈ siftN (Tl D mat ω G) j0 s.length, PRG mat ω (D.chain j0 s) g := by
  intro s
  induction s with
  | nil =>
    intro j0 _ _
    exact ⟨1, by simp [siftN], PRG_idC mat ω H.h2⟩
  | cons a ss ih =>
    intro j0 hb hle
    have ha : a < D.lenT j0 := by simpa using hb 0 (by simp)
    obtain ⟨g', hg', hpg'⟩ := ih (j0 + 1) (fun j hj => by
      have := hb (j + 1) (by simp; omega)
      simpa [show j0 + (j + 1) = j0 + 1 + j by omega] using this) (by simp at hle; omega)
    obtain ⟨hv, hm⟩ := H.T_mem j0 (by simp at hle; omega) _ a ha rfl
    obtain ⟨gt, hgt, hgtc⟩ := hv
    have e1 : dec mat ω G (D.Tg j0 a) = gt := dec_eq mat ω G H.inj hgt hgtc
    refine ⟨gt * g', ?_, ?_⟩
    · refine ⟨gt, ?_, g', hg', rfl⟩
      exact (mem_Tl D).2 ⟨a, ha, e1.symm⟩
    · show PRG mat ω (mulC (D.Tg j0 a) (D.chain (j0 + 1) ss)) _
      exact PRG_mul mat ω H.h2 H.hω hgtc hpg'

/-- The Schreier equation of the data. -/
theorem SSHyp.sch_eq (H : SSHyp mat ω G D) (i : ℕ) (hi : i < D.m) (kx : ℕ) (hkx : kx < D.X.length)
    (hl : i ≤ D.lev.getD kx 0) (e : ℕ) (he : e < D.lenT i) :
    (((D.sch.getD i []).getD kx []).getD e (0, [])).1 < D.lenT i ∧
    ∃ s ∈ siftN (Tl D mat ω G) (i + 1) (D.m - (i + 1)),
      dec mat ω G (D.Xg kx) * dec mat ω G (D.Tg i e) =
        dec mat ω G (D.Tg i (((D.sch.getD i []).getD kx []).getD e (0, [])).1) * s := by
  have hsc := H.sch i hi kx hkx
  unfold SSData.schOK at hsc
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at hsc
  rcases hsc with hlt | hsc
  · omega
  obtain ⟨⟨⟨he', hlen⟩, hbd⟩, heq⟩ := hsc e he
  set r := (((D.sch.getD i []).getD kx []).getD e (0, [])) with hr
  refine ⟨he', ?_⟩
  obtain ⟨g, hg, hgc⟩ := H.chain_ex r.2 (i + 1) (fun j hj => hbd j (by omega)) (by omega)
  have hlen' : r.2.length = D.m - (i + 1) := hlen
  rw [hlen'] at hg
  obtain ⟨hvt, -⟩ := H.T_mem i hi _ e he rfl
  obtain ⟨hvt', -⟩ := H.T_mem i hi _ r.1 he' rfl
  obtain ⟨gx, hgx, hgxc⟩ := H.valid_X kx hkx
  obtain ⟨gt, hgt, hgtc⟩ := hvt
  obtain ⟨gt', hgt', hgtc'⟩ := hvt'
  have e1 : dec mat ω G (D.Xg kx) = gx := dec_eq mat ω G H.inj hgx hgxc
  have e2 : dec mat ω G (D.Tg i e) = gt := dec_eq mat ω G H.inj hgt hgtc
  have e3 : dec mat ω G (D.Tg i r.1) = gt' := dec_eq mat ω G H.inj hgt' hgtc'
  refine ⟨g, hg, ?_⟩
  rw [e1, e2, e3]
  apply PRG_unique mat ω H.inj (c := mulC (D.Xg kx) (D.Tg i e))
  · exact PRG_mul mat ω H.h2 H.hω hgxc hgtc
  · rw [heq]; exact PRG_mul mat ω H.h2 H.hω hgtc' hgc

/-- `G` is contained in the products of transversal elements. -/
theorem SSHyp.G_sub (H : SSHyp mat ω G D) (gens : Fin 24 → Gam)
    (hG : G = Subgroup.closure (Set.range gens))
    (hgen : ∀ i : Fin 24, PRG mat ω (D.Xg i) (gens i)) (hX24 : 24 ≤ D.X.length) :
    (G : Set Gam) ⊆ siftN (Tl D mat ω G) 0 D.m := by
  have hmono : ∀ i, Xs D mat ω G (i + 1) ⊆ Xs D mat ω G i := by
    rintro i x ⟨k, hk, hl, rfl⟩
    exact ⟨k, hk, by omega, rfl⟩
  have hone : ∀ i < D.m, (1 : Gam) ∈ Tl D mat ω G i := by
    intro i hi
    have h1 := H.tid
    unfold SSData.tidOK at h1
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h1
    refine (mem_Tl D).2 ⟨0, (h1 i hi).1, ?_⟩
    rw [(h1 i hi).2, dec_eq mat ω G H.inj G.one_mem (PRG_idC mat ω H.h2)]
  have hT : ∀ i < D.m, ∀ t ∈ Tl D mat ω G i, t ∈ Subgroup.closure (Xs D mat ω G i) := by
    intro i hi t ht
    obtain ⟨e, he, rfl⟩ := (mem_Tl D).1 ht
    exact (H.T_mem i hi _ e he rfl).2
  have hS : ∀ i < D.m, ∀ x ∈ Xs D mat ω G i, ∀ t ∈ Tl D mat ω G i, ∃ t' ∈ Tl D mat ω G i,
      ∃ s ∈ siftN (Tl D mat ω G) (i + 1) (D.m - (i + 1)), x * t = t' * s := by
    intro i hi x hx t ht
    obtain ⟨kx, hkx, hl, rfl⟩ := hx
    obtain ⟨e, he, rfl⟩ := (mem_Tl D).1 ht
    obtain ⟨he', s, hs, heq⟩ := H.sch_eq i hi kx hkx hl e he
    exact ⟨_, (mem_Tl D).2 ⟨_, he', rfl⟩, s, hs, heq⟩
  have hX : Xs D mat ω G D.m ⊆ {1} := by
    rintro x ⟨k, hk, hl, rfl⟩
    have := H.lev_lt k hk
    omega
  have hcl : Subgroup.closure (Xs D mat ω G 0) = G := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x ⟨k, hk, -, rfl⟩
      exact (dec_spec mat ω G (H.valid_X k hk)).1
    · refine hG.le.trans ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨i, rfl⟩
      apply Subgroup.subset_closure
      have hgi : gens i ∈ G := by rw [hG]; exact Subgroup.subset_closure ⟨i, rfl⟩
      exact ⟨i, by omega, Nat.zero_le _, (dec_eq mat ω G H.inj hgi (hgen i)).symm⟩
  have := closure_subset_siftN D.m (Xs D mat ω G) (Tl D mat ω G) hmono hone hT hS hX D.m le_rfl
  rw [Nat.sub_self, hcl] at this
  exact this

theorem SSHyp.card_le (H : SSHyp mat ω G D) (gens : Fin 24 → Gam)
    (hG : G = Subgroup.closure (Set.range gens))
    (hgen : ∀ i : Fin 24, PRG mat ω (D.Xg i) (gens i)) (hX24 : 24 ≤ D.X.length) :
    Nat.card G ≤ D.card := by
  have h := H.G_sub gens hG hgen hX24
  have h1 : Nat.card G = (G : Set Gam).ncard := Nat.card_coe_set_eq _
  rw [h1]
  refine le_trans (Set.ncard_le_ncard h (Set.toFinite _)) ?_
  have := siftN_card (Tl D mat ω G) 0 D.m
  unfold SSData.card
  refine le_trans this (le_of_eq ?_)
  exact Finset.prod_congr rfl fun i _ => by simpa using Tl_length D i

end CFSG.LeanEval.Ore.E6Two
