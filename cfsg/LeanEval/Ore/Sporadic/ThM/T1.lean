module

public import LeanEval.Ore.Sporadic.ThM.Rep
public import LeanEval.Ore.Sporadic.ThM.Cent
public import CFSG.Certificates.Kernel.Th.ExprSound
public import CFSG.Sporadic.Th.Recog.MFactsB.QCount

/-!
# T1: class-size bound `|C_M(g)| ≤ |M| / n` from `n` explicit distinct conjugates
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem card_cent_mul_le {G : Type*} [Group G] [Finite G] (g : G) (S : Finset G)
    (hS : ∀ s ∈ S, ∃ c : G, c * g * c⁻¹ = s) :
    Nat.card (Subgroup.centralizer {g} : Subgroup G) * S.card ≤ Nat.card G := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  have e := Subgroup.nat_card_centralizer_nat_card_stabilizer g
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) g
  have h2 : (S : Set G) ⊆ MulAction.orbit (ConjAct G) g := by
    intro s hs
    obtain ⟨c, hc⟩ := hS s hs
    exact ⟨ConjAct.toConjAct c, by simpa [ConjAct.smul_def] using hc⟩
  have h3 : S.card ≤ Nat.card (MulAction.orbit (ConjAct G) g) := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard h2 (Set.toFinite _)).trans_eq (Nat.card_coe_set_eq _).symm
  have h4 : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.toConjAct.symm.toEquiv
  simp only [← Nat.card_eq_fintype_card] at h1
  rw [e, ← h4, ← h1]
  exact Nat.mul_le_mul_right _ h3 |>.trans_eq' (mul_comm _ _)

theorem T1_gen {G : Type*} [Group G] (H : Subgroup G) [Finite H] (g : G) (hg : g ∈ H)
    (hC : ∀ t, t ∈ Subgroup.centralizer ({g} : Set G) → t ∈ H) (S : Finset G)
    (hSmem : ∀ s ∈ S, s ∈ H) (hconj : ∀ s ∈ S, ∃ c ∈ H, c * g * c⁻¹ = s) :
    Nat.card (Subgroup.centralizer ({g} : Set G)) * S.card ≤ Nat.card H := by
  classical
  set g' : H := ⟨g, hg⟩ with hg'
  have step1 : Nat.card (Subgroup.centralizer ({g} : Set G)) ≤
      Nat.card (Subgroup.centralizer ({g'} : Set H)) := by
    refine Nat.card_le_card_of_injective
      (fun t => ⟨⟨t.1, hC t.1 t.2⟩, ?_⟩) ?_
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 t.2)
    · intro a b hab
      exact Subtype.ext (congrArg (fun u => (u.1 : G)) hab)
  let S' : Finset H := S.subtype (· ∈ H)
  have hS'card : S'.card = S.card := by rw [Finset.card_subtype, Finset.filter_true_of_mem hSmem]
  have hS : ∀ s ∈ S', ∃ c : H, c * g' * c⁻¹ = s := by
    intro s hs
    have hs' : (s : G) ∈ S := (Finset.mem_subtype.1 hs)
    obtain ⟨c, hc, hcs⟩ := hconj _ hs'
    exact ⟨⟨c, hc⟩, Subtype.ext hcs⟩
  have h1 := card_cent_mul_le g' S' hS
  rw [hS'card] at h1
  exact (Nat.mul_le_mul_right _ step1).trans h1

theorem card_cent_T1 {g : J} (hg : g ∈ M) {n : ℕ} (hn : g ^ n = z)
    (ws : List (List Gen)) (ks : List (Fin 512)) (hlen : ws.length = ks.length) (hnd : ks.Nodup)
    (hcj : ∀ p ∈ List.zip ws ks, wordProd p.1 * g = nfAt p.2 * wordProd p.1) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) * ks.length ≤ 92897280 := by
  classical
  haveI : Finite ↥M := Nat.finite_of_card_ne_zero (by rw [card_M]; decide)
  have hC : ∀ t : J, t ∈ Subgroup.centralizer ({g} : Set J) → t ∈ M := by
    intro t ht
    have := cent_le_of_pow (g := g) (a := a) (n := n) (by rw [hn, z_eq_a]) ht
    rwa [centralizer_a_eq_M_kernel] at this
  have hcard : (ks.map nfAt).toFinset.card = ks.length := by
    rw [List.toFinset_card_of_nodup (hnd.map nfAt_injective), List.length_map]
  have h := T1_gen M g hg hC (ks.map nfAt).toFinset ?_ ?_
  · rw [hcard, card_M] at h; exact h
  · intro s hs
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    exact Q_le_M (AltQuot.nfAt_mem_Q k)
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hs)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have hw : i < ws.length := hlen ▸ hi
    have hmem := hcj (ws[i], ks[i]) (List.mem_iff_getElem.2 ⟨i, by simp [List.length_zip, hw, hi, hlen], by simp⟩)
    exact ⟨wordProd ws[i], wordProd_mem_M _, mul_inv_eq_iff_eq_mul.2 hmem⟩

@[expose] def t1Pairs (k0 : Fin 512) (ws : List (List Gen)) (ks : List (Fin 512)) : PairL :=
  (List.zip ws ks).map fun p => (.mul (.word p.1) (.nf k0), .mul (.nf p.2) (.word p.1), true)

@[expose] def nfPow (k0 : Fin 512) : PairL :=
  [(.pow (.nf k0) 2, .z, true), (.pow (.nf k0) 4, .one, true), (.pow (.nf k0) 2, .one, false)]

theorem spec_T1 (k0 : Fin 512) (ws : List (List Gen)) (ks : List (Fin 512))
    (hF : CFSG.KC.Th.Expr.TE.Facts (t1Pairs k0 ws ks ++ nfPow k0))
    (hlen : ws.length = ks.length) (hnd : ks.Nodup) :
    orderOf (nfAt k0) = 4 ∧
      Nat.card (Subgroup.centralizer ({nfAt k0} : Set J)) * ks.length ≤ 92897280 := by
  have hF' := (facts_iff _).1 hF
  have hR : IsRows (rowsNfAt k0) (nfAt k0) := isRows_nfAt k0
  have e2 : eqRows (powRows (rowsNfAt k0) 2) rowsZ = true :=
    hF' (CFSG.KC.Th.Expr.TE.pow (.nf k0) 2, .z, true)
      (List.mem_append.2 (Or.inr (by simp [nfPow])))
  have e4 : eqRows (powRows (rowsNfAt k0) 4) idRows = true :=
    hF' (CFSG.KC.Th.Expr.TE.pow (.nf k0) 4, .one, true)
      (List.mem_append.2 (Or.inr (by simp [nfPow])))
  have n2 : eqRows (powRows (rowsNfAt k0) 2) idRows = false :=
    hF' (CFSG.KC.Th.Expr.TE.pow (.nf k0) 2, .one, false)
      (List.mem_append.2 (Or.inr (by simp [nfPow])))
  have hg2 : nfAt k0 ^ 2 = z := (hR.pow 2).eq_of_eqRows isRows_z e2
  refine ⟨?_, ?_⟩
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := nfAt k0)
      (fun h => absurd ((hR.pow 2).ne_of_eqRows IsRows.one n2) (by simpa using not_not.2 h))
      ((hR.pow 4).eq_of_eqRows IsRows.one e4)
    simpa using this
  · refine card_cent_T1 (Q_le_M (AltQuot.nfAt_mem_Q k0)) hg2 ws ks hlen hnd ?_
    intro p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.1 hp
    have hmem : (CFSG.KC.Th.Expr.TE.mul (.word p.1) (.nf k0), CFSG.KC.Th.Expr.TE.mul (.nf p.2) (.word p.1), true)
        ∈ t1Pairs k0 ws ks ++ nfPow k0 :=
      List.mem_append.2 (Or.inl (List.mem_map.2 ⟨p, hp, rfl⟩))
    have hk := hF' _ hmem
    have hw : IsRows (wordRows rowsX rowsY p.1) (wordProd p.1) := IsRows.word isRows_x isRows_y p.1
    exact (hw.mul hR).eq_of_eqRows ((isRows_nfAt p.2).mul hw) hk

end CFSG.LeanEval.Ore.ThM
