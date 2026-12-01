module

public import LeanEval.Ore.Sporadic.ThM.Rep

/-!
# Th, Ore: a centraliser bound in `M` that is half of `|C_Q| · |C_A9|`

If some `m̄ ∈ C_{A9}(ḡ)` has no lift `m q` (`q ∈ Q`, i.e. one of the 512 normal forms) commuting with `g`,
then the image of `C_M(g)` in `C_{A9}(ḡ)` is a proper subgroup, hence of index `≥ 2`.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem card_centralizer_le_of_hom_half {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (g m : G) (hm : f m ∈ Subgroup.centralizer ({f g} : Set H))
    (hno : ∀ n : G, f n = 1 → ¬ (m * n * g = g * (m * n))) :
    2 * Nat.card (Subgroup.centralizer {g} : Subgroup G) ≤
      Nat.card {n : G // f n = 1 ∧ n * g = g * n} * Nat.card (Subgroup.centralizer {f g} : Subgroup H) := by
  set C : Subgroup G := Subgroup.centralizer {g}
  set H' : Subgroup H := Subgroup.centralizer {f g}
  have hφ : ∀ c : C, f c.1 ∈ H' := by
    intro c
    rw [Subgroup.mem_centralizer_singleton_iff]
    have := Subgroup.mem_centralizer_singleton_iff.1 c.2
    rw [← map_mul, ← map_mul, this]
  let φ : C →* H' := (f.comp C.subtype).codRestrict H' hφ
  have hker : Nat.card φ.ker ≤ Nat.card {n : G // f n = 1 ∧ n * g = g * n} := by
    refine Nat.card_le_card_of_injective (fun n => ⟨n.1.1, ?_, ?_⟩) ?_
    · exact congrArg Subtype.val (MonoidHom.mem_ker.1 n.2)
    · exact Subgroup.mem_centralizer_singleton_iff.1 n.1.2
    · intro a b hab
      exact Subtype.ext (Subtype.ext (by simpa using hab))
  have hne : φ.range ≠ ⊤ := by
    intro htop
    have : (⟨f m, hm⟩ : H') ∈ φ.range := htop ▸ Subgroup.mem_top _
    obtain ⟨c, hc⟩ := this
    have hfc : f c.1 = f m := congrArg Subtype.val hc
    refine hno (m⁻¹ * c.1) (by rw [map_mul, map_inv, hfc, inv_mul_cancel]) ?_
    rw [mul_inv_cancel_left]
    exact Subgroup.mem_centralizer_singleton_iff.1 c.2
  have hlt : Nat.card φ.range < Nat.card H' :=
    lt_of_le_of_ne (Subgroup.card_le_card_group _)
      (fun h => hne ((Subgroup.card_eq_iff_eq_top _).1 h))
  obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card φ.range
  have hk2 : 2 ≤ k := by
    by_contra hk2
    have hk3 : k ≤ 1 := by omega
    interval_cases k <;> omega
  have h2 : 2 * Nat.card φ.range ≤ Nat.card H' := by
    rw [hk, mul_comm]; exact Nat.mul_le_mul_left _ hk2
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h
  calc 2 * Nat.card C = (2 * Nat.card φ.range) * Nat.card φ.ker := by rw [h]; ring
    _ ≤ Nat.card H' * Nat.card φ.ker := Nat.mul_le_mul_right _ h2
    _ ≤ Nat.card H' * Nat.card {n : G // f n = 1 ∧ n * g = g * n} := Nat.mul_le_mul_left _ hker
    _ = _ := mul_comm _ _


/-- the centraliser bound in `J`, halved because a non-lifting element of `C_{A9}(ḡ)` exists -/
theorem card_cent_le_half {g : J} (hg : g ∈ M) {n : ℕ} (hn : g ^ n = z)
    (rg : Array V4) (hrg : IsRows rg g) (nQ : ℕ)
    (hQ : (Finset.univ.filter (fun k : Fin 512 =>
      eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ alternatingGroup (Fin 9))
    (hκ : (kappa (proj ⟨g, hg⟩) : Equiv.Perm (Fin 9)) = σ) (nA : ℕ)
    (hA : Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤ 2 * nA)
    (mw : List Gen) (rm : Array V4) (hrm : IsRows rm (wordProd mw))
    (hcomm : (mw.map (Gen.eval aPerm bPerm)).prod * σ = σ * (mw.map (Gen.eval aPerm bPerm)).prod)
    (hno : ∀ k : Fin 512, eqRows (mulRows (mulRows rm (rowsNfAt k)) rg)
      (mulRows rg (mulRows rm (rowsNfAt k))) = false) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ nQ * nA := by
  haveI : Finite ↥M := Nat.finite_of_card_ne_zero (by rw [card_M]; decide)
  set g' : ↥M := ⟨g, hg⟩ with hg'
  let f : ↥M →* alternatingGroup (Fin 9) :=
    (kappa : _ ≃* alternatingGroup (Fin 9)).toMonoidHom.comp proj
  have hfg : f g' = ⟨σ, hσ⟩ := Subtype.ext hκ
  have hC : ∀ t : J, t ∈ Subgroup.centralizer ({g} : Set J) → t ∈ M := by
    intro t ht
    have := cent_le_of_pow (g := g) (a := a) (n := n) (by rw [hn, z_eq_a]) ht
    rwa [centralizer_a_eq_M_kernel] at this
  have step1 : Nat.card (Subgroup.centralizer ({g} : Set J)) ≤
      Nat.card (Subgroup.centralizer ({g'} : Set ↥M)) := by
    refine Nat.card_le_card_of_injective
      (fun t => ⟨⟨t.1, hC t.1 t.2⟩, ?_⟩) ?_
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 t.2)
    · intro a b hab
      exact Subtype.ext (congrArg (fun u => (u.1 : J)) hab)
  set m' : ↥M := ⟨wordProd mw, wordProd_mem_M mw⟩ with hm'
  have hfm : ((f m' : alternatingGroup (Fin 9)) : Equiv.Perm (Fin 9)) =
      (mw.map (Gen.eval aPerm bPerm)).prod := kappa_proj_wordProd mw
  have hm : f m' ∈ Subgroup.centralizer ({f g'} : Set (alternatingGroup (Fin 9))) := by
    rw [Subgroup.mem_centralizer_singleton_iff, hfg]
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [hfm]
    exact hcomm
  have hno' : ∀ n : ↥M, f n = 1 → ¬ (m' * n * g' = g' * (m' * n)) := by
    intro n hn1 hc
    have hmem : (n : J) ∈ Q := by
      have : proj n = 1 := by simpa [f] using hn1
      exact (proj_eq_one_iff).1 this
    obtain ⟨k, hk⟩ := InvRep.exists_nfAt_eq hmem
    have hc' : wordProd mw * nfAt k * g = g * (wordProd mw * nfAt k) := by
      have := congrArg Subtype.val hc
      simp only [Subgroup.coe_mul] at this
      rw [hk]; exact this
    have h1 := (hrm.mul (isRows_nfAt k)).mul hrg
    have h2 := hrg.mul (hrm.mul (isRows_nfAt k))
    rw [hc'] at h1
    have h3 := h1.rows_eq h2
    have h4 := hno k
    rw [Bool.eq_false_iff, ne_eq, eqRows_iff] at h4
    exact h4 h3
  have step2 := card_centralizer_le_of_hom_half f g' m' hm hno'
  rw [hfg] at step2
  have step3 : Nat.card {m : ↥M // f m = 1 ∧ m * g' = g' * m} ≤ nQ := by
    refine le_trans ?_ hQ
    have hmem : ∀ m : {m : ↥M // f m = 1 ∧ m * g' = g' * m}, (m.1 : J) ∈ Q := by
      intro m
      have : proj m.1 = 1 := by simpa [f] using m.2.1
      exact (proj_eq_one_iff).1 this
    choose k hk using fun m => InvRep.exists_nfAt_eq (hmem m)
    have hinj : Function.Injective k := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      rw [← hk a, ← hk b, hab]
    have hpred : ∀ m, k m ∈ Finset.univ.filter (fun k : Fin 512 =>
        eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true) := by
      intro m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eqRows_iff]
      have hc : g * nfAt (k m) = nfAt (k m) * g := by
        rw [hk m]
        exact (congrArg Subtype.val m.2.2).symm
      have h1 := hrg.mul (isRows_nfAt (k m))
      have h2 := (isRows_nfAt (k m)).mul hrg
      rw [hc] at h1
      exact h1.rows_eq h2
    have := Nat.card_le_card_of_injective
      (fun m => (⟨k m, hpred m⟩ : ↥(Finset.univ.filter (fun k : Fin 512 =>
        eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true)))) (by
          intro a b hab; exact hinj (congrArg Subtype.val hab))
    refine this.trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have h2 : 2 * Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ 2 * (nQ * nA) := by
    calc 2 * Nat.card (Subgroup.centralizer ({g} : Set J))
        ≤ 2 * Nat.card (Subgroup.centralizer ({g'} : Set ↥M)) := Nat.mul_le_mul_left _ step1
      _ ≤ _ := step2
      _ ≤ nQ * (2 * nA) := Nat.mul_le_mul step3 hA
      _ = 2 * (nQ * nA) := by ring
  omega


/-- facts: no lift `m q` (`q` one of the 512 normal forms) of the element `m` commutes with `W` -/
@[expose] def repLift (Mw W : List Gen) : PairL :=
  List.ofFn fun k : Fin 512 =>
    (.mul (.mul (.word Mw) (.nf k)) (.word W), .mul (.word W) (.mul (.word Mw) (.nf k)), false)

theorem rep_main_half (W : List Gen) (o : ℕ) (ho : 0 < o) (ps : List ℕ) (mask : ℕ)
    (hF : CFSG.KC.Th.Expr.TE.Facts (repPairs W o ps mask))
    (hps : o.primeFactors ⊆ ps.toFinset)
    (nQ : ℕ) (hQ : (Finset.univ.filter (fun k : Fin 512 => mask.testBit k = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9))
    (hσe : (W.map (Gen.eval aPerm bPerm)).prod = σ) (nA : ℕ)
    (hA : ∀ hσ : σ ∈ alternatingGroup (Fin 9),
      Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤ 2 * nA)
    (Mw : List Gen) (hFl : CFSG.KC.Th.Expr.TE.Facts (repLift Mw W))
    (hcomm : (Mw.map (Gen.eval aPerm bPerm)).prod * σ = σ * (Mw.map (Gen.eval aPerm bPerm)).prod) :
    orderOf (wordProd W) = o ∧ Nat.card (Subgroup.centralizer ({wordProd W} : Set J)) ≤ nQ * nA := by
  have hR : IsRows (wordRows rowsX rowsY W) (wordProd W) := IsRows.word isRows_x isRows_y W
  rw [facts_iff] at hF
  have hpow : eqRows (powRows (wordRows rowsX rowsY W) o) idRows = true :=
    hF (CFSG.KC.Th.Expr.TE.pow (.word W) o, .one, true)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (by simp [repHead])))))
  have hz : eqRows (powRows (wordRows rowsX rowsY W) (o / 2)) rowsZ = true :=
    hF (CFSG.KC.Th.Expr.TE.pow (.word W) (o / 2), .z, true)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (by simp [repHead])))))
  have hnot : ∀ p ∈ o.primeFactors, eqRows (powRows (wordRows rowsX rowsY W) (o / p)) idRows = false := by
    intro p hp
    have hp' : p ∈ ps := List.mem_toFinset.1 (hps hp)
    exact hF (CFSG.KC.Th.Expr.TE.pow (.word W) (o / p), .one, false)
      (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨p, hp', rfl⟩)))))
  refine ⟨?_, ?_⟩
  · refine orderOf_eq_of_pow_and_pow_div_prime ho ((hR.pow o).eq_of_eqRows IsRows.one hpow) ?_
    intro p hp hpd h
    have hmem : p ∈ o.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, ho.ne'⟩
    exact (hR.pow (o / p)).ne_of_eqRows IsRows.one (hnot p hmem) h
  · have hσ : σ ∈ alternatingGroup (Fin 9) := by
      rw [← hσe, ← kappa_proj_wordProd]; exact (kappa (proj ⟨wordProd W, wordProd_mem_M W⟩)).2
    rw [facts_iff] at hFl
    refine card_cent_le_half (wordProd_mem_M W) (n := o / 2) ?_ _ hR nQ ?_ σ hσ ?_ nA (hA hσ)
      Mw (wordRows rowsX rowsY Mw) (IsRows.word isRows_x isRows_y Mw) hcomm ?_
    · exact (hR.pow (o / 2)).eq_of_eqRows isRows_z hz
    · refine le_trans (Finset.card_le_card fun k hk => ?_) hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have := hF (CFSG.KC.Th.Expr.TE.mul (.word W) (.nf k), CFSG.KC.Th.Expr.TE.mul (.nf k) (.word W), mask.testBit k)
        (List.mem_append.2 (Or.inr (List.mem_ofFn.2 ⟨k, rfl⟩)))
      exact (show eqRows (mulRows (wordRows rowsX rowsY W) (rowsNfAt k)) (mulRows (rowsNfAt k) (wordRows rowsX rowsY W)) = mask.testBit ↑k from this).symm.trans hk
    · rw [kappa_proj_wordProd, hσe]
    · intro k
      exact hFl (CFSG.KC.Th.Expr.TE.mul (.mul (.word Mw) (.nf k)) (.word W),
        CFSG.KC.Th.Expr.TE.mul (.word W) (.mul (.word Mw) (.nf k)), false)
        (List.mem_ofFn.2 ⟨k, rfl⟩)

end CFSG.LeanEval.Ore.ThM
