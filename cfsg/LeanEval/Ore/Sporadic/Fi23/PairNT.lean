module

public import LeanEval.Ore.Sporadic.Fi23.ClassData
public import LeanEval.Ore.Sporadic.Fi23.PairInput
public import LeanEval.Ore.Sporadic.Fi23.HclsOrDef

/-!
# Fi23 assembly with a no-transporter alternative for a pair

`fi23_ore_asm_nt`: as `Asm.fi23_ore_asm'`, but each pair `j < k` may be certified either by `PairAt j k`
(order, label counts, plain search) or directly by `¬ ∃ y ∈ Gp, y * τ_j = τ_k * y` (e.g. the fixed-point restricted
search `noTrans_58_92` of `PairRestr_58_92_*`).  A new theorem, so that the existing modules are not rechecked.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open CFSG.LeanEval.Ore.CertKitBig Fi23Tables CFSG.Sporadic.Fi23 Wit

/-- pair certificate: the plain `PairAt` or a direct no-transporter statement -/
@[expose] def PairAtNT (j k : Fin 97) : Prop :=
  PairAt j k ∨ ¬ ∃ y ∈ Gp, y * tauK j = tauK k * y

/-- A plain pair certificate `PairAt j k` yields the weaker alternative `PairAtNT j k`. -/
theorem pairAtNT_of_pairAt {j k : Fin 97} (h : PairAt j k) : PairAtNT j k := Or.inl h

/-- A pair certificate of either kind implies that no element of `Gp` conjugates `tauK j` to `tauK k`. -/
theorem no_transporter_of_pairAtNT {j k : Fin 97} (h : PairAtNT j k) :
    ¬ ∃ y ∈ Gp, y * tauK j = tauK k * y :=
  h.elim no_transporter_of_pairAt id

/-- **Fi23 assembly, pairs by `PairAt` or by a direct no-transporter statement.** -/
theorem fi23_ore_asm_nt (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, HclsOr A k)
    (hpair : ∀ j k : Fin 97, j < k → PairAtNT j k) (hsum : SumOK A) :
    commutatorSet J = Set.univ := by
  refine ore_J_of_Gp ?_
  have hcomm : ∀ k, Fi23Tab.fast.path.perm (cs k) = Fi23Tab.fast.path.perm (xs k) *
      Fi23Tab.fast.path.perm (ys k) * (Fi23Tab.fast.path.perm (xs k))⁻¹ *
      (Fi23Tab.fast.path.perm (ys k))⁻¹ := fun k => by
    rw [Fi23Tab.fast.perm_eq_of_base (hvc k) (Fi23Tab.fast.valid_comm (hvx k) (hvy k)) (hbase k),
      Fi23Tab.fast.perm_comm (hvx k) (hvy k)]
  refine ore_of_big_classes_nc' (K := 97) (order := 4089470473293004800) card_Gp
    (fun k => Fi23Tab.fast.path.perm (cs k)) (fun k => Fi23Tab.fast.path.perm_mem _ (hvc k))
    (fun k h => ?_) (fun k => ?_)
    (fun j k => cfgP j k)
    (fun j k => tauK_setup j k)
    A hcls (fun j k hjk => no_transporter_of_pairAtNT (hpair j k hjk)) hsum
  · exact tauK_ne k h
  · exact ⟨Fi23Tab.fast.path.perm (xs k), Fi23Tab.fast.path.perm_mem _ (hvx k),
      Fi23Tab.fast.path.perm (ys k), Fi23Tab.fast.path.perm_mem _ (hvy k), hcomm k⟩


/-- label-count separation plus the (certified) partner pairs, for `PairAtNT` -/
theorem hpair_of_search_nt (hsearch : ∀ j k : Fin 97, j < k → (j.val, k.val) ∈ partnerPairs → PairAtNT j k) :
    ∀ j k : Fin 97, j < k → ordv j = ordv k → PairAtNT j k := by
  intro j k hjk ho
  rcases sep_table j k hjk ho with h | ⟨x, hx, y, hy, hxy, hne⟩
  · exact hsearch j k hjk h
  · obtain ⟨hj1, hj2⟩ := prof_ok j x hx
    obtain ⟨hk1, hk2⟩ := prof_ok k y hy
    refine Or.inl (Or.inr (Or.inl ?_))
    rw [← hxy] at hk1 hk2
    rcases hne with h | h
    · exact ⟨x.1, 1, by rw [hj1, hk1]; exact h⟩
    · exact ⟨x.1, 2, by rw [hj2, hk2]; exact h⟩

/-- Class data for `Gp`: given scan certificates and pair certificates (possibly of no-transporter type), there are non-trivial pairwise non-conjugate elements `τ k` whose centraliser orders are bounded by the class-data products. -/
theorem gp_classData_nt (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, HclsOr A k)
    (hpair : ∀ j k : Fin 97, j < k → PairAtNT j k) :
    ∃ τ : Fin 97 → Gp, (∀ k, τ k ≠ 1) ∧ (∀ j k, j ≠ k → ¬ IsConj (τ j) (τ k)) ∧
      ∀ k, Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) ≤ Nprod (A k) 0 6 := by
  refine ⟨fun k => ⟨tauK k, tauK_mem k⟩, fun k h => tauK_ne k (congrArg Subtype.val h), ?_, fun k => ?_⟩
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact not_conj_of_no_transporter (tauK_mem j) (tauK_mem k)
        (no_transporter_of_pairAtNT (hpair j k h))
    · intro hc
      exact not_conj_of_no_transporter (tauK_mem k) (tauK_mem j)
        (no_transporter_of_pairAtNT (hpair k j h)) hc.symm
  · exact (hcls k).elim (cent_card_le (tauK_mem k) (tauK_setup_diag k) (A k)) id


/-- **Class data for the Fi24' fusion route**, pairs by `PairAtNT` (the `fi23_class_data` of Fi24-D with the ATLAS centraliser
orders), from the assembly inputs and a matching `σ` of the 97 non-identity classes to the ATLAS list. -/
theorem classData_J_nt (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, HclsOr A k)
    (hpair : ∀ j k : Fin 97, j < k → PairAtNT j k)
    (σ : Fin 97 → Fin 98) (hσ : Function.Injective σ) (h0 : ∀ k, σ k ≠ 0)
    (hm : ∀ k, Nprod (A k) 0 6 = atlasCent.getD (σ k) 1)
    (hid : atlasCent.getD 0 1 = 4089470473293004800) :
    ∃ r : Fin 98 → J, (∀ a b, a ≠ b → ¬ IsConj (r a) (r b)) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({r j} : Set J)) ≤ atlasCent.getD j 1 := by
  obtain ⟨τ, hne1, hnc, hcent⟩ := gp_classData_nt A hcls hpair
  refine classData_abstract (G := J) 4089470473293004800 card_J (fun j => atlasCent.getD j 1) hid
    (fun k => JequivGp.symm (τ k)) σ hσ h0 (fun k h => hne1 k (by simpa using h)) ?_ ?_
  · intro a b hab hc
    obtain ⟨c, hc'⟩ := isConj_iff.1 hc
    refine hnc a b hab (isConj_iff.2 ⟨JequivGp c, ?_⟩)
    have h2 := congrArg JequivGp hc'
    simpa [map_mul, map_inv] using h2
  · intro k
    have key : Nat.card (Subgroup.centralizer ({JequivGp.symm (τ k)} : Set J)) ≤
        Nat.card (Subgroup.centralizer ({τ k} : Set Gp)) := by
      refine Nat.card_le_card_of_injective
        (fun c => (⟨JequivGp c.1, ?_⟩ : Subgroup.centralizer ({τ k} : Set Gp))) ?_
      · intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        have := Subgroup.mem_centralizer_iff.1 c.2 (JequivGp.symm (τ k)) (by simp)
        have h2 := congrArg JequivGp this
        simpa [map_mul] using h2
      · intro a b hab
        exact Subtype.ext (JequivGp.injective (congrArg Subtype.val hab))
    have h2 := hm k
    have h3 := hcent k
    show _ ≤ atlasCent.getD (σ k) 1
    omega

end CFSG.LeanEval.Ore.Fi23S.Asm
