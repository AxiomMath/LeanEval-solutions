module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.PrimSet
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Layer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.CliffordGroup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.CommLemma
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.HallComm

/-! # `fppThm`: abelian chief factors (NS12 §2.1.1, "Primitive modules", and "Reductions")

`N` is a non-central abelian minimal normal subgroup, i.e. an irreducible `𝔽_p G`-module.

Leaves (sorried; see `Plan.lean`): `fsp_of_no_common_fixed`, `module_dim_one`,
`fsp_of_moved_pieces` (Remark (iv)), `module_imprimitive_fsp`, `clifford_fixed_zero`,
`comm_lemma` (Lemma `comm`), `gss_fsp` (Lemma `gss`), `module_primitive_layer`,
`module_primitive_fsp`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- `V₁, …, V_n` (`n ≥ 2` when used) is a decomposition of `N` as an internal direct product of
non-trivial subgroups, permuted by conjugation by `G` (a "system of imprimitivity"). -/
def IsDecomp (N : Subgroup G) {n : ℕ} (V : Fin n → Subgroup G) : Prop :=
  (∀ i, V i ≤ N) ∧ (∀ i, V i ≠ ⊥) ∧ (⨆ i, V i) = N ∧ Nat.card N = ∏ i, Nat.card (V i) ∧
    ∀ (x : G) (i : Fin n), ∃ j, (V i).map (MulAut.conj x).toMonoidHom = V j

/-- For subgroups `A, B ≤ N`: `|A| |B| ≤ |A ⊓ B| |N|`. -/
theorem card_mul_card_le_inf [Finite G] {N A B : Subgroup G} (hA : A ≤ N) (hB : B ≤ N) :
    Nat.card A * Nat.card B ≤ Nat.card (A ⊓ B : Subgroup G) * Nat.card N := by
  have h1 : A.relIndex B * Nat.card (A ⊓ B : Subgroup G) = Nat.card B := Subgroup.relIndex_mul_card A B
  have h2 : A.relIndex N * Nat.card (A ⊓ N : Subgroup G) = Nat.card N := Subgroup.relIndex_mul_card A N
  rw [inf_eq_left.2 hA] at h2
  have h3 : A.relIndex B ≤ A.relIndex N := by
    refine Subgroup.relIndex_le_of_le_right hB ?_
    intro h0
    rw [h0, zero_mul] at h2
    exact (Nat.card_pos (α := N)).ne' h2.symm
  rw [← h1, ← h2]
  calc Nat.card A * (A.relIndex B * Nat.card (A ⊓ B : Subgroup G))
      = A.relIndex B * (Nat.card A * Nat.card (A ⊓ B : Subgroup G)) := by ring
    _ ≤ A.relIndex N * (Nat.card A * Nat.card (A ⊓ B : Subgroup G)) := Nat.mul_le_mul_right _ h3
    _ = _ := by ring

theorem prod_card_mul_le [Finite G] (N : Subgroup G) {ι : Type*} (C : ι → Subgroup G)
    (hC : ∀ i, C i ≤ N) (s : Finset ι) :
    (∏ i ∈ s, Nat.card (C i)) * Nat.card N ≤
      Nat.card (N ⊓ ⨅ i ∈ s, C i : Subgroup G) * Nat.card N ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hD : (N ⊓ ⨅ i ∈ insert j s, C i : Subgroup G) = C j ⊓ (N ⊓ ⨅ i ∈ s, C i) := by
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Finset.mem_insert]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨h j (Or.inl rfl), hx, fun i hi => h i (Or.inr hi)⟩
      · rintro ⟨hx, hN, h⟩
        exact ⟨hN, fun i hi => hi.elim (fun e => e ▸ hx) (h i)⟩
    have key := card_mul_card_le_inf (N := N) (A := C j) (B := N ⊓ ⨅ i ∈ s, C i) (hC j)
      inf_le_left
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, hD, pow_succ]
    calc (Nat.card (C j) * ∏ i ∈ s, Nat.card (C i)) * Nat.card N
        = Nat.card (C j) * ((∏ i ∈ s, Nat.card (C i)) * Nat.card N) := by ring
      _ ≤ Nat.card (C j) * (Nat.card (N ⊓ ⨅ i ∈ s, C i : Subgroup G) * Nat.card N ^ s.card) :=
          Nat.mul_le_mul_left _ ih
      _ = (Nat.card (C j) * Nat.card (N ⊓ ⨅ i ∈ s, C i : Subgroup G)) * Nat.card N ^ s.card := by
          ring
      _ ≤ (Nat.card (C j ⊓ (N ⊓ ⨅ i ∈ s, C i) : Subgroup G) * Nat.card N) * Nat.card N ^ s.card :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring

/-- The fixed points of `y` on `N` (in the subtype form of `FspC`) form `N ⊓ C_G(y)`. -/
theorem card_fixed_eq (N : Subgroup G) (y : G) :
    Nat.card {n : N // (n : G) * y = y * (n : G)} =
      Nat.card (N ⊓ Subgroup.centralizer {y} : Subgroup G) := by
  refine Nat.card_congr ⟨fun n => ⟨n.1.1, n.1.2, ?_⟩, fun x => ⟨⟨x.1, x.2.1⟩, ?_⟩, ?_, ?_⟩
  · exact Subgroup.mem_centralizer_iff.2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]; exact n.2.symm
  · exact (Subgroup.mem_centralizer_iff.1 x.2.2 y rfl).symm
  · intro n; rfl
  · intro x; rfl

/-- Remark (v), modules: if `N` is a finite group and `C_i ≤ N` with `⋂ C_i = 1` (`i < r`), then
some `C_i` has `|C_i|^{2r} ≤ |N|^{2r-1}`. -/
theorem fsp_of_no_common_fixed [Finite G] (N : Subgroup G) {r : ℕ} (y : Fin r → G)
    (hr : 1 ≤ r) (h : ∀ v ∈ N, (∀ i, y i * v = v * y i) → v = 1) :
    ∃ i, FspC N (y i) r := by
  classical
  by_contra hcon
  push Not at hcon
  set C : Fin r → Subgroup G := fun i => N ⊓ Subgroup.centralizer {y i} with hCdef
  have hCN : ∀ i, C i ≤ N := fun i => inf_le_left
  have hcard : ∀ i, Nat.card {n : N // (n : G) * y i = y i * (n : G)} = Nat.card (C i) :=
    fun i => card_fixed_eq N (y i)
  have hbot : (N ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin r)), C i : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Finset.mem_univ, forall_const,
      hCdef, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hv
    exact (Subgroup.mem_bot).2 (h v hv.1 fun i => (hv.2 i).2)
  have hmain := prod_card_mul_le N C hCN Finset.univ
  rw [hbot, Subgroup.card_bot, Finset.card_univ, Fintype.card_fin, one_mul] at hmain
  have hNpos : 0 < Nat.card N := Nat.card_pos
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hprod : ∏ i, Nat.card (C i) ≤ Nat.card N ^ k := by
    have : (∏ i, Nat.card (C i)) * Nat.card N ≤ Nat.card N ^ k * Nat.card N := by
      rw [← pow_succ]; exact hmain
    exact Nat.le_of_mul_le_mul_right this hNpos
  have hlt : ∀ i ∈ (Finset.univ : Finset (Fin (k+1))),
      Nat.card N ^ (2 * (k + 1) - 1) < Nat.card (C i) ^ (2 * (k + 1)) := by
    intro i _; have := not_le.1 (show ¬ _ ≤ _ from hcon i); rwa [hcard] at this
  have hP := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ) (fun i _ => pow_pos hNpos _) hlt Finset.univ_nonempty
  simp only [Finset.prod_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at hP
  have h2 := Nat.pow_le_pow_left hprod (2 * (k + 1))
  rw [← pow_mul] at h2
  have h3 := lt_of_lt_of_le hP h2
  have h4 : k * (2 * (k + 1)) ≤ (k + 1) * (2 * (k + 1) - 1) := by
    have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this]; nlinarith
  exact absurd (Nat.pow_le_pow_right hNpos h4) (not_le.2 h3)

/-- `G₀` is normal. -/
theorem finG0_normal : (finG0 G).Normal :=
  ⟨fun n hn g => by
    unfold finG0 at hn ⊢
    simp only [Subgroup.mem_iInf] at hn ⊢
    intro T hT
    obtain ⟨hTn, _⟩ := hT
    exact hTn.conj_mem n (hn T ⟨hTn, ‹_›⟩) g⟩

/-- A non-central abelian minimal normal subgroup `N` not inside `G₀` (hence `⟨Y⟩` has no
non-trivial fixed point on it) has the `1/r`-fsp for some `y i` (NS12 Reductions (ii)). -/
theorem partA_not_in_G0 [Finite G] {r : ℕ} (y : Fin r → G) (hy : FppHyp y)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hnc : ¬ N ≤ Subgroup.center G) (hG0 : ¬ N ≤ finG0 G) : ∃ i, FspC N (y i) r := by
  classical
  haveI := finG0_normal (G := G)
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exfalso
      have := hy.2
      simp at this
      exact hG0 (this ▸ le_top)
    · exact h
  have hint : N ⊓ finG0 G = ⊥ := by
    rcases hmin (N ⊓ finG0 G) inferInstance inf_le_left with h | h
    · exact h
    · exact absurd (inf_eq_left.1 h) hG0
  have hG0c : ∀ g ∈ finG0 G, ∀ v ∈ N, g * v = v * g := by
    intro g hg v hv
    have hm : g * v * g⁻¹ * v⁻¹ ∈ N ⊓ finG0 G := by
      refine ⟨N.mul_mem (Subgroup.Normal.conj_mem ‹N.Normal› v hv g) (N.inv_mem hv), ?_⟩
      have e : g * v * g⁻¹ * v⁻¹ = g * (v * g⁻¹ * v⁻¹) := by group
      rw [e]
      exact mul_mem hg (Subgroup.Normal.conj_mem inferInstance g⁻¹ (inv_mem hg) v)
    rw [hint, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at hm
    exact hm
  refine fsp_of_no_common_fixed N y hr ?_
  intro v hv hc
  have hcent : v ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    have hle : (⊤ : Subgroup G) ≤ Subgroup.centralizer {v} := by
      rw [← hy.2, sup_le_iff]
      refine ⟨fun g hg => Subgroup.mem_centralizer_iff.2 fun h hh => ?_, ?_⟩
      · rw [Set.mem_singleton_iff.1 hh]; exact (hG0c g hg v hv).symm
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Subgroup.mem_centralizer_iff.2 fun h hh => by
          rw [Set.mem_singleton_iff.1 hh]; exact (hc i).symm
    intro g
    exact (Subgroup.mem_centralizer_iff.1 (hle (Subgroup.mem_top g)) v rfl).symm
  rcases hmin (Subgroup.center G ⊓ N) inferInstance inf_le_right with h | h
  · have : v ∈ Subgroup.center G ⊓ N := ⟨hcent, hv⟩
    rw [h] at this; exact Subgroup.mem_bot.1 this
  · exact absurd (inf_eq_right.1 h) hnc

/-- `N` of prime order, non-central: `G'` centralizes `N` so some `y i` does not, and
`C_N(y i) = 1` (NS12 Reductions (iii)). -/
theorem module_dim_one [Finite G] {r : ℕ} (y : Fin r → G) (hy : FppHyp y)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) (hab : ⁅N, N⁆ = ⊥)
    (hnc : ¬ N ≤ Subgroup.center G) (hp : (Nat.card N).Prime) : ∃ i, FspC N (y i) 1 := by
  classical
  haveI : Fact (Nat.card N).Prime := ⟨hp⟩
  haveI : IsCyclic N := isCyclic_of_prime_card (p := Nat.card N) rfl
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := N)
  set a' : G := (a : G) with ha'
  have hpow : ∀ g : G, ∃ k : ℤ, g * a' * g⁻¹ = a' ^ k := by
    intro g
    have hmem : g * a' * g⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹N.Normal› a' a.2 g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ha ⟨_, hmem⟩)
    exact ⟨k, by simpa using congrArg Subtype.val hk.symm⟩
  have hconj : ∀ g h : G, (h * g)⁻¹ * (g * h) * a' = a' * ((h * g)⁻¹ * (g * h)) := by
    intro g h
    obtain ⟨kg, hg⟩ := hpow g
    obtain ⟨kh, hh⟩ := hpow h
    have e : ∀ g h : G, ∀ kg kh : ℤ, g * a' * g⁻¹ = a' ^ kg → h * a' * h⁻¹ = a' ^ kh →
        g * h * a' * (g * h)⁻¹ = a' ^ (kh * kg) := by
      intro g h kg kh hg hh
      have e1 : g * h * a' * (g * h)⁻¹ = g * (h * a' * h⁻¹) * g⁻¹ := by group
      rw [e1, hh]
      have : g * a' ^ kh * g⁻¹ = (g * a' * g⁻¹) ^ kh := map_zpow (MulAut.conj g) a' kh
      rw [this, hg, ← zpow_mul, mul_comm]
    have X : g * h * a' * (g * h)⁻¹ = h * g * a' * (h * g)⁻¹ := by
      rw [e g h kg kh hg hh, e h g kh kg hh hg, mul_comm]
    calc (h * g)⁻¹ * (g * h) * a'
        = (h * g)⁻¹ * (g * h * a' * (g * h)⁻¹) * (g * h) := by group
      _ = (h * g)⁻¹ * (h * g * a' * (h * g)⁻¹) * (g * h) := by rw [X]
      _ = _ := by group
  have hcomm : commutator G ≤ Subgroup.centralizer {a'} := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
    rw [Set.mem_singleton_iff.1 hh]
    have := hconj g₁⁻¹ g₂⁻¹
    rw [commutatorElement_def]
    simpa [mul_assoc] using this.symm
  have hex : ∃ i, y i * a' ≠ a' * y i := by
    by_contra hno
    push Not at hno
    have hle : (⊤ : Subgroup G) ≤ Subgroup.centralizer {a'} := by
      rw [← hy.1, sup_le_iff]
      refine ⟨hcomm, ?_⟩
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.mem_centralizer_iff.2 fun h hh => by
        rw [Set.mem_singleton_iff.1 hh]; exact (hno i).symm
    apply hnc
    intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (ha ⟨x, hx⟩)
    have hxk : x = a' ^ k := by simpa using congrArg Subtype.val hk.symm
    rw [Subgroup.mem_center_iff]
    intro g
    rw [hxk]
    have hz : a' ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      exact (Subgroup.mem_centralizer_iff.1 (hle (Subgroup.mem_top g)) a' rfl).symm
    exact (Subgroup.zpow_mem _ hz k |> Subgroup.mem_center_iff.1) g
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  unfold FspC
  rw [card_fixed_eq]
  have hdvd : Nat.card (N ⊓ Subgroup.centralizer {y i} : Subgroup G) ∣ Nat.card N :=
    Subgroup.card_dvd_of_le inf_le_left
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · rw [h1, one_pow]; exact Nat.one_le_pow _ _ Nat.card_pos
  · exfalso
    have heq := Subgroup.eq_of_le_of_card_ge (inf_le_left : (N ⊓ Subgroup.centralizer {y i}) ≤ N)
      (le_of_eq h1.symm)
    have : a' ∈ N ⊓ Subgroup.centralizer {y i} := by rw [heq]; exact a.2
    exact hi (Subgroup.mem_centralizer_iff.1 this.2 (y i) rfl)

section Pieces

variable {n : ℕ} (V : Fin n → Subgroup G)

/-- Subgroups generated by disjoint sets of pieces commute elementwise. -/
theorem pieces_comm_iSup (hcomm : ∀ i j, i ≠ j → ∀ a ∈ V i, ∀ b ∈ V j, a * b = b * a)
    (p q : Fin n → Prop) (hpq : ∀ i, p i → ¬ q i) :
    ∀ a ∈ (⨆ (i) (_ : p i), V i), ∀ b ∈ (⨆ (i) (_ : q i), V i), a * b = b * a := by
  have h1 : ∀ i, p i → ∀ a ∈ V i, ∀ b ∈ (⨆ (j) (_ : q j), V j), a * b = b * a := by
    intro i hi a ha
    refine comm_iSup_right (fun j => ⨆ (_ : q j), V j) a (fun j => ?_)
    refine comm_iSup_right (fun _ : q j => V j) a (fun hj b hb => ?_)
    exact hcomm i j (fun h => hpq i hi (h ▸ hj)) a ha b hb
  intro a ha b hb
  have : ∀ a ∈ (⨆ (i) (_ : p i), V i), b * a = a * b := by
    refine comm_iSup_right (fun j => ⨆ (_ : p j), V j) b (fun j => ?_)
    exact comm_iSup_right (fun _ : p j => V j) b (fun hj a ha => (h1 j hj a ha b hb).symm)
  exact (this a ha).symm

variable [Finite G]

/-- Membership in the product of pieces indexed by `s ∩ s'`. -/
theorem mem_iSup_inter {N : Subgroup G}
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ V i, ∀ b ∈ V j, a * b = b * a)
    (hsup : (⨆ i, V i) = N) (hcard : Nat.card N = ∏ i, Nat.card (V i))
    (s s' : Finset (Fin n)) {x : G}
    (hx : x ∈ ⨆ i ∈ s, V i) (hx' : x ∈ ⨆ i ∈ s', V i) : x ∈ ⨆ i ∈ s ∩ s', V i := by
  classical
  have hle : (⨆ i ∈ s, V i) ≤ (⨆ i ∈ s ∩ s', V i) ⊔ (⨆ i ∈ s \ s', V i) := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    by_cases h : i ∈ s'
    · exact le_sup_of_le_left (le_iSup₂_of_le i (Finset.mem_inter.2 ⟨hi, h⟩) le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i (Finset.mem_sdiff.2 ⟨hi, h⟩) le_rfl)
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_exists_mul _ _
    (pieces_comm_iSup V hcomm (fun i => i ∈ s ∩ s') (fun i => i ∈ s \ s')
      (fun i h h' => (Finset.mem_sdiff.1 h').2 (Finset.mem_inter.1 h).2)) (hle hx)
  have has' : a ∈ ⨆ i ∈ s', V i :=
    (iSup_le fun i => iSup_le fun hi =>
      le_iSup₂_of_le i (Finset.mem_inter.1 hi).2 le_rfl : (⨆ i ∈ s ∩ s', V i) ≤ ⨆ i ∈ s', V i) ha
  have hb' : b ∈ ⨆ i ∈ s', V i := by
    have := mul_mem (inv_mem has') hx'
    simpa using this
  have hdisj := iSup_inf_iSup_eq_bot V N hcomm hsup hcard (fun i => i ∈ s \ s') (fun i => i ∈ s')
    (fun i h h' => (Finset.mem_sdiff.1 h).2 h')
  have : b ∈ (⨆ (i) (_ : i ∈ s \ s'), V i) ⊓ (⨆ (i) (_ : i ∈ s'), V i) := ⟨hb, hb'⟩
  rw [hdisj, Subgroup.mem_bot] at this
  rw [this, mul_one]; exact ha

/-- A lower bound for the order of a sub-product. -/
theorem prod_card_le_card_iSup {N : Subgroup G}
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ V i, ∀ b ∈ V j, a * b = b * a)
    (hsup : (⨆ i, V i) = N) (hcard : Nat.card N = ∏ i, Nat.card (V i)) (s : Finset (Fin n)) :
    ∏ i ∈ s, Nat.card (V i) ≤ Nat.card (↥(⨆ i ∈ s, V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hdisj : V j ⊓ (⨆ i ∈ s, V i) = ⊥ := by
      have := iSup_inf_iSup_eq_bot V N hcomm hsup hcard (fun i => i = j) (fun i => i ∈ s)
        (by rintro i rfl h; exact hj h)
      have e : (⨆ (k) (_ : k = j), V k) = V j := by simp
      rwa [e] at this
    have hVj : V j ≤ ⨆ i ∈ insert j s, V i := le_iSup₂_of_le j (Finset.mem_insert_self _ _) le_rfl
    have hPs : (⨆ i ∈ s, V i) ≤ ⨆ i ∈ insert j s, V i :=
      iSup_le fun i => iSup_le fun hi =>
        le_iSup₂_of_le i (Finset.mem_insert_of_mem hi) le_rfl
    let F : V j × (↥(⨆ i ∈ s, V i)) → ↥(⨆ i ∈ insert j s, V i) :=
      fun p => ⟨(p.1 : G) * p.2, mul_mem (hVj p.1.2) (hPs p.2.2)⟩
    have hinj : Function.Injective F := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : (a : G) * b = a' * b' := congrArg Subtype.val h
      have hm : (a' : G)⁻¹ * a ∈ V j ⊓ (⨆ i ∈ s, V i) := by
        refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem a'.2) a.2, ?_⟩
        have : (a' : G)⁻¹ * a = (b' : G) * (b : G)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul]
          calc (a : G) = a * b * (b : G)⁻¹ := by group
            _ = a' * b' * (b : G)⁻¹ := by rw [h']
            _ = _ := by group
        rw [this]; exact mul_mem b'.2 (inv_mem b.2)
      rw [hdisj, Subgroup.mem_bot, inv_mul_eq_one] at hm
      have ha : a = a' := Subtype.ext hm.symm
      subst ha
      have : (b : G) = b' := mul_left_cancel h'
      rw [Subtype.ext this]
    have h2 := Nat.card_le_card_of_injective F hinj
    rw [Nat.card_prod] at h2
    exact (Nat.mul_le_mul_left _ ih).trans h2

/-- An element supported on `U` that is fixed by `y` is trivial if no non-empty
`σ`-stable set of pieces is contained in `U`. -/
theorem eq_one_of_fixed_support {N : Subgroup G}
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ V i, ∀ b ∈ V j, a * b = b * a)
    (hsup : (⨆ i, V i) = N) (hcard : Nat.card N = ∏ i, Nat.card (V i))
    (σ : Equiv.Perm (Fin n)) (y : G)
    (hσ : ∀ i, (V i).map (MulAut.conj y).toMonoidHom = V (σ i)) (U : Finset (Fin n))
    (hU : ∀ s0 : Finset (Fin n), s0.Nonempty → (∀ i ∈ s0, σ i ∈ s0) → ¬ s0 ⊆ U)
    {x : G} (hxU : x ∈ ⨆ i ∈ U, V i) (hxy : x * y = y * x) : x = 1 := by
  classical
  have hconjmem : ∀ (s : Finset (Fin n)) {z : G}, z ∈ ⨆ i ∈ s, V i →
      (MulAut.conj y).toMonoidHom z ∈ ⨆ i ∈ s.image σ, V i := by
    intro s z hz
    have : (⨆ i ∈ s, V i).map (MulAut.conj y).toMonoidHom ≤ ⨆ j ∈ s.image σ, V j := by
      rw [Subgroup.map_iSup]
      refine iSup_le fun i => ?_
      rw [Subgroup.map_iSup]
      refine iSup_le fun hi => ?_
      rw [hσ i]
      exact le_iSup₂_of_le (σ i) (Finset.mem_image_of_mem σ hi) le_rfl
    exact this (Subgroup.mem_map_of_mem _ hz)
  have hfix : (MulAut.conj y).toMonoidHom x = x := by
    show y * x * y⁻¹ = x
    rw [mul_inv_eq_iff_eq_mul]; exact hxy.symm
  have hex : ∃ k, ∃ s : Finset (Fin n), s.card = k ∧ x ∈ ⨆ i ∈ s, V i :=
    ⟨_, Finset.univ, rfl, (iSup_le fun i => iSup_le fun hi =>
      le_iSup₂_of_le i (Finset.mem_univ i) le_rfl :
        (⨆ i ∈ U, V i) ≤ ⨆ i ∈ (Finset.univ : Finset (Fin n)), V i) hxU⟩
  obtain ⟨s, hsk, hxs⟩ := Nat.find_spec hex
  have hmin : ∀ s' : Finset (Fin n), x ∈ (⨆ i ∈ s', V i) → s ⊆ s' := by
    intro s' hs'
    have h1 := mem_iSup_inter V hcomm hsup hcard s s' hxs hs'
    have h2 : Nat.find hex ≤ (s ∩ s').card := Nat.find_min' hex ⟨s ∩ s', rfl, h1⟩
    have h3 : s ∩ s' = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [← h3]; exact Finset.inter_subset_right
  have hsU : s ⊆ U := hmin U hxU
  have himg : s ⊆ s.image σ := by
    apply hmin
    have := hconjmem s hxs
    rwa [hfix] at this
  have heq : s = s.image σ :=
    Finset.eq_of_subset_of_card_le himg (Finset.card_image_le)
  have hcl : ∀ i ∈ s, σ i ∈ s := fun i hi => heq ▸ Finset.mem_image_of_mem σ hi
  by_cases hne : s.Nonempty
  · exact absurd hsU (hU s hne hcl)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hxs
    simpa using hxs

/-- A permutation has no non-empty stable set all of whose points are moved down by
some power. -/
theorem exists_not_lt_pow (σ : Equiv.Perm (Fin n)) (s0 : Finset (Fin n)) (hne : s0.Nonempty)
    (hcl : ∀ i ∈ s0, σ i ∈ s0) : ∃ m ∈ s0, ∀ k : ℕ, ¬ (σ ^ k) m < m := by
  obtain ⟨a, ha⟩ := hne
  have horb : ∀ k : ℕ, (σ ^ k) a ∈ s0 := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; exact hcl _ ih
  classical
  have hex : ∃ v, ∃ k : ℕ, ((σ ^ k) a).val = v := ⟨_, 0, rfl⟩
  obtain ⟨k0, hk0⟩ := Nat.find_spec hex
  refine ⟨(σ ^ k0) a, horb k0, fun k hlt => ?_⟩
  have hmin := Nat.find_min' hex (m := ((σ ^ (k + k0)) a).val) ⟨k + k0, rfl⟩
  rw [pow_add, Equiv.Perm.mul_apply] at hmin
  rw [← hk0] at hmin
  exact absurd hlt (not_lt.2 hmin)

open Classical in
/-- The number of moved points is at most twice the number of points that are moved down. -/
theorem card_moved_le (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i => σ i ≠ i).card ≤
      2 * (Finset.univ.filter fun i => ∃ k : ℕ, (σ ^ k) i < i).card := by
  classical
  set U := Finset.univ.filter fun i => ∃ k : ℕ, (σ ^ k) i < i with hUdef
  have hA : (Finset.univ.filter fun i => σ i ≠ i ∧ i ∉ U).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn σ (fun i hi => ?_) (fun a _ b _ h => σ.injective h)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
    obtain ⟨hne, hnU⟩ := hi
    have hnU' : ¬ ∃ k : ℕ, (σ ^ k) i < i := fun h => hnU (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp only [hUdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have hlt : i < σ i := lt_of_le_of_ne
      (not_lt.1 fun h => hnU' ⟨1, by simpa using h⟩) (Ne.symm hne)
    refine ⟨orderOf σ - 1, ?_⟩
    have hpos := orderOf_pos σ
    have : (σ ^ (orderOf σ - 1)) (σ i) = i := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]; rfl
    rw [this]; exact hlt
  have hB : (Finset.univ.filter fun i => σ i ≠ i ∧ i ∈ U).card ≤ U.card :=
    Finset.card_le_card fun i hi => by simp at hi; exact hi.2
  have hsub : (Finset.univ.filter fun i => σ i ≠ i) ⊆
      (Finset.univ.filter fun i => σ i ≠ i ∧ i ∉ U) ∪ (Finset.univ.filter fun i => σ i ≠ i ∧ i ∈ U) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases h : i ∈ U
    · exact Or.inr ⟨hi, h⟩
    · exact Or.inl ⟨hi, h⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ U.card + U.card := add_le_add hA hB
    _ = _ := by omega

end Pieces

/-- Remark (iv) in cardinality form: if `N = V₁ × ⋯ × V_n` is permuted by `G` (transitively),
`y` permutes the `V_j` with `n ≤ R · #moved`, then `|C_N(y)| ≤ |N|^{1 - 1/(2R)}`.
(Proof: `C_N(y)` is determined by the components at one representative per cycle; with `q`
cycles, `|C_N(y)| ≤ (|N|^{1/n})^q` and `q ≤ n - moved/2`.) -/
theorem fsp_of_moved_pieces [Finite G] (N : Subgroup G) [N.Normal] {n : ℕ}
    (V : Fin n → Subgroup G) (hV : IsDecomp N V)
    (htrans : ∀ i j, ∃ x : G, (V i).map (MulAut.conj x).toMonoidHom = V j)
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ V i, ∀ b ∈ V j, a * b = b * a) (y : G) (R : ℕ)
    (hR : 1 ≤ R) (hmv : n ≤ R * Nat.card {i : Fin n // (V i).map (MulAut.conj y).toMonoidHom ≠ V i}) :
    FspC N y R := by
  classical
  have hconj : ∀ (x : G) (i : Fin n), ∃ j, (V i).map (MulAut.conj x).toMonoidHom = V j := hV.2.2.2.2
  obtain ⟨hVN, hVbot, hsup, hcard, -⟩ := hV
  have hVinj : Function.Injective V := by
    intro i j hij
    by_contra hne
    have := iSup_inf_iSup_eq_bot V N hcomm hsup hcard (fun k => k = i) (fun k => k = j)
      (fun k h h' => hne (h.symm.trans h'))
    have e : ∀ i, (⨆ (k) (_ : k = i), V k) = V i := fun i => by simp
    rw [e, e, ← hij, inf_idem] at this
    exact hVbot i this
  have hφ : Function.Injective (MulAut.conj y).toMonoidHom := (MulAut.conj y).injective
  choose f hf using fun i => hconj y i
  have hfinj : Function.Injective f := by
    intro i i' h
    apply hVinj
    have h1 : (V i).map (MulAut.conj y).toMonoidHom = (V i').map (MulAut.conj y).toMonoidHom := by
      rw [hf, hf, h]
    exact Subgroup.map_injective hφ h1
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  have hσ : ∀ i, (V i).map (MulAut.conj y).toMonoidHom = V (σ i) := fun i => hf i
  have hmoved : Nat.card {i : Fin n // (V i).map (MulAut.conj y).toMonoidHom ≠ V i} =
      (Finset.univ.filter fun i => σ i ≠ i).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [hσ i, hVinj.ne_iff]
  set U : Finset (Fin n) := Finset.univ.filter fun i => ∃ k : ℕ, (σ ^ k) i < i with hUdef
  have hU : ∀ s0 : Finset (Fin n), s0.Nonempty → (∀ i ∈ s0, σ i ∈ s0) → ¬ s0 ⊆ U := by
    intro s0 hne hcl hsub
    obtain ⟨m, hm, hmin⟩ := exists_not_lt_pow σ s0 hne hcl
    have := hsub hm
    simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and] at this
    obtain ⟨k, hk⟩ := this
    exact hmin k hk
  have hmovedle := card_moved_le σ
  rw [← hUdef] at hmovedle
  -- the fixed points
  set C : Subgroup G := N ⊓ Subgroup.centralizer {y} with hC
  have hCPU : C ⊓ (⨆ i ∈ U, V i) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨⟨hxN, hxc⟩, hxU⟩ := Subgroup.mem_inf.1 hx
    have hxy : x * y = y * x :=
      (Subgroup.mem_centralizer_iff.1 hxc y (Set.mem_singleton y)).symm
    exact Subgroup.mem_bot.2 (eq_one_of_fixed_support V hcomm hsup hcard σ y hσ U hU hxU hxy)
  have hCN : C ≤ N := inf_le_left
  have hPUN : (⨆ i ∈ U, V i) ≤ N :=
    iSup_le fun i => iSup_le fun _ => hVN i
  have h1 := card_mul_card_le_inf hCN hPUN
  rw [hCPU, Subgroup.card_bot, one_mul] at h1
  have h2 := prod_card_le_card_iSup V hcomm hsup hcard U
  -- equal orders
  obtain ⟨v, hv, hvpos⟩ : ∃ v, (∀ i, Nat.card (V i) = v) ∧ 0 < v := by
    rcases n with _ | k
    · exact ⟨1, fun i => i.elim0, one_pos⟩
    · have hφ' : ∀ x : G, Function.Injective (MulAut.conj x).toMonoidHom :=
        fun x => (MulAut.conj x).injective
      refine ⟨Nat.card (V 0), fun i => ?_, Nat.card_pos⟩
      obtain ⟨x, hx⟩ := htrans 0 i
      rw [← hx, Subgroup.card_map_of_injective (hφ' x)]
  have hprodU : ∏ i ∈ U, Nat.card (V i) = v ^ U.card := by
    rw [Finset.prod_congr rfl (fun i _ => hv i), Finset.prod_const]
  have hN : Nat.card N = v ^ n := by
    rw [hcard, Finset.prod_congr rfl (fun i _ => hv i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hUn : U.card ≤ n := by
    simpa using Finset.card_le_univ U
  have hc : Nat.card {x : N // (x : G) * y = y * (x : G)} = Nat.card C := card_fixed_eq N y
  rw [hprodU] at h2
  have h3 : Nat.card C * v ^ U.card ≤ v ^ n := by
    rw [← hN]; exact (Nat.mul_le_mul_left _ h2).trans h1
  obtain ⟨t, ht⟩ : ∃ t, n = t + U.card := ⟨n - U.card, by omega⟩
  have h4 : Nat.card C ≤ v ^ t := by
    have : Nat.card C * v ^ U.card ≤ v ^ t * v ^ U.card := by
      rw [← pow_add, ← ht]; exact h3
    exact Nat.le_of_mul_le_mul_right this (pow_pos hvpos _)
  -- the arithmetic
  obtain ⟨S, hS1, hS2⟩ : ∃ S, 2 * R = S + 1 ∧ 2 * R - 1 = S := ⟨2 * R - 1, by omega, rfl⟩
  have hn : n ≤ (S + 1) * U.card := by
    rw [hmoved] at hmv
    calc n ≤ R * _ := hmv
      _ ≤ R * (2 * U.card) := Nat.mul_le_mul_left _ hmovedle
      _ = (2 * R) * U.card := by ring
      _ = _ := by rw [hS1]
  have htS : t ≤ U.card * S := by nlinarith
  unfold FspC
  rw [hc, hN, hS2]
  calc Nat.card C ^ (2 * R) ≤ (v ^ t) ^ (2 * R) := Nat.pow_le_pow_left h4 _
    _ = v ^ (t * (S + 1)) := by rw [← pow_mul, hS1]
    _ ≤ v ^ (n * S) := Nat.pow_le_pow_right hvpos (by rw [ht]; nlinarith)
    _ = (v ^ n) ^ S := by rw [pow_mul]

theorem comm_of_commutator_bot {N : Subgroup G} (hab : ⁅N, N⁆ = ⊥) {x y : G} (hx : x ∈ N)
    (hy : y ∈ N) : x * y = y * x := by
  have h := Subgroup.commutator_mem_commutator hx hy
  rw [hab, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
  exact h

/-- In an abelian normal subgroup `N` of a finite group, a family of subgroups has
`|⨆ X i| ≤ ∏ |X i|`. -/
theorem card_iSup_le_prod_of_ab [Finite G] {N : Subgroup G} (hab : ⁅N, N⁆ = ⊥) {ι : Type*} [Fintype ι]
    (X : ι → Subgroup G) (hX : ∀ i, X i ≤ N) :
    Nat.card (⨆ i, X i : Subgroup G) ≤ ∏ i, Nat.card (X i) := by
  have hcomm : Pairwise fun i j : ι => ∀ x y : G, x ∈ X i → y ∈ X j → Commute x y :=
    fun i j _ x y hx hy => comm_of_commutator_bot hab (hX i hx) (hX j hy)
  let φ := Subgroup.noncommPiCoprod hcomm
  rw [← Subgroup.noncommPiCoprod_range (hcomm := hcomm)]
  calc Nat.card φ.range ≤ Nat.card (∀ i, X i) :=
        Nat.card_le_card_of_surjective _ φ.rangeRestrict_surjective
    _ = _ := Nat.card_pi

/-- Independence of the pieces of a decomposition (of an abelian `N`): a piece lying in the
supremum of pieces indexed by a set not containing it is trivial. -/
theorem decomp_eq_bot_of_le_iSup [Finite G] {N : Subgroup G} (hab : ⁅N, N⁆ = ⊥) {n : ℕ}
    {V : Fin n → Subgroup G} (hV : IsDecomp N V) (p : Fin n → Prop) (j : Fin n) (hj : ¬ p j)
    (h : V j ≤ ⨆ i : {i // p i}, V i) : V j = ⊥ := by
  classical
  obtain ⟨hVN, -, hsup, hcard, -⟩ := hV
  have hcomm : Pairwise fun i j : Fin n => ∀ x y : G, x ∈ V i → y ∈ V j → Commute x y :=
    fun i j _ x y hx hy => comm_of_commutator_bot hab (hVN i hx) (hVN j hy)
  let φ := Subgroup.noncommPiCoprod hcomm
  have hrange : φ.range = N := by
    rw [Subgroup.noncommPiCoprod_range (hcomm := hcomm)]; exact hsup
  have hinj : Function.Injective φ := by
    have h1 := Subgroup.card_ker_mul_card_range φ
    rw [hrange, Nat.card_pi, ← hcard] at h1
    have hNpos : 0 < Nat.card N := Nat.card_pos
    have : Nat.card φ.ker = 1 := by
      have : Nat.card φ.ker * Nat.card N = 1 * Nat.card N := by rw [h1, one_mul]
      exact Nat.eq_of_mul_eq_mul_right hNpos this
    exact (MonoidHom.ker_eq_bot_iff φ).1 (Subgroup.card_eq_one.1 this)
  let D : Subgroup (∀ i, V i) := Subgroup.pi {i | ¬ p i} (fun _ => ⊥)
  have hle : (⨆ i : {i // p i}, V i) ≤ D.map φ := by
    refine iSup_le fun ⟨i, hi⟩ x hx => ?_
    refine ⟨Pi.mulSingle i ⟨x, hx⟩, ?_, Subgroup.noncommPiCoprod_mulSingle i ⟨x, hx⟩⟩
    intro k hk
    have hki : k ≠ i := fun e => hk (e ▸ hi)
    simp [Pi.mulSingle_eq_of_ne hki]
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨u, hu, hφu⟩ := hle (h hv)
  have : u = Pi.mulSingle j ⟨v, hv⟩ :=
    hinj (by rw [hφu, Subgroup.noncommPiCoprod_mulSingle])
  have hj' := hu j hj
  rw [this] at hj'
  simpa using hj'

/-- Conjugation by a product. -/
theorem map_conj_mul (x y : G) (A : Subgroup G) :
    A.map (MulAut.conj (x * y)).toMonoidHom =
      (A.map (MulAut.conj y).toMonoidHom).map (MulAut.conj x).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext g
  simp [mul_assoc]

theorem map_conj_one_mod (A : Subgroup G) : A.map (MulAut.conj (1 : G)).toMonoidHom = A := by
  ext g
  simp [Subgroup.mem_map]

/-- Given a decomposition of a minimal normal abelian `N` into `n ≥ 2` pieces, there is a maximal
subgroup `K` of `G` and a decomposition indexed by `G ⧸ K` (a primitive `G`-set) with the
pieces permuted as the cosets. -/
theorem exists_primitive_decomp [Finite G] {N : Subgroup G} (hab : ⁅N, N⁆ = ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) {n : ℕ}
    {V : Fin n → Subgroup G} (hn : 2 ≤ n) (hV : IsDecomp N V) :
    ∃ (K : Subgroup G) (_ : IsCoatom K) (m : ℕ) (W : Fin m → Subgroup G) (e : G ⧸ K ≃ Fin m),
      IsDecomp N W ∧ Function.Injective W ∧ ∀ (x : G) (q : G ⧸ K),
        (W (e q)).map (MulAut.conj x).toMonoidHom = W (e (x • q)) := by
  classical
  obtain ⟨hVN, hbot, hsup, hcard, hconj⟩ := id hV
  choose act hact using hconj
  have hinj : Function.Injective V := by
    intro i j hij
    by_contra hne
    exact hbot i (decomp_eq_bot_of_le_iSup hab hV (fun k => k = j) i hne
      (hij ▸ le_iSup (fun k : {k // k = j} => V k) ⟨j, rfl⟩))
  have act_one : ∀ i, act 1 i = i := fun i => hinj (by rw [← hact, map_conj_one_mod])
  have act_mul : ∀ x y i, act (x * y) i = act x (act y i) := by
    intro x y i
    apply hinj
    rw [← hact (x * y) i, map_conj_mul, hact y i, hact x (act y i)]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin n, i1.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  let H : Subgroup G :=
    { carrier := {g | act g i0 = i0}
      mul_mem' := fun {a b} ha hb => by
        show act (a * b) i0 = i0
        rw [act_mul]; exact (congrArg (act a) hb).trans ha
      one_mem' := act_one i0
      inv_mem' := fun {a} ha => by
        have h1 := act_mul a⁻¹ a i0
        have ha' : act a i0 = i0 := ha
        rw [inv_mul_cancel, act_one, ha'] at h1
        exact h1.symm }
  have trans : ∀ i, ∃ g, act g i0 = i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j, hj⟩ := hcon
    set M : Subgroup G := ⨆ i : {i // ∃ g, act g i0 = i}, V i with hM
    have hMN : M ≤ N := iSup_le fun i => hVN i
    have hmap : ∀ x : G, M.map (MulAut.conj x).toMonoidHom ≤ M := by
      intro x
      rw [hM, Subgroup.map_iSup]
      refine iSup_le fun ⟨i, g, hg⟩ => ?_
      rw [hact x i]
      exact le_iSup (fun i : {i // ∃ g, act g i0 = i} => V i) ⟨act x i, x * g, by rw [act_mul, hg]⟩
    haveI : M.Normal := ⟨fun m hm x => by simpa using hmap x ⟨m, hm, rfl⟩⟩
    have hV0 : V i0 ≤ M := le_iSup (fun i : {i // ∃ g, act g i0 = i} => V i) ⟨i0, 1, act_one i0⟩
    rcases hmin M inferInstance hMN with h | h
    · exact hbot i0 (le_bot_iff.1 (h ▸ hV0))
    · exact hbot j (decomp_eq_bot_of_le_iSup hab hV (fun i => ∃ g, act g i0 = i) j
        (fun ⟨g, hg⟩ => hj g hg) (by rw [← hM, h]; exact hVN j))
  have hHtop : H ≠ ⊤ := by
    intro h
    obtain ⟨g, hg⟩ := trans i1
    have : act g i0 = i0 := by
      have hg' : g ∈ H := by rw [h]; trivial
      exact hg'
    rw [this] at hg
    have := congrArg Fin.val hg
    omega
  obtain ⟨K, hKco, hHK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hHtop
  have trans' := trans
  choose c hc using trans
  let β : Fin n → G ⧸ K := fun i => ((c i : G) : G ⧸ K)
  have hβ_act : ∀ g, β (act g i0) = (g : G ⧸ K) := by
    intro g
    have key : ∀ c0 : G, act c0 i0 = act g i0 → (c0 : G ⧸ K) = g := by
      intro c0 h0
      rw [QuotientGroup.eq]
      apply hHK
      show act (c0⁻¹ * g) i0 = i0
      rw [act_mul, ← h0, ← act_mul, inv_mul_cancel, act_one]
    exact key _ (hc _)
  have hβ_smul : ∀ x i, β (act x i) = x • β i := by
    intro x i
    obtain ⟨g, rfl⟩ := trans' i
    rw [← act_mul, hβ_act, hβ_act]
    rfl
  have fiber : ∀ q : G ⧸ K, ∃ i, β i = q := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨act g i0, hβ_act g⟩
  let W : G ⧸ K → Subgroup G := fun q => ⨆ i : {i // β i = q}, V i
  have hWN : ∀ q, W q ≤ N := fun q => iSup_le fun i => hVN i
  have hWbot : ∀ q, W q ≠ ⊥ := by
    intro q h
    obtain ⟨i, hi⟩ := fiber q
    exact hbot i (le_bot_iff.1 (h ▸ le_iSup (fun i : {i // β i = q} => V i) ⟨i, hi⟩))
  have hWsup : (⨆ q, W q) = N := by
    refine le_antisymm (iSup_le hWN) ?_
    rw [← hsup]
    exact iSup_le fun i => le_iSup_of_le (β i)
      (le_iSup (fun i' : {i' // β i' = β i} => V i') ⟨i, rfl⟩)
  have hWconj : ∀ (x : G) (q : G ⧸ K),
      (W q).map (MulAut.conj x).toMonoidHom = W (x • q) := by
    intro x q
    show (⨆ i : {i // β i = q}, V i).map _ = ⨆ i : {i // β i = x • q}, V i
    rw [Subgroup.map_iSup]
    apply le_antisymm
    · refine iSup_le fun ⟨i, hi⟩ => ?_
      rw [hact x i]
      exact le_iSup (fun i : {i // β i = x • q} => V i) ⟨act x i, by rw [hβ_smul, hi]⟩
    · refine iSup_le fun ⟨j, hj⟩ => ?_
      have hji : act x (act x⁻¹ j) = j := by rw [← act_mul, mul_inv_cancel, act_one]
      have hb : β (act x⁻¹ j) = q := by
        apply smul_left_cancel x
        rw [← hβ_smul, hji, hj]
      calc V j = (V (act x⁻¹ j)).map (MulAut.conj x).toMonoidHom := by rw [hact, hji]
        _ ≤ _ := le_iSup (fun i : {i // β i = q} => (V i).map (MulAut.conj x).toMonoidHom)
          ⟨act x⁻¹ j, hb⟩
  have hWinj : Function.Injective W := by
    intro q q' h
    obtain ⟨i, hi⟩ := fiber q
    have h1 : V i ≤ ⨆ i : {i // β i = q'}, V i := by
      have h2 : V i ≤ W q := le_iSup (fun i : {i // β i = q} => V i) ⟨i, hi⟩
      rw [h] at h2
      exact h2
    by_contra hne
    exact hbot i (decomp_eq_bot_of_le_iSup hab hV (fun k => β k = q') i (hi ▸ hne) h1)
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite _
  have hWcard : Nat.card N = ∏ q, Nat.card (W q) := by
    apply le_antisymm
    · rw [← hWsup]
      exact card_iSup_le_prod_of_ab hab W hWN
    · calc ∏ q, Nat.card (W q) ≤ ∏ q, ∏ i : {i // β i = q}, Nat.card (V i) :=
            Finset.prod_le_prod' fun q _ =>
              card_iSup_le_prod_of_ab hab (fun i : {i // β i = q} => V i) (fun i => hVN i)
        _ = ∏ i, Nat.card (V i) := Fintype.prod_fiberwise β (fun i => Nat.card (V i))
        _ = Nat.card N := hcard.symm
  let e : G ⧸ K ≃ Fin (Nat.card (G ⧸ K)) := Finite.equivFin _
  refine ⟨K, hKco, _, fun i => W (e.symm i), e, ⟨fun i => hWN _, fun i => hWbot _, ?_, ?_, ?_⟩,
    hWinj.comp e.symm.injective, ?_⟩
  · rw [e.symm.iSup_comp (g := W)]; exact hWsup
  · rw [hWcard]; exact (Equiv.prod_comp e.symm (fun q => Nat.card (W q))).symm
  · intro x i
    refine ⟨e (x • e.symm i), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hWconj x _
  · intro x q
    simpa using hWconj x q

theorem perm_comm_of_card_two {Q : Type*} [Finite Q] (h : Nat.card Q = 2) (a b : Equiv.Perm Q) :
    a * b = b * a := by
  haveI : Fact (Nat.card (Equiv.Perm Q)).Prime := ⟨by rw [Nat.card_perm, h]; decide⟩
  haveI : IsCyclic (Equiv.Perm Q) := isCyclic_of_prime_card (p := Nat.card (Equiv.Perm Q)) rfl
  exact (IsCyclic.commGroup (α := Equiv.Perm Q)).mul_comm a b

/-- **Imprimitive abelian chief factor** (NS12 Reductions (i), Prop `epsilon-prop`, and
Remark (iv)).  Choose a decomposition with the least number `n ≥ 2` of pieces; then `G` acts
primitively on the set of pieces, `n = 2` is handled by `G' ≤ ker`, `n ≥ 3` by `primSet_fpp`;
conclude by `fsp_of_moved_pieces`. -/
theorem module_imprimitive_fsp (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G), FppHyp y →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → ⁅N, N⁆ = ⊥ →
      ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → IsDecomp N V → ∃ i, FspC N (y i) R := by
  classical
  obtain ⟨R, hR, hprim⟩ := primSet_fpp.{u} r
  refine ⟨R, hR, ?_⟩
  intro G _ _ y hy N _ hN hmin hab n V hn hV
  obtain ⟨K, hK, m, W, e, hW, hWinj, hWconj⟩ := exists_primitive_decomp hab hmin hn hV
  have hKtop : K ≠ ⊤ := hK.1
  haveI : Nontrivial (G ⧸ K) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    apply hKtop
    rw [eq_top_iff]
    intro g _
    have h := QuotientGroup.eq.1 (Subsingleton.elim (g : G ⧸ K) ((1 : G) : G ⧸ K))
    simpa using h
  haveI : MulAction.IsPreprimitive G (G ⧸ K) :=
    (MulAction.isCoatom_stabilizer_iff_preprimitive G ((1 : G) : G ⧸ K)).1
      (by rw [MulAction.stabilizer_quotient]; exact hK)
  have hm : Nat.card (G ⧸ K) = m := by rw [Nat.card_congr e, Nat.card_fin]
  have hmoved : ∀ g : G, Nat.card {i : Fin m // (W i).map (MulAut.conj g).toMonoidHom ≠ W i} =
      Nat.card {q : G ⧸ K // g • q ≠ q} := by
    intro g
    refine Nat.card_congr (e.symm.subtypeEquiv fun i => ?_)
    obtain ⟨q, rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    rw [hWconj]
    exact (hWinj.ne_iff).trans (e.injective.ne_iff)
  have htransW : ∀ i j, ∃ x : G, (W i).map (MulAut.conj x).toMonoidHom = W j := by
    intro i j
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G (e.symm i) (e.symm j)
    refine ⟨x, ?_⟩
    have := hWconj x (e.symm i)
    simpa [hx] using this
  have hcommW : ∀ i j, i ≠ j → ∀ a ∈ W i, ∀ b ∈ W j, a * b = b * a := by
    intro i j _ a ha b hb
    have h1 := Subgroup.commutator_mem_commutator (hW.1 i ha) (hW.1 j hb)
    rw [hab, Subgroup.mem_bot] at h1
    exact (commutatorElement_eq_one_iff_mul_comm).mp h1
  by_cases h3 : 3 ≤ Nat.card (G ⧸ K)
  · obtain ⟨i, hi⟩ := hprim G y (G ⧸ K) h3 hy
    refine ⟨i, fsp_of_moved_pieces N W hW htransW hcommW (y i) R hR ?_⟩
    rw [hmoved, ← hm]
    exact hi
  · have h2 : Nat.card (G ⧸ K) = 2 := by
      have := Finite.one_lt_card (α := G ⧸ K)
      omega
    have hex : ∃ i, ∃ q : G ⧸ K, y i • q ≠ q := by
      by_contra hno
      push Not at hno
      let f := MulAction.toPermHom G (G ⧸ K)
      have hc := perm_comm_of_card_two h2
      have h1 : (⊤ : Subgroup G) ≤ f.ker := by
        rw [← hy.1, sup_le_iff]
        constructor
        · rw [commutator_def, Subgroup.commutator_le]
          intro a _ b _
          rw [MonoidHom.mem_ker, map_commutatorElement]
          exact commutatorElement_eq_one_iff_mul_comm.2 (hc _ _)
        · rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, MonoidHom.mem_ker]
          exact Equiv.ext fun q => by simpa [f] using hno i q
      apply hKtop
      rw [eq_top_iff]
      intro g _
      have hg := h1 (Subgroup.mem_top g)
      rw [MonoidHom.mem_ker] at hg
      have h5 : g • ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := by
        simpa [f] using Equiv.Perm.ext_iff.1 hg ((1 : G) : G ⧸ K)
      have h6 : g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ K) := h5
      rwa [MulAction.stabilizer_quotient] at h6
    obtain ⟨i, q0, hq0⟩ := hex
    refine ⟨i, fsp_of_moved_pieces N W hW htransW hcommW (y i) R hR ?_⟩
    have hall : ∀ q : G ⧸ K, y i • q ≠ q := by
      obtain ⟨b, hb, huniq⟩ := (Nat.card_eq_two_iff' q0).1 h2
      have hq0b : y i • q0 = b := huniq _ hq0
      intro q
      by_cases hq : q = q0
      · rwa [hq]
      · have hqb : q = b := huniq q hq
        rw [hqb]
        intro hfix
        exact hb (smul_left_cancel (y i) (hq0b.trans hfix.symm)).symm
    rw [hmoved, ← hm, Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    exact Nat.le_mul_of_pos_left _ hR

/-- **Lemma `comm`** (NS12): `S` quasisimple, `[S, S^y] = 1`; then `S` is generated by
`1 + 6δ` conjugates `y^{g_j}` (`g_j ∈ S`), where `δ` is the commutator width/generation constant.
Proof: `[u⁻¹, v] = [[u,y],v] = y⁻¹ y^u y^{-uv} y^v`, and `S` is generated by `2δ` commutators
(two generators, each a product of `c` commutators; lifts of generators of `S/Z(S)` generate
the perfect group `S`). -/
theorem comm_lemma (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u}) :
    ∃ L : ℕ, ∀ (G : Type u) [Group G] [Finite G] (S : Subgroup G) (hS : KeyThm.IsQuasisimple S)
      (y : G), (∀ s ∈ S, ∀ t ∈ S, s * (y * t * y⁻¹) = (y * t * y⁻¹) * s) →
      ∃ g : Fin L → G, (∀ j, g j ∈ S) ∧
        S ≤ Subgroup.closure (Set.range fun j => g j * y * (g j)⁻¹) :=
  comm_lemma_core hB hδ

/-- **Clifford** (NS12, end of "Primitive modules"): `N` an abelian minimal normal subgroup with
no system of imprimitivity (a primitive module), `M ⊴ G`, `S ⊴ M` not centralizing `N`. Then
`C_N(S) = 1`.  (`V|_M` is homogeneous, so `C_V(S)` is a nonzero `M`-submodule only if `S` acts
trivially.) -/
theorem clifford_fixed_zero [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hprim : ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ IsDecomp N V)
    (M S : Subgroup G) [M.Normal] (hSM : S ≤ M) (hS : (S.subgroupOf M).Normal)
    (hSN : ¬ ∀ s ∈ S, ∀ v ∈ N, s * v = v * s) :
    ∀ v ∈ N, (∀ s ∈ S, s * v = v * s) → v = 1 :=
  Clifford.clifford_core N hN hmin hab (fun n V hn h => hprim n V hn h) M S hSM hS hSN

/-- Commutator estimate (NS12 `c-formula`): `|C_N(y)|² ≤ |C_N([f,y])| · |N|`. -/
theorem card_fixed_sq_le [Finite G] (N : Subgroup G) [N.Normal] (y f : G) :
    Nat.card (N ⊓ Subgroup.centralizer {y} : Subgroup G) ^ 2 ≤
      Nat.card (N ⊓ Subgroup.centralizer {f * y * f⁻¹ * y⁻¹} : Subgroup G) * Nat.card N := by
  set C : Subgroup G := N ⊓ Subgroup.centralizer {y} with hC
  set C' : Subgroup G := C.map (MulAut.conj f).toMonoidHom with hC'
  have hCN : C ≤ N := inf_le_left
  have hC'N : C' ≤ N := by
    rintro _ ⟨c, hc, rfl⟩
    exact Subgroup.Normal.conj_mem ‹N.Normal› c (hCN hc) f
  have hcard : Nat.card C' = Nat.card C :=
    Subgroup.card_map_of_injective (MulAut.conj f).injective
  have key := card_mul_card_le_inf (N := N) hCN hC'N
  have hle : (C ⊓ C' : Subgroup G) ≤ N ⊓ Subgroup.centralizer {f * y * f⁻¹ * y⁻¹} := by
    intro v hv
    obtain ⟨hv1, c, hc, rfl⟩ := hv
    refine ⟨hC'N ⟨c, hc, rfl⟩, Subgroup.mem_centralizer_iff.2 fun h hh => ?_⟩
    rw [Set.mem_singleton_iff.1 hh]
    have hy : Commute y c := Subgroup.mem_centralizer_iff.1 hc.2 y rfl
    have h1 : Commute (f * y * f⁻¹) (MulAut.conj f c) := by
      have := hy.map (MulAut.conj f).toMonoidHom
      simpa [MulAut.conj_apply, mul_assoc] using this
    have h2 : Commute y⁻¹ (MulAut.conj f c) :=
      (show Commute y (MulAut.conj f c) from Subgroup.mem_centralizer_iff.1 hv1.2 y rfl).inv_left
    exact (h1.mul_left h2).eq
  have := Subgroup.card_le_of_le hle
  rw [hcard] at key
  calc _ = Nat.card C * Nat.card C := by ring
    _ ≤ _ := key
    _ ≤ _ := Nat.mul_le_mul_right _ this

/-- **Clifford, freeness**: `M ⊴ G` with `C_G(N) ≤ M` and `M/C_G(N)` abelian: every element of `M`
outside `C_G(N)` has no non-trivial fixed point on the primitive module `N`. -/
theorem free_of_abelian_normal [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hprim : ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ IsDecomp N V)
    (M : Subgroup G) [M.Normal] (hKM : Subgroup.centralizer (N : Set G) ≤ M)
    (hM : ⁅M, M⁆ ≤ Subgroup.centralizer (N : Set G)) :
    ∀ t ∈ M, t ∉ Subgroup.centralizer (N : Set G) → ∀ v ∈ N, t * v = v * t → v = 1 := by
  intro t htM htK v hv htv
  set K := Subgroup.centralizer (N : Set G) with hK
  set S : Subgroup G := Subgroup.zpowers t ⊔ K with hS
  have hKS : K ≤ S := le_sup_right
  have htS : t ∈ S := Subgroup.mem_sup_left (Subgroup.mem_zpowers t)
  have hSM : S ≤ M := sup_le ((Subgroup.zpowers_le).2 htM) hKM
  have hKn : K.Normal := inferInstance
  have hnorm : (S.subgroupOf M).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hn' : (n : G) ∈ S := hn
    have hle : S ≤ S.comap (MulAut.conj (g : G)).toMonoidHom := by
      refine sup_le ((Subgroup.zpowers_le).2 ?_) fun k hk => ?_
      · have hc : (g : G) * t * (g : G)⁻¹ * t⁻¹ ∈ K := hM (Subgroup.commutator_mem_commutator g.2 htM)
        have : (g : G) * t * (g : G)⁻¹ = ((g : G) * t * (g : G)⁻¹ * t⁻¹) * t := by group
        show (g : G) * t * (g : G)⁻¹ ∈ S
        rw [this]
        exact S.mul_mem (hKS hc) htS
      · exact hKS (Subgroup.Normal.conj_mem hKn k hk g)
    exact hle hn'
  refine clifford_fixed_zero N hN hmin hab hprim M S hSM hnorm ?_ v hv ?_
  · intro h
    apply htK
    intro w hw
    exact (h t htS w hw).symm
  · intro s hs
    have hle : S ≤ Subgroup.centralizer {v} := by
      refine sup_le ((Subgroup.zpowers_le).2 ?_) fun k hk => ?_
      · exact Subgroup.mem_centralizer_iff.2 fun h hh => by
          rw [Set.mem_singleton_iff.1 hh]; exact htv.symm
      · exact Subgroup.mem_centralizer_iff.2 fun h hh => by
          rw [Set.mem_singleton_iff.1 hh]; exact Subgroup.mem_centralizer_iff.1 hk v hv
    exact (Subgroup.mem_centralizer_iff.1 (hle hs) v rfl).symm

/-- An abelian group acting freely (non-identity elements have only the trivial fixed point) by
automorphisms on a nontrivial finite abelian group is cyclic: it embeds in the unit group of the
field `A / Ann(W)` for a simple submodule `W`. -/
theorem isCyclic_of_free_action {Γ V : Type*} [Group Γ] [Finite Γ] [CommGroup V] [Finite V] [Nontrivial V]
    (hc : ∀ a b : Γ, a * b = b * a) (ρ : Γ →* MulAut V)
    (hfree : ∀ g : Γ, g ≠ 1 → ∀ v : V, ρ g v = v → v = 1) : IsCyclic Γ := by
  classical
  letI : CommGroup Γ := { ‹Group Γ› with mul_comm := hc }
  let ρ' : Representation ℤ Γ (Additive V) :=
    { toFun := fun g => (MonoidHom.toAdditive (ρ g : V →* V)).toIntLinearMap
      map_one' := LinearMap.ext fun x => congrArg Additive.ofMul (by simp : (ρ 1) x.toMul = x.toMul)
      map_mul' := fun a b => LinearMap.ext fun x =>
        congrArg Additive.ofMul (by simp : (ρ (a * b)) x.toMul = ρ a (ρ b x.toMul)) }
  have hρ' : ∀ g x, ρ' g x = Additive.ofMul (ρ g x.toMul) := fun g x => rfl
  haveI : Finite ρ'.asModule := Finite.of_equiv _ ρ'.asModuleEquiv.symm.toEquiv
  haveI : Nontrivial ρ'.asModule := ρ'.asModuleEquiv.toEquiv.nontrivial
  haveI : Finite (Submodule (MonoidAlgebra ℤ Γ) ρ'.asModule) :=
    Finite.of_injective (β := Set ρ'.asModule)
      (fun S : Submodule (MonoidAlgebra ℤ Γ) ρ'.asModule => (S : Set ρ'.asModule))
      SetLike.coe_injective
  haveI : IsAtomic (Submodule (MonoidAlgebra ℤ Γ) ρ'.asModule) :=
    isAtomic_of_orderBot_wellFounded_lt Finite.to_wellFoundedLT
  obtain ⟨W, hW, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule (MonoidAlgebra ℤ Γ) ρ'.asModule)).resolve_left
    top_ne_bot
  haveI : IsSimpleModule (MonoidAlgebra ℤ Γ) W := isSimpleModule_iff_isAtom.2 hW
  haveI hmax := IsSimpleModule.annihilator_isMaximal (R := MonoidAlgebra ℤ Γ) (M := W)
  let m := Module.annihilator (MonoidAlgebra ℤ Γ) W
  haveI : m.IsMaximal := hmax
  let f : Γ →* (MonoidAlgebra ℤ Γ ⧸ m) :=
    (Ideal.Quotient.mk m : MonoidAlgebra ℤ Γ →+* _).toMonoidHom.comp (MonoidAlgebra.of ℤ Γ)
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hg1
    have hmem : MonoidAlgebra.of ℤ Γ g - 1 ∈ m := by
      rw [← Ideal.Quotient.eq]; simpa [f] using hg
    haveI := IsSimpleModule.nontrivial (MonoidAlgebra ℤ Γ) W
    obtain ⟨w, hw⟩ : ∃ w : W, w ≠ 0 := exists_ne 0
    have hz : (MonoidAlgebra.of ℤ Γ g - 1) • w = 0 := (Module.mem_annihilator.1 hmem) w
    set x : ρ'.asModule := (w : ρ'.asModule) with hx
    have hz' : ρ' g (ρ'.asModuleEquiv x) = ρ'.asModuleEquiv x := by
      have := congrArg Subtype.val hz
      simp [sub_smul] at this
      exact sub_eq_zero.1 this
    have hxne : x ≠ 0 := fun h => hw (Subtype.ext h)
    have h1 : ρ g (ρ'.asModuleEquiv x).toMul = (ρ'.asModuleEquiv x).toMul :=
      congrArg Additive.toMul hz'
    have h2 := hfree g hg1 _ h1
    exact hxne (ρ'.asModuleEquiv.map_eq_zero_iff.1 h2)
  exact isCyclic_of_injective_ringHom f hinj

/-- An abelian normal subgroup of `Γ = G/C_G(N)` is cyclic (it acts freely on the primitive
module `N`, hence embeds in the unit group of a finite field). -/
theorem cyclic_of_abelian_normal [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hprim : ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ IsDecomp N V)
    (M : Subgroup G) [M.Normal] (hKM : Subgroup.centralizer (N : Set G) ≤ M)
    (hM : ⁅M, M⁆ ≤ Subgroup.centralizer (N : Set G)) :
    IsCyclic (M ⧸ (Subgroup.centralizer (N : Set G)).subgroupOf M) := by
  classical
  set K := Subgroup.centralizer (N : Set G) with hK
  have hfree := free_of_abelian_normal N hN hmin hab hprim M hKM hM
  letI : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => by
      have := Subgroup.commutator_mem_commutator a.2 b.2
      rw [hab] at this
      have h1 : (a : G) * b * (a : G)⁻¹ * (b : G)⁻¹ = 1 := this
      apply Subtype.ext
      calc (a : G) * b = ((a : G) * b * (a : G)⁻¹ * (b : G)⁻¹) * (b * a) := by group
        _ = b * a := by rw [h1, one_mul] }
  haveI : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).2 hN
  let ψ : M →* MulAut N := (MulAut.conjNormal (H := N)).comp M.subtype
  have hψ : ∀ m : M, ∀ n : N, ((ψ m n : N) : G) = (m : G) * n * (m : G)⁻¹ := fun m n => rfl
  have hker : ∀ m : M, ψ m = 1 ↔ (m : G) ∈ K := by
    intro m
    constructor
    · intro h
      refine Subgroup.mem_centralizer_iff.2 fun n hn => ?_
      have := congrArg (fun f : MulAut N => ((f ⟨n, hn⟩ : N) : G)) h
      simp only [hψ] at this
      show n * (m : G) = (m : G) * n
      have h2 : (m : G) * n * (m : G)⁻¹ = n := this
      calc n * (m : G) = ((m : G) * n * (m : G)⁻¹) * m := by rw [h2]
        _ = _ := by group
    · intro h
      ext n
      rw [hψ]
      have := Subgroup.mem_centralizer_iff.1 h n n.2
      show (m : G) * n * (m : G)⁻¹ = n
      calc (m : G) * n * (m : G)⁻¹ = ((m : G) * n) * (m : G)⁻¹ := rfl
        _ = n := by rw [← this]; group
  let ρ : (M ⧸ K.subgroupOf M) →* MulAut N :=
    QuotientGroup.lift (K.subgroupOf M) ψ (fun m hm => (hker m).2 hm)
  refine isCyclic_of_free_action (V := N) ?_ ρ ?_
  · intro a b
    induction a using QuotientGroup.induction_on with | _ x => ?_
    induction b using QuotientGroup.induction_on with | _ y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have := hM (Subgroup.commutator_mem_commutator (M.inv_mem y.2) (M.inv_mem x.2))
    show ((x : G) * y)⁻¹ * ((y : G) * x) ∈ K
    simpa [commutatorElement_def, mul_assoc] using this
  · intro q hq0 v hv
    induction q using QuotientGroup.induction_on with | _ m => ?_
    refine Subtype.ext (hfree m m.2 ?_ v v.2 ?_)
    · intro hmK
      exact hq0 ((QuotientGroup.eq_one_iff _).2 hmK)
    · have h1 : ((ψ m v : N) : G) = v := by
        rw [show ψ m v = ρ (QuotientGroup.mk m) v from rfl, hv]
      rw [hψ] at h1
      calc (m : G) * v = ((m : G) * v * (m : G)⁻¹) * m := by group
        _ = _ := by rw [h1]

/-- Conjugation by `g ∈ G` induces an automorphism of `F/K` for `K ≤ F` normal in `G`. -/
theorem quot_conj_aut (K F : Subgroup G) [K.Normal] [F.Normal] (g : G) :
    ∃ ψ : MulAut (F ⧸ K.subgroupOf F), ∀ f : F,
      ψ (f : F ⧸ K.subgroupOf F) =
        ((⟨g * f * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ f.2 g⟩ : F) :
          F ⧸ K.subgroupOf F) := by
  have hmem : ∀ (g : G) (x : F), ((MulAut.conjNormal g : MulAut F) x : G) = g * x * g⁻¹ :=
    fun g x => by
    simp [MulAut.conjNormal_apply]
  have hle : ∀ g : G, (K.subgroupOf F).map (((MulAut.conjNormal g : MulAut F)) : F →* F) ≤
      K.subgroupOf F := by
    intro g x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : (y : G) ∈ K := hy
    show ((MulAut.conjNormal g : MulAut F) y : G) ∈ K
    rw [hmem g]
    exact Subgroup.Normal.conj_mem inferInstance _ hy' g
  have hmap : (K.subgroupOf F).map (((MulAut.conjNormal g : MulAut F)) : F →* F) =
      K.subgroupOf F := by
    refine le_antisymm (hle g) fun x hx => ?_
    refine ⟨(MulAut.conjNormal g⁻¹ : MulAut F) x, hle g⁻¹ ⟨x, hx, rfl⟩, ?_⟩
    show (MulAut.conjNormal g * MulAut.conjNormal g⁻¹ : MulAut F) x = x
    rw [← map_mul]; simp
  exact ⟨QuotientGroup.congr _ _ (MulAut.conjNormal g) hmap, fun f => by
    simp [QuotientGroup.congr_mk]
    congr 1⟩

/-- **P. Hall** (Gorenstein Thm 5.4.9 / Aschbacher 23.9) in the form needed for `gss_fsp`: if
`K ≤ F` are normal in `G`, `F/K` is nilpotent and every abelian normal subgroup of `G/K` is cyclic,
then `F'K/K` is abelian.  (For each prime `p`, the Sylow `p`-subgroup of `F/K` is characteristic
in `F/K` and has all characteristic abelian subgroups cyclic, so it is a central product of an
extraspecial group and a cyclic group, or has a cyclic subgroup of index 2 (p = 2); in all cases
its derived subgroup is abelian.) -/
theorem hall_commutator_abelian [Finite G] (K F : Subgroup G) [K.Normal] [F.Normal] (hKF : K ≤ F)
    (hFnil : Group.IsNilpotent (F ⧸ K.subgroupOf F))
    (hcyc : ∀ M : Subgroup G, M.Normal → K ≤ M → ⁅M, M⁆ ≤ K → IsCyclic (M ⧸ K.subgroupOf M)) :
    ⁅⁅F, F⁆ ⊔ K, ⁅F, F⁆ ⊔ K⁆ ≤ K := by
  classical
  haveI : Group.IsNilpotent (F ⧸ K.subgroupOf F) := hFnil
  set π : F →* F ⧸ K.subgroupOf F := QuotientGroup.mk' (K.subgroupOf F) with hπ
  have hπk : ∀ f : F, π f = 1 ↔ (f : G) ∈ K := fun f => by
    rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hDC : DerivedComm (F ⧸ K.subgroupOf F) := by
    refine derivedComm_of_nilpotent fun C hC hab => ?_
    set M : Subgroup G := (C.comap π).map F.subtype with hM
    haveI hMn : M.Normal := by
      refine ⟨fun m hm g => ?_⟩
      obtain ⟨f, hf, rfl⟩ := hm
      obtain ⟨ψ, hψ⟩ := quot_conj_aut K F g
      refine ⟨⟨g * f * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ f.2 g⟩, ?_, rfl⟩
      show π _ ∈ C
      have : π ⟨g * f * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ f.2 g⟩ = ψ (π f) := (hψ f).symm
      rw [this]
      exact (Subgroup.characteristic_iff_map_le.1 hC ψ) ⟨_, hf, rfl⟩
    have hKM : K ≤ M := fun k hk =>
      ⟨⟨k, hKF hk⟩, by show π _ ∈ C; rw [(hπk _).2 hk]; exact C.one_mem, rfl⟩
    have hMM : ⁅M, M⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩
      have := hab _ hf _ hf'
      have h1 : π (f * f' * f⁻¹ * f'⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
        exact this
      exact (hπk _).1 h1
    have hcy := hcyc M hMn hKM hMM
    have hMF : M ≤ F := by rintro _ ⟨f, -, rfl⟩; exact f.2
    have hmemC : ∀ m : M, π (Subgroup.inclusion hMF m) ∈ C := by
      rintro ⟨_, f, hf, rfl⟩
      exact hf
    let φ : M →* C := (π.comp (Subgroup.inclusion hMF)).codRestrict C hmemC
    have hker : K.subgroupOf M ≤ φ.ker := by
      intro m hm
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      show π (Subgroup.inclusion hMF m) = 1
      exact (hπk _).2 (by simpa [Subgroup.mem_subgroupOf] using hm)
    have hsurj : Function.Surjective (QuotientGroup.lift (K.subgroupOf M) φ hker) := by
      intro c
      obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (c : F ⧸ K.subgroupOf F)
      have hfM : (f : G) ∈ M := ⟨f, by show π f ∈ C; rw [hπ, QuotientGroup.mk'_apply, hf]; exact c.2, rfl⟩
      refine ⟨(⟨f, hfM⟩ : M), Subtype.ext ?_⟩
      show π (Subgroup.inclusion hMF ⟨f, hfM⟩) = c
      rw [hπ, QuotientGroup.mk'_apply]
      exact hf
    exact isCyclic_of_surjective _ hsurj
  have hXT : ⁅F, F⁆ ⊔ K ≤ ((commutator (F ⧸ K.subgroupOf F)).comap π).map F.subtype := by
    refine sup_le ?_ ?_
    · rw [Subgroup.commutator_le]
      intro x hx y hy
      have hxy : x * y * x⁻¹ * y⁻¹ ∈ F :=
        Subgroup.commutator_le_left F F (Subgroup.commutator_mem_commutator hx hy)
      refine ⟨⟨x * y * x⁻¹ * y⁻¹, hxy⟩, ?_, rfl⟩
      have h3 := Subgroup.commutator_mem_commutator (Subgroup.mem_top (π ⟨x, hx⟩))
        (Subgroup.mem_top (π ⟨y, hy⟩))
      refine Subgroup.mem_comap.2 ?_
      show π (⟨x, hx⟩ * ⟨y, hy⟩ * ⟨x, hx⟩⁻¹ * ⟨y, hy⟩⁻¹) ∈ _
      simp only [map_mul, map_inv]
      exact h3
    · intro k hk
      exact ⟨⟨k, hKF hk⟩, Subgroup.mem_comap.2 (by rw [(hπk _).2 hk]; exact Subgroup.one_mem _), rfl⟩
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨f, hf, rfl⟩ := hXT hx
  obtain ⟨f', hf', rfl⟩ := hXT hy
  have h1 := hDC _ hf _ hf'
  have h2 : π (f * f' * f⁻¹ * f'⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact h1
  exact (hπk _).1 h2

/-- **Lemma `gss`** (NS12, after Guralnick–Saxl–Shalev): `N` a primitive faithful module for
`Γ = G/C_G(N)`, `F ≥ C_G(N)` normal with `F/C_G(N)` nilpotent (inside `Fit(Γ)`).  If
`[F, y] ⊄ C_G(N)` then `|C_N(y)|^4 ≤ |N|^3` (the `1/4`-fsp).  Uses P. Hall's theorem
(abelian normal subgroups of `Fit(Γ)` cyclic, acting freely ⇒ `Fit(Γ)` metabelian) and
`c([x₁,x₂]) ≥ 2c(x₁) - dim V`. -/
theorem gss_fsp [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hprim : ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ IsDecomp N V)
    (hdim : ¬ (Nat.card N).Prime)
    (F : Subgroup G) [F.Normal] (hF : Subgroup.centralizer (N : Set G) ≤ F)
    (hFnil : Group.IsNilpotent (F ⧸ (Subgroup.centralizer (N : Set G)).subgroupOf F))
    (y : G) (hy : ∃ f ∈ F, ∃ v ∈ N, (f * y * f⁻¹ * y⁻¹) * v ≠ v * (f * y * f⁻¹ * y⁻¹)) :
    FspC N y 2 := by
  classical
  set K : Subgroup G := Subgroup.centralizer (N : Set G) with hK
  haveI hKn : K.Normal := by
    refine ⟨fun k hk g => Subgroup.mem_centralizer_iff.2 fun n hn => ?_⟩
    have := Subgroup.mem_centralizer_iff.1 hk (g⁻¹ * n * g) (by
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹N.Normal› n hn g⁻¹)
    calc n * (g * k * g⁻¹) = g * ((g⁻¹ * n * g) * k) * g⁻¹ := by group
      _ = g * (k * (g⁻¹ * n * g)) * g⁻¹ := by rw [this]
      _ = _ := by group
  have hfree := free_of_abelian_normal N hN hmin hab hprim
  have hcyc : ∀ M : Subgroup G, M.Normal → K ≤ M → ⁅M, M⁆ ≤ K →
      IsCyclic (M ⧸ K.subgroupOf M) := fun M _ hKM hM =>
    cyclic_of_abelian_normal N hN hmin hab hprim M hKM hM
  have hhall := hall_commutator_abelian K F hF hFnil hcyc
  obtain ⟨f, hfF, v0, hv0, hne⟩ := hy
  set g1 : G := f * y * f⁻¹ * y⁻¹ with hg1
  have hg1F : g1 ∈ F := by
    have : g1 = f * (y * f⁻¹ * y⁻¹) := by rw [hg1]; group
    rw [this]
    exact F.mul_mem hfF (Subgroup.Normal.conj_mem inferInstance f⁻¹ (F.inv_mem hfF) y)
  have hg1K : g1 ∉ K := fun h => hne ((Subgroup.mem_centralizer_iff.1 h v0 hv0).symm)
  -- the key inequality
  have h1 := card_fixed_sq_le N y f
  rw [← hg1] at h1
  have hNpos : 0 < Nat.card N := Nat.card_pos
  unfold FspC
  rw [card_fixed_eq]
  have hc1 : ∀ t : G, (∀ v ∈ N, t * v = v * t → v = 1) →
      Nat.card (N ⊓ Subgroup.centralizer {t} : Subgroup G) = 1 := by
    intro t ht
    have : (N ⊓ Subgroup.centralizer {t} : Subgroup G) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      exact Subgroup.mem_bot.2 (ht v hv.1 (Subgroup.mem_centralizer_iff.1 hv.2 t rfl))
    rw [this, Subgroup.card_bot]
  have hnotK : ∀ t : G, ∀ M : Subgroup G, M.Normal → K ≤ M → ⁅M, M⁆ ≤ K → t ∈ M → t ∉ K →
      Nat.card (N ⊓ Subgroup.centralizer {t} : Subgroup G) = 1 := fun t M _ hKM hM ht htK =>
    hc1 t (hfree M hKM hM t ht htK)
  set a := Nat.card (N ⊓ Subgroup.centralizer {y} : Subgroup G) with ha
  set b := Nat.card (N ⊓ Subgroup.centralizer {g1} : Subgroup G) with hb
  set n := Nat.card N with hn
  have hbound : a ^ 2 ≤ n ∨ (a ^ 2 ≤ b * n ∧ b ^ 2 ≤ n) := by
    set π := QuotientGroup.mk' K with hπ
    haveI : (F.map π).Normal := Subgroup.Normal.map ‹F.Normal› π (QuotientGroup.mk'_surjective K)
    by_cases hc : π g1 ∈ Subgroup.centralizer ((F.map π : Subgroup (G ⧸ K)) : Set (G ⧸ K))
    · -- `g1` is central modulo `K`
      left
      set M : Subgroup G := F ⊓ (Subgroup.centralizer ((F.map π : Subgroup (G ⧸ K)) :
        Set (G ⧸ K))).comap π with hM
      haveI : M.Normal := by
        haveI : (Subgroup.centralizer ((F.map π : Subgroup (G ⧸ K)) : Set (G ⧸ K))).Normal :=
          inferInstance
        exact Subgroup.normal_inf_normal _ _
      have hKM : K ≤ M := fun k hk => ⟨hF hk, by
        show π k ∈ (Subgroup.centralizer ((F.map π : Subgroup (G ⧸ K)) : Set (G ⧸ K)))
        rw [show π k = 1 from (QuotientGroup.eq_one_iff k).2 hk]
        exact one_mem _⟩
      have hMM : ⁅M, M⁆ ≤ K := by
        rw [Subgroup.commutator_le]
        intro u hu w hw
        have := Subgroup.mem_centralizer_iff.1 hu.2 (π w) ⟨w, hw.1, rfl⟩
        rw [← QuotientGroup.eq_one_iff, commutatorElement_def]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        simp only [hπ, QuotientGroup.mk'_apply] at this
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
        exact this.symm
      have h1' := hnotK g1 M inferInstance hKM hMM ⟨hg1F, hc⟩ hg1K
      rw [show b = 1 from h1', one_mul] at h1
      exact h1
    · right
      rw [Subgroup.mem_centralizer_iff] at hc
      push Not at hc
      obtain ⟨x, hx, hxne⟩ := hc
      obtain ⟨h, hhF, rfl⟩ := Subgroup.mem_map.1 hx
      have hbd := card_fixed_sq_le N g1 h
      have htF : h * g1 * h⁻¹ * g1⁻¹ ∈ ⁅F, F⁆ := Subgroup.commutator_mem_commutator hhF hg1F
      have htK : h * g1 * h⁻¹ * g1⁻¹ ∉ K := by
        intro hk
        apply hxne
        have := (QuotientGroup.eq_one_iff _).2 hk
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
        simpa [hπ] using this
      haveI : (⁅F, F⁆ ⊔ K).Normal := inferInstance
      have e1 := hnotK (h * g1 * h⁻¹ * g1⁻¹) (⁅F, F⁆ ⊔ K) inferInstance le_sup_right hhall
        (Subgroup.mem_sup_left htF) htK
      rw [show Nat.card (N ⊓ Subgroup.centralizer {h * g1 * h⁻¹ * g1⁻¹} : Subgroup G) = 1 from e1, one_mul] at hbd
      exact ⟨h1, hbd⟩
  have hn1 : 1 ≤ n := hNpos
  norm_num
  rcases hbound with h2 | ⟨h2, h3⟩
  · calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
  · calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ (b * n) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = b ^ 2 * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ h3
      _ = n ^ 3 := by ring

/-- **Structure of `G₀` on a primitive module** (replaces `F*(G₀)` in NS12 "Case 2"): with
`K = C_G(N)`, `Γ = G/K`, suppose `FppHyp y` and every nilpotent normal `F/K` is centralized by
all `y i` modulo `K` (the `[F,Y]=1` case).  Then either `G₀ ≤ K·Z`-type "Case 1"
(`G₀K/K` central in `Γ`) or there are `K ≤ M ⊴ G` and `S` with `S ⊴ M`, `S` not centralizing
`N`, `S K/K` quasisimple and `[S, S^{y i}] ≤ K` for some `i`.  Here the case distinction is
`F* ≰ F` (components of `G₀K/K`); `y i` moves a component by `FppHyp.eq_top_of_le_normal`
applied to the quotient by the kernel of the action on components. -/
theorem module_primitive_layer [Finite G] {r : ℕ} (y : Fin r → G) (hy : FppHyp y)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hnc : ¬ N ≤ Subgroup.center G)
    (hprim : ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ IsDecomp N V)
    (hdim : ¬ (Nat.card N).Prime)
    (hFY : ∀ (F : Subgroup G) [F.Normal], Subgroup.centralizer (N : Set G) ≤ F →
      Group.IsNilpotent (F ⧸ (Subgroup.centralizer (N : Set G)).subgroupOf F) →
      ∀ i, ∀ f ∈ F, ∀ v ∈ N, (f * y i * f⁻¹ * (y i)⁻¹) * v = v * (f * y i * f⁻¹ * (y i)⁻¹)) :
    (∀ g ∈ finG0 G, ∀ h : G, ∀ v ∈ N, (g * h * g⁻¹ * h⁻¹) * v = v * (g * h * g⁻¹ * h⁻¹)) ∨
    ∃ (M S : Subgroup G) (_ : M.Normal), S ≤ M ∧ (S.subgroupOf M).Normal ∧
      (¬ ∀ s ∈ S, ∀ v ∈ N, s * v = v * s) ∧
      KeyThm.IsQuasisimple (S.map (QuotientGroup.mk' (Subgroup.centralizer (N : Set G)))) ∧
      ∃ i, ∀ s ∈ S, ∀ t ∈ S, ∀ v ∈ N,
        (s * (y i * t * (y i)⁻¹) * (s⁻¹ * (y i * t * (y i)⁻¹)⁻¹)) * v =
          v * (s * (y i * t * (y i)⁻¹) * (s⁻¹ * (y i * t * (y i)⁻¹)⁻¹)) := by
  classical
  set K : Subgroup G := Subgroup.centralizer (N : Set G) with hK
  haveI hKn : K.Normal := centralizer_normal' N
  set π : G →* G ⧸ K := QuotientGroup.mk' K with hπdef
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hKmem : ∀ g, g ∈ K ↔ ∀ v ∈ N, v * g = g * v := fun g => Subgroup.mem_centralizer_iff
  have hker : ∀ g, π g = 1 ↔ g ∈ K := fun g => QuotientGroup.eq_one_iff g
  have hy' : FppHyp (fun i => π (y i)) := hy.map π hπ
  have hfit : ∀ i, ∀ f ∈ CFSG.fittingSubgroup (G ⧸ K), π (y i) * f = f * π (y i) := by
    intro i f hf
    obtain ⟨f0, rfl⟩ := hπ f
    haveI : (CFSG.fittingSubgroup (G ⧸ K)).Normal := CFSG.fittingSubgroup_normal
    set F : Subgroup G := (CFSG.fittingSubgroup (G ⧸ K)).comap π with hF
    haveI : F.Normal := Subgroup.Normal.comap inferInstance π
    have hKF : K ≤ F := fun k hk => by
      show π k ∈ CFSG.fittingSubgroup (G ⧸ K)
      rw [(hker k).2 hk]; exact one_mem _
    have hnil : Group.IsNilpotent (F ⧸ K.subgroupOf F) := by
      set φ : F →* G ⧸ K := π.comp F.subtype with hφ
      have hφker : φ.ker = K.subgroupOf F := by
        ext x; simp [hφ, MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]
      have hφrange : φ.range = CFSG.fittingSubgroup (G ⧸ K) := by
        ext x
        constructor
        · rintro ⟨f1, rfl⟩; exact f1.2
        · intro hx
          obtain ⟨g, rfl⟩ := hπ x
          exact ⟨⟨g, hx⟩, rfl⟩
      haveI : Group.IsNilpotent (CFSG.fittingSubgroup (G ⧸ K)) := CFSG.fittingSubgroup_nilpotent
      have e1 : (F ⧸ K.subgroupOf F) ≃* φ.range :=
        (QuotientGroup.quotientMulEquivOfEq hφker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
      have e2 : φ.range ≃* CFSG.fittingSubgroup (G ⧸ K) := MulEquiv.subgroupCongr hφrange
      haveI : Group.IsNilpotent φ.range := Group.nilpotent_of_mulEquiv e2.symm
      exact Group.nilpotent_of_mulEquiv e1.symm
    have h1 := hFY F hKF hnil i f0 hf
    have h2 : f0 * y i * f0⁻¹ * (y i)⁻¹ ∈ K := (hKmem _).2 fun v hv => (h1 v hv).symm
    have h3 := (hker _).2 h2
    simp only [map_mul, map_inv] at h3
    exact (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h3)).symm
  rcases gamma_layer (fun i => π (y i)) hy' hfit with hcen0 | ⟨A, S, hA, hSA, hSn, hq, i, hc⟩
  · left
    intro g hg h v hv
    have hgπ : π g ∈ finG0 (G ⧸ K) := map_finG0_le π hπ ⟨g, hg, rfl⟩
    have hcen := Subgroup.mem_center_iff.1 (hcen0 hgπ) (π h)
    have h1 : π (g * h * g⁻¹ * h⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact hcen.symm
    exact ((hKmem _).1 ((hker _).1 h1) v hv).symm
  · right
    haveI := hA
    refine ⟨A.comap π, S.comap π, Subgroup.Normal.comap hA π, Subgroup.comap_mono hSA, ?_, ?_, ?_,
      i, ?_⟩
    · refine ⟨fun n hn g => ?_⟩
      have key := hSn.conj_mem ⟨π n.1, n.2⟩ (show _ ∈ S.subgroupOf A from hn) ⟨π g.1, g.2⟩
      show π (g.1 * n.1 * g.1⁻¹) ∈ S
      rw [map_mul, map_mul, map_inv]
      exact key
    · intro H
      have hne : ∃ x : S, x ≠ 1 := by
        haveI := hq.2.toNontrivial
        obtain ⟨a, ha⟩ := exists_ne (1 : S ⧸ Subgroup.center S)
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        exact ⟨x, fun hx => ha (by rw [hx]; rfl)⟩
      obtain ⟨x, hx⟩ := hne
      obtain ⟨s, hs⟩ := hπ x.1
      have hsS : s ∈ S.comap π := by
        show π s ∈ S
        rw [hs]; exact x.2
      have hsK : s ∈ K := (hKmem s).2 fun v hv => (H s hsS v hv).symm
      exact hx (Subtype.ext (by rw [← hs]; exact (hker s).2 hsK))
    · rw [Subgroup.map_comap_eq_self_of_surjective hπ]
      exact hq
    · intro s hs t ht v hv
      have hst := hc (π s) hs (π t) ht
      have h1 : π (s * (y i * t * (y i)⁻¹) * (s⁻¹ * (y i * t * (y i)⁻¹)⁻¹)) = 1 := by
        simp only [map_mul, map_inv]
        rw [hst]; group
      exact ((hKmem _).1 ((hker _).1 h1) v hv).symm


/-- `FspC` is invariant under conjugating `y` by an element of `G`, for `N` normal. -/
theorem FspC.conj [Finite G] {N : Subgroup G} [N.Normal] {y : G} {R : ℕ} (g : G)
    (h : FspC N (g * y * g⁻¹) R) : FspC N y R := by
  unfold FspC at *
  have : Nat.card {n : N // (n : G) * (g * y * g⁻¹) = (g * y * g⁻¹) * (n : G)} =
      Nat.card {n : N // (n : G) * y = y * (n : G)} := by
    refine Nat.card_congr
      ⟨fun n => ⟨⟨g⁻¹ * n.1 * g, by simpa using Subgroup.Normal.conj_mem ‹N.Normal› _ n.1.2 g⁻¹⟩, ?_⟩,
        fun n => ⟨⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› _ n.1.2 g⟩, ?_⟩, ?_, ?_⟩
    · have := n.2
      simp only
      calc g⁻¹ * (n.1 : G) * g * y = g⁻¹ * ((n.1 : G) * (g * y * g⁻¹)) * g := by group
        _ = g⁻¹ * ((g * y * g⁻¹) * (n.1 : G)) * g := by rw [this]
        _ = _ := by group
    · have := n.2
      simp only
      calc g * (n.1 : G) * g⁻¹ * (g * y * g⁻¹) = g * ((n.1 : G) * y) * g⁻¹ := by group
        _ = g * (y * (n.1 : G)) * g⁻¹ := by rw [this]
        _ = _ := by group
    · intro n; apply Subtype.ext; apply Subtype.ext; simp; group
    · intro n; apply Subtype.ext; apply Subtype.ext; simp; group
  rwa [this] at h

/-- Case 1 of the primitive module argument: if `[G₀, G]` centralizes `N` then `⟨Y⟩` has no
non-trivial fixed vector in `N`. -/
theorem primitive_case1 [Finite G] {r : ℕ} (y : Fin r → G) (hy : FppHyp y)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hnc : ¬ N ≤ Subgroup.center G)
    (h1 : ∀ g ∈ finG0 G, ∀ h : G, ∀ v ∈ N, (g * h * g⁻¹ * h⁻¹) * v = v * (g * h * g⁻¹ * h⁻¹)) :
    ∀ v ∈ N, (∀ i, y i * v = v * y i) → v = 1 := by
  classical
  set D : Subgroup G := N ⊓ Subgroup.centralizer (Set.range y) with hD
  have hDmem : ∀ v, v ∈ D ↔ v ∈ N ∧ ∀ i, y i * v = v * y i := by
    intro v
    simp only [hD, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  have hG0 : ∀ g ∈ finG0 G, ∀ v ∈ D, g * v * g⁻¹ ∈ D := by
    intro g hg v hv
    obtain ⟨hvN, hvy⟩ := (hDmem v).1 hv
    have hw : g * v * g⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹N.Normal› _ hvN g
    refine (hDmem _).2 ⟨hw, fun i => ?_⟩
    have hc := h1 g hg (y i) _ hw
    obtain ⟨c', hc'⟩ : ∃ c', c' = y i * g * (y i)⁻¹ * g⁻¹ := ⟨_, rfl⟩
    have e : c' = (g * y i * g⁻¹ * (y i)⁻¹)⁻¹ := by rw [hc']; group
    have hc2 : c' * (g * v * g⁻¹) = (g * v * g⁻¹) * c' := by
      rw [e]
      generalize g * y i * g⁻¹ * (y i)⁻¹ = c at hc
      calc c⁻¹ * (g * v * g⁻¹) = c⁻¹ * ((g * v * g⁻¹) * c) * c⁻¹ := by group
        _ = c⁻¹ * (c * (g * v * g⁻¹)) * c⁻¹ := by rw [hc]
        _ = _ := by group
    have e1 : y i * (g * v * g⁻¹) * (y i)⁻¹ =
        c' * (g * ((y i) * v * (y i)⁻¹) * g⁻¹) * c'⁻¹ := by rw [hc']; group
    have e2 : (y i) * v * (y i)⁻¹ = v := by rw [hvy i]; group
    rw [e2] at e1
    have e3 : c' * (g * v * g⁻¹) * c'⁻¹ = g * v * g⁻¹ := by rw [hc2]; group
    rw [e3] at e1
    rw [mul_inv_eq_iff_eq_mul] at e1
    exact e1
  let St : Subgroup G :=
    { carrier := {g | ∀ v ∈ D, g * v * g⁻¹ ∈ D ∧ g⁻¹ * v * g ∈ D}
      mul_mem' := fun {a b} ha hb v hv => by
        refine ⟨?_, ?_⟩
        · have := (ha _ (hb v hv).1).1; simpa [mul_assoc] using this
        · have := (hb _ (ha v hv).2).2; simpa [mul_assoc] using this
      one_mem' := fun v hv => by simpa using hv
      inv_mem' := fun {a} ha v hv => by simpa using (ha v hv).symm }
  have hnorm : D.Normal := by
    have hle : (⊤ : Subgroup G) ≤ St := by
      rw [← hy.2, sup_le_iff]
      refine ⟨fun g hg v hv => ⟨hG0 g hg v hv, ?_⟩, ?_⟩
      · simpa using hG0 g⁻¹ (inv_mem hg) v hv
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩ v hv
        obtain ⟨a, b⟩ := (hDmem v).1 hv
        have h1 : y i * v * (y i)⁻¹ = v := by rw [b i]; group
        have h2 : (y i)⁻¹ * v * y i = v := by
          calc (y i)⁻¹ * v * y i = (y i)⁻¹ * (v * y i) := by group
            _ = (y i)⁻¹ * (y i * v) := by rw [← b i]
            _ = v := by group
        exact ⟨by rw [h1]; exact hv, by rw [h2]; exact hv⟩
    exact ⟨fun v hv g => (hle (Subgroup.mem_top g) v hv).1⟩
  intro v hv hvy
  have hvD : v ∈ D := (hDmem v).2 ⟨hv, hvy⟩
  rcases hmin D hnorm inf_le_left with h | h
  · rw [h] at hvD; exact Subgroup.mem_bot.1 hvD
  · exfalso
    apply hnc
    have hNy : ∀ i, y i ∈ Subgroup.centralizer (N : Set G) := fun i =>
      Subgroup.mem_centralizer_iff.2 fun n hn => by
        have : n ∈ D := h ▸ hn
        exact ((hDmem n).1 this).2 i |>.symm
    haveI := centralizer_normal' N
    have htop := hy.eq_top_of_le_normal _ hNy
    intro n hn
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ Subgroup.centralizer (N : Set G) := htop ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.1 this n hn).symm

/-- **Primitive abelian chief factors of dimension `≥ 2`** (NS12 Prop `epsilon-prop`, first
half, with Lemmas `gss`, `comm`, Clifford). -/
theorem module_primitive_fsp (hB : NikolovSegal.BoundedGenSimple.{u}) (hδ : KeyThm.QuasisimpleCommWidth.{u}) (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G), FppHyp y →
      ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) → ⁅N, N⁆ = ⊥ →
      ¬ N ≤ Subgroup.center G → (∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ IsDecomp N V) →
      ¬ (Nat.card N).Prime → ∃ i, FspC N (y i) R := by
  classical
  obtain ⟨L, hL⟩ := comm_lemma hB hδ
  refine ⟨r + L + 2, by omega, ?_⟩
  intro G _ _ y hy N _ hN hmin hab hnc hprim hdim
  have hR : ∀ {y' : G} {R : ℕ}, FspC N y' R → R ≤ r + L + 2 → 1 ≤ R → FspC N y' (r + L + 2) :=
    fun h h1 h2 => h.mono h1 h2
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exfalso
      have := hy.eq_top_of_le_normal (⊥ : Subgroup G) (fun i => i.elim0)
      apply hN
      rw [eq_bot_iff]
      intro n _
      have : n ∈ (⊥ : Subgroup G) := this ▸ Subgroup.mem_top n
      exact this
    · exact h
  set K : Subgroup G := Subgroup.centralizer (N : Set G) with hK
  haveI hKn : K.Normal := centralizer_normal' N
  by_cases hex : ∃ (F : Subgroup G) (_ : F.Normal), K ≤ F ∧
      Group.IsNilpotent (F ⧸ K.subgroupOf F) ∧ ∃ i, ∃ f ∈ F, ∃ v ∈ N,
        (f * y i * f⁻¹ * (y i)⁻¹) * v ≠ v * (f * y i * f⁻¹ * (y i)⁻¹)
  · obtain ⟨F, hFn, hKF, hnil, i, f, hf, v, hv, hne⟩ := hex
    exact ⟨i, hR (gss_fsp N hN hmin hab hprim hdim F hKF hnil (y i) ⟨f, hf, v, hv, hne⟩)
      (by omega) (by omega)⟩
  · push Not at hex
    have hFY : ∀ (F : Subgroup G) [F.Normal], K ≤ F →
        Group.IsNilpotent (F ⧸ K.subgroupOf F) →
        ∀ i, ∀ f ∈ F, ∀ v ∈ N,
          (f * y i * f⁻¹ * (y i)⁻¹) * v = v * (f * y i * f⁻¹ * (y i)⁻¹) := by
      intro F hF hKF hnil i f hf v hv
      by_contra hne
      exact absurd (hex F hF hKF hnil i f hf v hv) hne
    rcases module_primitive_layer y hy N hN hmin hab hnc hprim hdim hFY with h1 | h2
    · refine (fsp_of_no_common_fixed N y hr (primitive_case1 y hy N hN hmin hnc h1)).imp
        fun i hi => hR hi (by omega) hr
    · obtain ⟨M, S, hM, hSM, hSn, hSN, hq, i, hc⟩ := h2
      set Q := G ⧸ K
      have hSq : ∀ s ∈ S.map (QuotientGroup.mk' K), ∀ t ∈ S.map (QuotientGroup.mk' K),
          s * (QuotientGroup.mk' K (y i) * t * (QuotientGroup.mk' K (y i))⁻¹) =
            (QuotientGroup.mk' K (y i) * t * (QuotientGroup.mk' K (y i))⁻¹) * s := by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        have hmem : s * (y i * t * (y i)⁻¹) * (s⁻¹ * (y i * t * (y i)⁻¹)⁻¹) ∈ K :=
          Subgroup.mem_centralizer_iff.2 fun v hv => (hc s hs t ht v hv).symm
        have h1 : QuotientGroup.mk' K (s * (y i * t * (y i)⁻¹) * (s⁻¹ * (y i * t * (y i)⁻¹)⁻¹)) = 1 :=
          (QuotientGroup.eq_one_iff _).2 hmem
        simp only [map_mul, map_inv] at h1 ⊢
        have h2 := eq_inv_of_mul_eq_one_left h1
        simpa using h2
      obtain ⟨g, hgS, hgc⟩ := hL Q (S.map (QuotientGroup.mk' K)) hq
        (QuotientGroup.mk' K (y i)) hSq
      choose g' hg'S hg'mk using fun j => Subgroup.mem_map.1 (hgS j)
      set gg : Fin (L + 1) → G := fun j => if h : j.val < L then g' ⟨j.val, h⟩ else 1 with hgg
      have hggS : ∀ j, gg j ∈ S := fun j => by
        simp only [hgg]; split_ifs with h
        · exact hg'S _
        · exact S.one_mem
      have hfix : ∀ v ∈ N, (∀ j, (gg j * y i * (gg j)⁻¹) * v = v * (gg j * y i * (gg j)⁻¹)) →
          v = 1 := by
        intro v hv hz
        refine clifford_fixed_zero N hN hmin hab hprim M S hSM hSn hSN v hv ?_
        intro s hs
        set C := Subgroup.centralizer ({v} : Set G) with hC
        have hcl : Subgroup.closure (Set.range fun j => g j * QuotientGroup.mk' K (y i) * (g j)⁻¹) ≤
            C.map (QuotientGroup.mk' K) := by
          rw [Subgroup.closure_le]
          rintro _ ⟨j, rfl⟩
          refine ⟨gg ⟨j.val, by omega⟩ * y i * (gg ⟨j.val, by omega⟩)⁻¹, ?_, ?_⟩
          · refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
            rw [Set.mem_singleton_iff.1 hh]; exact (hz _).symm
          · simp only [hgg, j.2, dif_pos, map_mul, map_inv]
            rw [hg'mk]
        have hs' := hcl (hgc (Subgroup.mem_map_of_mem _ hs))
        obtain ⟨c, hcC, hcs⟩ := hs'
        have hk : c⁻¹ * s ∈ K := (QuotientGroup.eq (a := c) (b := s)).1 hcs
        have hkv : v * (c⁻¹ * s) = (c⁻¹ * s) * v := Subgroup.mem_centralizer_iff.1 hk v hv
        have hcv : v * c = c * v := Subgroup.mem_centralizer_iff.1 hcC v rfl
        have e : s = c * (c⁻¹ * s) := by group
        calc s * v = c * (c⁻¹ * s) * v := by rw [← e]
          _ = c * (v * (c⁻¹ * s)) := by rw [mul_assoc, ← hkv]
          _ = (c * v) * (c⁻¹ * s) := by rw [mul_assoc]
          _ = (v * c) * (c⁻¹ * s) := by rw [hcv]
          _ = v * s := by group
      obtain ⟨j, hj⟩ := fsp_of_no_common_fixed N (fun j => gg j * y i * (gg j)⁻¹) (by omega)
        (fun v hv hc => hfix v hv fun j => hc j)
      exact ⟨i, hR (FspC.conj (gg j) hj) (by omega) (by omega)⟩

end NikolovSegal.RelComm
