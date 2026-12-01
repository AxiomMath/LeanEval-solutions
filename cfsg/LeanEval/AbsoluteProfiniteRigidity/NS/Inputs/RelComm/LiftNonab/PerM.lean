module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.UnionBound
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Subdirect
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Blocks
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.BlockModel
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.PerMStruct
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.PerMType3
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.ProdBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The bound `v(M; y) ≤ e^{-ε/2} |N|` (NS07 §5, Lemmas `v(M,y)`, `subdirect`)

For a maximal subgroup `M` supplementing `N` and `y` moving `≥ ε · #blocks` blocks for every
`G`-invariant block system, `#{a ∈ N | yᵃ ∈ M} ≤ |N| · [G:M]^{-ε/2}` (`0 < ε ≤ 1/2`).
Product type (type 1): `card_conj_mem_eq` + `card_fix_mul_card_comm_le` with `β = id`,
`B i = M ∩ T i`.  Other types (2, 3): Scott's lemma gives a `G`-invariant block system on which
`D = M ∩ N` is a product of diagonals; type 2 by the same lemma on the blocks, type 3 (one block,
`D = Δ` diagonal, `n ≥ 3`) by the crude bound `|C_N(g)| ≤ |A|^p`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- **Product type** per-`M` bound: with `β = id`. -/
theorem exists_block_bound_prod {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ}
    {T : Fin n → Subgroup G} (hS : NonabSetup N T) (M : Subgroup G) (hM : IsCoatom M)
    (hMN : M ⊔ N = ⊤) (hprod : IsProdType N T M) :
    ∃ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b ∧ Function.Surjective β ∧ BlockInvariant T β ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ y : G, ε * b ≤ movedBlocks T β y →
        haveI := hS.normal
        (Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} : ℝ) ≤
          Nat.card N * (M.index : ℝ) ^ (-(ε / 2)) := by
  classical
  haveI := hS.normal
  have h3 := hS.three_le
  refine ⟨n, id, by omega, Function.surjective_id, hS.blockInvariant_id, fun ε hε hε2 y hy => ?_⟩
  have hidx1 : (1 : ℝ) ≤ M.index := by
    exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  by_cases hex : ∃ a : N, ((a : G))⁻¹ * y * (a : G) ∈ M
  swap
  · push Not at hex
    have : Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun a => hex a.1 a.2⟩
    rw [this, Nat.cast_zero]
    positivity
  obtain ⟨b0, hb0⟩ := hex
  set y' : G := (b0 : G)⁻¹ * y * b0 with hy'
  have hy'M : y' ∈ M := hb0
  have hcard := card_conj_mem_eq N M y b0 hb0
  rw [card_cent_conj N y b0] at hcard
  have hmov : movedBlocks T (id : Fin n → Fin n) y =
      Nat.card {i : Fin n // (T i).map (MulAut.conj y').toMonoidHom ≠ T i} := by
    unfold movedBlocks
    refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun c => ?_)
      (Equiv.subtypeEquivRight fun i => (hS.moved_conj_iff b0.2 y i).symm))
    constructor
    · rintro ⟨i, j, rfl, hj, hne⟩ h
      exact hne (hS.t_injective (hj.symm.trans h))
    · intro h
      obtain ⟨j, hj⟩ := hS.perm y c
      exact ⟨c, j, rfl, hj, fun hjc => h (by rw [hj]; exact congrArg T hjc)⟩
  have hbd := hS.prod_bound M hMN hprod y' hy'M
  rw [← hmov] at hbd
  rw [hcard]
  refine hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hidx1 ?_)
    (Nat.cast_nonneg _))
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply neg_le_neg
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- **Non-product types** (2 and 3, `D` a product of diagonals over a `G`-invariant block system)
per-`M` bound, for the block system `β` of Scott's lemma
(`b = 1` blocks is replaced by `β = id`). -/
theorem exists_block_bound_diag {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ}
    {T : Fin n → Subgroup G} (hS : NonabSetup N T) (M : Subgroup G) (hM : IsCoatom M)
    (hMN : M ⊔ N = ⊤) (hprod : ¬ IsProdType N T M) :
    ∃ (b : ℕ) (β : Fin n → Fin b), 2 ≤ b ∧ Function.Surjective β ∧ BlockInvariant T β ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ y : G, ε * b ≤ movedBlocks T β y →
        haveI := hS.normal
        (Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} : ℝ) ≤
          Nat.card N * (M.index : ℝ) ^ (-(ε / 2)) := by
  haveI := hS.normal
  rcases exists_diag_structure hS M hM hMN hprod with
    ⟨b, β, m, k, hb2, hsurj, hinv, hm, hk, hsup, hDk, hk0, hkm⟩ | ⟨hD, hinj⟩
  · refine ⟨b, β, hb2, hsurj, hinv, fun ε hε hε2 y hy => ?_⟩
    set D : Subgroup G := M ⊓ N with hDdef
    have hNm : Nat.card N = m ^ b := by
      rw [card_eq_prod_blockSub hS hsurj]; simp [hm]
    have hidx : (M.index : ℝ) * (k : ℝ) ^ b = (m : ℝ) ^ b := by
      have := index_mul_card_inf N M hMN
      rw [hDk, hNm] at this
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le hkpos hkmR
    by_cases hex : ∃ a0 : N, ((a0 : G))⁻¹ * y * (a0 : G) ∈ M
    swap
    · have : Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} = 0 := by
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun ⟨a, ha⟩ => hex ⟨a, ha⟩⟩
      rw [this, Nat.cast_zero]
      positivity
    obtain ⟨a0, ha0⟩ := hex
    set y' : G := ((a0 : G))⁻¹ * y * (a0 : G) with hy'
    rw [card_conj_mem_eq' N M y a0 ha0]
    obtain ⟨σ, hσ1, hσ2⟩ := exists_blockPerm hS hsurj hinv y'
    have hmv : movedBlocks T β y' = movedBlocks T β y := movedBlocks_conj_of_mem hS β a0.2 y
    -- the model
    have hA : ∀ s, ∀ x ∈ blockSub T β (σ s), y'⁻¹ * x * y' ∈ blockSub T β s := by
      intro s x hx
      rw [← hσ1 s] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      have e : y'⁻¹ * ((MulAut.conj y').toMonoidHom u) * y' = u := by
        show y'⁻¹ * (y' * u * y'⁻¹) * y' = u
        group
      rw [e]; exact hu
    have hy'M : y' ∈ M := ha0
    have hB : ∀ s, ∀ x ∈ D ⊓ blockSub T β (σ s), y'⁻¹ * x * y' ∈ D ⊓ blockSub T β s := by
      intro s x hx
      refine ⟨⟨?_, ?_⟩, hA s x hx.2⟩
      · exact M.mul_mem (M.mul_mem (M.inv_mem hy'M) hx.1.1) hy'M
      · have := Subgroup.Normal.conj_mem inferInstance x hx.1.2 y'⁻¹
        simpa using this
    have key := card_comm_mul_card_commutators_le (fun c => blockSub T β c)
      (fun c => D ⊓ blockSub T β c) N D (fun c => inf_le_right) (fun s t h => blockSub_comm hS β h)
      (iSup_blockSub hS hsurj) (card_eq_prod_blockSub hS hsurj) hsup σ y' hA k hk hB
    set Q := Quotient (Equiv.Perm.SameCycle.setoid σ) with hQ
    set q := Nat.card Q with hq
    have hqb : q ≤ b := by
      have := Nat.card_le_card_of_surjective (fun c : Fin b => (Quotient.mk _ c : Q))
        (Quotient.mk_surjective)
      simpa using this
    set r := b - q with hr
    have hZ : Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M} =
        Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ D} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
      constructor
      · rintro ⟨⟨n, hn⟩, hz⟩
        refine ⟨⟨n, hn⟩, hz, ?_⟩
        have h := Subgroup.Normal.conj_mem inferInstance (n : G) n.2 y'⁻¹
        have h2 := N.mul_mem (N.inv_mem n.2) h
        have e : z = ((n : G))⁻¹ * (y'⁻¹ * (n : G) * y'⁻¹⁻¹) := by rw [hn]; group
        rw [e]; exact h2
      · rintro ⟨hn, hz⟩
        exact ⟨hn, hz.1⟩
    rw [hZ]
    have hfp : (∏ᶠ c : Q, Nat.card (blockSub T β c.out)) = m ^ q := by
      haveI : Fintype Q := Fintype.ofFinite Q
      rw [finprod_eq_prod_of_fintype]
      simp [hm, hq, Nat.card_eq_fintype_card]
    rw [hfp] at key
    simp only [Fintype.card_fin] at key
    have hmr : (movedBlocks T β y : ℝ) ≤ 2 * r := by
      have := card_moved_le_two_mul σ
      rw [hσ2, hmv] at this
      exact_mod_cast this
    have hbε : (b : ℝ) * (ε / 2) ≤ r := by nlinarith
    have hnat : Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
        Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ D} ≤
        m ^ q * k ^ r := key
    have hnatR : ((Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
        Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ D} : ℕ) : ℝ) ≤
        (m : ℝ) ^ q * (k : ℝ) ^ r := by exact_mod_cast hnat
    set w : ℝ := (m : ℝ) / k with hw
    have hw1 : 1 ≤ w := by rw [hw, le_div_iff₀ hkpos]; linarith
    have he : (M.index : ℝ) = w ^ b := by
      rw [hw, div_pow, eq_div_iff (by positivity)]; exact hidx
    have h1 : (M.index : ℝ) ^ (ε / 2) ≤ w ^ r := by
      rw [he, ← Real.rpow_natCast w b, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast w r]
      exact Real.rpow_le_rpow_of_exponent_le hw1 hbε
    have hepos : (0 : ℝ) < M.index := by
      have : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      exact_mod_cast this
    have h2 : (w ^ r)⁻¹ ≤ (M.index : ℝ) ^ (-(ε / 2)) := by
      rw [Real.rpow_neg hepos.le]
      exact inv_anti₀ (by positivity) h1
    have h3 : (m : ℝ) ^ q * (k : ℝ) ^ r = (m : ℝ) ^ b * (w ^ r)⁻¹ := by
      have hb' : b = q + r := by omega
      rw [hb', hw, pow_add, div_pow]
      field_simp
    rw [hNm]
    push_cast
    calc _ ≤ (m : ℝ) ^ q * (k : ℝ) ^ r := by push_cast at hnatR; exact hnatR
      _ = (m : ℝ) ^ b * (w ^ r)⁻¹ := h3
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · refine ⟨n, id, by have := hS.three_le; omega, Function.surjective_id, hS.blockInvariant_id,
      fun ε hε hε2 => block_bound_type3 hS M hM hMN hD hinj ε hε hε2⟩

end NikolovSegal.RelComm
