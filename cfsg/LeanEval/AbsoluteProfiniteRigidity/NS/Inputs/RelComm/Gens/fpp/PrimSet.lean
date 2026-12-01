module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.BlockStab
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Structure
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.ProdFixed
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.OnanScott
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Diag

/-! # `fppThm`: primitive `G`-sets (NS12 §2.1.2, "Primitive `G`-sets")

Leaves (all sorried; see `Plan.lean`):

* `card_le_mul_moved_of_no_common_fixed` (Remark (v), sets),
* `regular_fixed_le` (Case 1: regular minimal normal subgroup),
* `onanScott_lite` (O'Nan–Scott for a non-regular non-abelian minimal normal subgroup),
* `diag_fixed_le`, `prod_fixed_le` (fixed-point counts),
* `diag_fpp` (diagonal case incl. the commutator trick),
* `primSet_fpp_faithful`, `primSet_fpp` (the assembled statement). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- Remark (v) for `G`-sets: if no point is fixed by all `y i`, some `y i` moves a `1/r`
proportion of the points. -/
theorem card_le_mul_moved_of_no_common_fixed {G : Type u} [Group G] {Ω : Type u} [MulAction G Ω]
    [Finite Ω] {r : ℕ} (y : Fin r → G) (h : ∀ ω : Ω, ∃ i, y i • ω ≠ ω) [Nonempty Ω] :
    ∃ i, Nat.card Ω ≤ r * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  classical
  haveI := Fintype.ofFinite Ω
  by_contra hcon
  push Not at hcon
  have hr : 0 < r := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    obtain ⟨i, _⟩ := h ω
    exact i.pos
  set M : Fin r → Finset Ω := fun i => Finset.univ.filter fun ω => y i • ω ≠ ω with hM
  have hMc : ∀ i, Nat.card {ω : Ω // y i • ω ≠ ω} = (M i).card := by
    intro i; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hn : Nat.card Ω = Fintype.card Ω := Nat.card_eq_fintype_card
  have hlt : ∀ i, r * (M i).card < Fintype.card Ω := fun i => by
    have := hcon i; rwa [hMc, hn] at this
  have hsum : ∑ i, (M i).card ≤ Fintype.card Ω - 1 := by
    have h1 : r * ∑ i, (M i).card ≤ r * (Fintype.card Ω - 1) := by
      rw [Finset.mul_sum]
      calc ∑ i, r * (M i).card ≤ ∑ _i : Fin r, (Fintype.card Ω - 1) :=
            Finset.sum_le_sum fun i _ => by have := hlt i; omega
        _ = r * (Fintype.card Ω - 1) := by simp
    exact Nat.le_of_mul_le_mul_left h1 hr
  have hU : (Finset.univ.biUnion M).card < Fintype.card Ω := by
    have := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin r))) (t := M)
    have hpos : 0 < Fintype.card Ω := Fintype.card_pos
    omega
  obtain ⟨ω, hω⟩ : ∃ ω : Ω, ω ∉ Finset.univ.biUnion M := by
    by_contra hh
    push Not at hh
    have : Finset.univ.biUnion M = Finset.univ := Finset.eq_univ_iff_forall.2 hh
    rw [this, Finset.card_univ] at hU
    exact lt_irrefl _ hU
  obtain ⟨i, hi⟩ := h ω
  exact hω (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hM, hi]⟩)

/-- Case 1 of NS12 (regular normal subgroup): if `N ⊴ G` is regular on `Ω`, `y` fixes `α` and
does not centralize `N`, then `y` fixes at most half of the points
(`Fix(y) ↔ C_N(y)`, a proper subgroup of `N`). -/
theorem regular_fixed_le {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    (N : Subgroup G) [N.Normal] [MulAction.IsPretransitive N Ω]
    (hreg : ∀ ω : Ω, N ⊓ MulAction.stabilizer G ω = ⊥) (α : Ω) (y : G) (hy : y • α = α)
    (hyN : ¬ ∀ x ∈ N, x * y = y * x) :
    2 * Nat.card {ω : Ω // y • ω = ω} ≤ Nat.card Ω := by
  classical
  have hinj : Function.Injective (fun n : N => (n : G) • α) := by
    intro a b hab
    have h1 : ((a : G)⁻¹ * b) • α = α := by
      simp only at hab
      rw [mul_smul, ← hab, inv_smul_smul]
    have hmem : (a : G)⁻¹ * b ∈ N ⊓ MulAction.stabilizer G α :=
      ⟨N.mul_mem (N.inv_mem a.2) b.2, h1⟩
    rw [hreg α] at hmem
    have : (a : G)⁻¹ * b = 1 := hmem
    exact Subtype.ext (inv_mul_eq_one.1 this)
  have hsurj : Function.Surjective (fun n : N => (n : G) • α) := by
    intro ω
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N α ω
    exact ⟨n, hn⟩
  let e : N ≃ Ω := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hcard : Nat.card Ω = Nat.card N := (Nat.card_congr e).symm
  let C : Subgroup N := (Subgroup.centralizer {y}).comap N.subtype
  have hC : ∀ n : N, n ∈ C ↔ y * (n : G) = (n : G) * y := by
    intro n
    simp only [C, Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
  have hyα : y⁻¹ • α = α := by rw [inv_smul_eq_iff]; exact hy.symm
  have hfix : Nat.card C = Nat.card {ω : Ω // y • ω = ω} := by
    refine Nat.card_congr (Equiv.subtypeEquiv e fun n => ?_)
    show n ∈ C ↔ y • ((n : G) • α) = (n : G) • α
    rw [hC, ← mul_smul]
    constructor
    · intro h; rw [h, mul_smul, hy]
    · intro h
      have hc : (n : G)⁻¹ * y * n * y⁻¹ ∈ N := by
        have := (inferInstance : N.Normal).conj_mem _ n.2 y
        have h2 := N.mul_mem (N.inv_mem n.2) (show y * (n : G) * y⁻¹ ∈ N from this)
        simpa [mul_assoc] using h2
      have hs : (n : G)⁻¹ * y * n * y⁻¹ ∈ MulAction.stabilizer G α := by
        show ((n : G)⁻¹ * y * n * y⁻¹) • α = α
        rw [mul_smul, hyα, mul_assoc ((n : G)⁻¹), mul_smul, h, inv_smul_smul]
      have h1 : (n : G)⁻¹ * y * n * y⁻¹ ∈ N ⊓ MulAction.stabilizer G α := ⟨hc, hs⟩
      rw [hreg α] at h1
      have h3 : (n : G)⁻¹ * y * n * y⁻¹ = 1 := h1
      have h4 : (n : G)⁻¹ * y * n = y := by
        have := mul_inv_eq_one.1 h3; exact this
      calc y * (n : G) = (n : G) * ((n : G)⁻¹ * y * n) := by group
        _ = (n : G) * y := by rw [h4]
  have hne : C ≠ ⊤ := by
    intro htop
    apply hyN
    intro x hx
    have : (⟨x, hx⟩ : N) ∈ C := htop ▸ Subgroup.mem_top _
    exact ((hC _).1 this).symm
  have hidx : C.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.1 h)
  have hidx0 : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hmul := C.card_mul_index
  have h2 : 2 ≤ C.index := by omega
  rw [hcard, ← hfix, ← hmul]
  nlinarith

/-- **O'Nan–Scott, non-regular non-abelian socle (Dixon–Mortimer Thm 4.6A, as used in NS12).**
`G` primitive and faithful on `Ω`, `N = T₁ × ⋯ × T_m` a minimal normal subgroup, `m ≥ 2`, with
non-trivial point stabilizer `H = N_α`.  Then either `H` is a full diagonal subgroup of `N`, or
there is a `G`-invariant partition of the factors into `d ≥ 2` blocks such that
`H = ∏_c (H ∩ N_c)` with each `H ∩ N_c` a proper subgroup of the block product `N_c`. -/
theorem onanScott_lite {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] [MulAction.IsPreprimitive G Ω] (N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (m : ℕ) (hm : 2 ≤ m) (T : Fin m → Subgroup G)
    (hT : ∀ i, T i ≤ N) (hsimp : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (α : Ω) (hH : N ⊓ MulAction.stabilizer G α ≠ ⊥) :
    (∀ i, (N ⊓ MulAction.stabilizer G α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i)) ∨
    ∃ (d : ℕ) (β : Fin m → Fin d), 2 ≤ d ∧ Function.Surjective β ∧ BlockInvariant T β ∧
      N ⊓ MulAction.stabilizer G α = ⨆ c, (N ⊓ MulAction.stabilizer G α) ⊓ blockGrp T β c ∧
      ∀ c, (N ⊓ MulAction.stabilizer G α) ⊓ blockGrp T β c < blockGrp T β c := by
  have hfaith : ∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1 := fun g hg =>
    FaithfulSMul.eq_of_smul_eq_smul (α := Ω) (fun ω => by rw [hg ω, one_smul])
  haveI : Nontrivial Ω := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hH (eq_bot_iff.2 fun g _ => (Subgroup.mem_bot.2 (hfaith g fun ω => Subsingleton.elim _ _)))
  have hK : IsCoatom (MulAction.stabilizer G α) :=
    MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) (X := Ω) α
  have hNK : ¬ N ≤ MulAction.stabilizer G α := by
    intro hle
    apply hH
    rw [eq_bot_iff]
    intro n hn
    refine Subgroup.mem_bot.2 (hfaith n fun ω => ?_)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G α ω
    have h1 : g⁻¹ * n * g ∈ N := by
      simpa using Subgroup.Normal.conj_mem inferInstance n hn.1 g⁻¹
    have h2 := hle h1
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul] at h2
    calc n • g • α = g • (g⁻¹ • n • g • α) := by rw [smul_inv_smul]
      _ = g • α := by rw [h2]
  exact onanScott_group ⟨hT, hcomm, hsup, hcard⟩ hK hNK hmin hnab hsimp hconj hm hH

/-- Product case counting (NS12 Subcase 2.2): `Ω ≅ ∏_c N_c/H_c`, an element `y` moving some
block fixes at most `|Ω|/5` points (`≤ k^{q} ≤ k^{d-1}`, `k = |N_c : H_c| ≥ 5`). -/
theorem prod_fixed_le {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] (N : Subgroup G) [N.Normal] [MulAction.IsPretransitive N Ω]
    (m : ℕ) (T : Fin m → Subgroup G)
    (hT : ∀ i, T i ≤ N) (hsimp : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (α : Ω) (d : ℕ) (β : Fin m → Fin d) (hd : 2 ≤ d) (hβ : Function.Surjective β)
    (hβi : BlockInvariant T β)
    (hHprod : N ⊓ MulAction.stabilizer G α = ⨆ c, (N ⊓ MulAction.stabilizer G α) ⊓ blockGrp T β c)
    (hHlt : ∀ c, (N ⊓ MulAction.stabilizer G α) ⊓ blockGrp T β c < blockGrp T β c)
    (y : G) (hy : 1 ≤ movedBlocks T β y) :
    5 * Nat.card {ω : Ω // y • ω = ω} ≤ Nat.card Ω :=
  prod_fixed_le_aux N m T hT hsimp hnab hcomm hsup hcard hconj α d β hβi hHprod hHlt y hy

/-- Diagonal case counting (NS12 Subcase 2.1, first part): `Ω = T^{*}∖T^{(m)}`; if `y` moves at
least three factors `T i` it fixes at most `|Ω|/|T| ≤ |Ω|/5` points. -/
theorem diag_fixed_le {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] (N : Subgroup G) [N.Normal] [MulAction.IsPretransitive N Ω]
    (m : ℕ) (T : Fin m → Subgroup G)
    (hT : ∀ i, T i ≤ N) (hsimp : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (α : Ω)
    (hdiag : ∀ i, (N ⊓ MulAction.stabilizer G α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i))
    (y : G) (hy : 3 ≤ Nat.card {i : Fin m // (T i).map (MulAut.conj y).toMonoidHom ≠ T i}) :
    5 * Nat.card {ω : Ω // y • ω = ω} ≤ Nat.card Ω := by
  exact diag_fixed_le_aux ⟨hT, hnab, hcomm, hsup, hcard, hconj⟩ hsimp α (fun i => (hdiag i).2) y hy

/-- Diagonal type: some `y i` has the `2/5`-fpp (NS12 Subcase 2.1, transposition trick with
`[y₁, g]` for `m ≥ 3`, and `[y₁, a]`, `a ∈ S₁`, for `m = 2`). -/
theorem diag_fpp {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] [MulAction.IsPretransitive G Ω] (N : Subgroup G) [N.Normal]
    [MulAction.IsPretransitive N Ω]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (m : ℕ) (hm : 2 ≤ m) (T : Fin m → Subgroup G)
    (hT : ∀ i, T i ≤ N) (hsimp : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (α : Ω)
    (hdiag : ∀ i, (N ⊓ MulAction.stabilizer G α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ MulAction.stabilizer G α) = Nat.card (T i))
    {r : ℕ} (y : Fin r → G) (hmove : ∃ i j, (T j).map (MulAut.conj (y i)).toMonoidHom ≠ T j) :
    ∃ i, Nat.card Ω ≤ 3 * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  exact diag_fpp_aux ⟨hT, hnab, hcomm, hsup, hcard, hconj⟩ hsimp hmin hm α hdiag y hmove

/-- Moved and fixed points partition `Ω`. -/
theorem card_moved_add_fixed {G : Type u} [Group G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    (y : G) : Nat.card {ω : Ω // y • ω ≠ ω} + Nat.card {ω : Ω // y • ω = ω} = Nat.card Ω := by
  classical
  have := Nat.card_congr (Equiv.sumCompl (fun ω : Ω => y • ω = ω))
  rw [Nat.card_sum] at this
  have h2 : Nat.card {ω : Ω // ¬ y • ω = ω} = Nat.card {ω : Ω // y • ω ≠ ω} := rfl
  omega

/-- The core of the faithful case: a common fixed point exists. -/
theorem primSet_core {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] [MulAction.IsPreprimitive G Ω] (h3 : 3 ≤ Nat.card Ω) {r : ℕ}
    (y : Fin r → G) (hy : FppHyp y) (α : Ω) (hα : ∀ i, y i • α = α) :
    ∃ i, Nat.card Ω ≤ 3 * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  classical
  have hfaith : ∀ g : G, (∀ ω : Ω, g • ω = ω) → g = 1 := fun g h =>
    eq_of_smul_eq_smul (α := Ω) (fun ω => by rw [h, one_smul])
  haveI : Nontrivial Ω := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  haveI := normal_finG0 (G := G)
  have hG0tr : ∀ ω : Ω, ∃ a ∈ finG0 G, a • α = ω := by
    intro ω
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G α ω
    have hg : g ∈ finG0 G ⊔ Subgroup.closure (Set.range y) := hy.2 ▸ Subgroup.mem_top g
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨a, ha, s, hs, rfl⟩ := hg
    refine ⟨a, ha, ?_⟩
    have hcl : Subgroup.closure (Set.range y) ≤ MulAction.stabilizer G α :=
      (Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hα i)
    have : s • α = α := hcl hs
    rw [mul_smul, this]
  have hG0ne : finG0 G ≠ ⊥ := by
    intro h
    have hsub : ∀ ω : Ω, ω = α := fun ω => by
      obtain ⟨a, ha, rfl⟩ := hG0tr ω
      rw [h] at ha
      rw [Subgroup.mem_bot.1 ha, one_smul]
    obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
    exact hab ((hsub a).trans (hsub b).symm)
  obtain ⟨N, ⟨hNn, hNG0, hNne⟩, hNmin⟩ : ∃ N : Subgroup G,
      (N.Normal ∧ N ≤ finG0 G ∧ N ≠ ⊥) ∧
      ∀ M : Subgroup G, (M.Normal ∧ M ≤ finG0 G ∧ M ≠ ⊥) → ¬ M < N := by
    obtain ⟨N, hN, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Subgroup G))
      {M : Subgroup G | M.Normal ∧ M ≤ finG0 G ∧ M ≠ ⊥} ⟨finG0 G, normal_finG0, le_rfl, hG0ne⟩
    exact ⟨N, hN, hmin⟩
  haveI := hNn
  have hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
    intro M hM hMN
    by_cases hb : M = ⊥
    · exact Or.inl hb
    · right
      by_contra hne
      exact hNmin M ⟨hM, hMN.trans hNG0, hb⟩ (lt_of_le_of_ne hMN hne)
  haveI : MulAction.IsPretransitive N Ω := by
    apply MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := G) (N := N)
    intro hfix
    apply hNne
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply hfaith
    intro ω
    have : ω ∈ MulAction.fixedPoints N Ω := hfix ▸ Set.mem_univ ω
    exact this ⟨n, hn⟩
  have hNtr : ∀ ω : Ω, ∃ n ∈ N, n • α = ω := fun ω => by
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N α ω
    exact ⟨n, n.2, hn⟩
  have hmov := fun i => card_moved_add_fixed (Ω := Ω) (y i)
  by_cases hreg : N ⊓ MulAction.stabilizer G α = ⊥
  · have hreg' : ∀ ω : Ω, N ⊓ MulAction.stabilizer G ω = ⊥ := by
      intro ω
      obtain ⟨n, hn, rfl⟩ := hNtr ω
      rw [eq_bot_iff]
      rintro x ⟨hxN, hxs⟩
      have h1 : (n⁻¹ * x * n) ∈ N ⊓ MulAction.stabilizer G α := by
        refine ⟨N.mul_mem (N.mul_mem (N.inv_mem hn) hxN) hn, ?_⟩
        show (n⁻¹ * x * n) • α = α
        have : x • (n • α) = n • α := hxs
        rw [mul_smul, mul_smul, this, inv_smul_smul]
      rw [hreg] at h1
      have h2 : n⁻¹ * x * n = 1 := h1
      have h4 : x = 1 := by
        have h5 : x = n * (n⁻¹ * x * n) * n⁻¹ := by group
        rw [h5, h2]; group
      rw [h4]; exact Subgroup.one_mem _
    obtain ⟨i, hi⟩ : ∃ i, ¬ ∀ x ∈ N, x * y i = y i * x := by
      by_contra hcon
      push Not at hcon
      have hy1 : ∀ i, y i ∈ (⊥ : Subgroup G) := by
        intro i
        rw [Subgroup.mem_bot]
        apply hfaith
        intro ω
        obtain ⟨n, hn, rfl⟩ := hNtr ω
        rw [← mul_smul, ← hcon i n hn, mul_smul, hα]
      have hbt := hy.eq_top_of_le_normal ⊥ hy1
      obtain ⟨a, b, hab⟩ := exists_pair_ne Ω
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G α a
      obtain ⟨g', rfl⟩ := MulAction.exists_smul_eq G α b
      have e1 : g = 1 := Subgroup.mem_bot.1 (hbt ▸ Subgroup.mem_top g)
      have e2 : g' = 1 := Subgroup.mem_bot.1 (hbt ▸ Subgroup.mem_top g')
      exact hab (by rw [e1, e2])
    have := regular_fixed_le N hreg' α (y i) (hα i) hi
    have := hmov i
    exact ⟨i, by omega⟩
  · have hnab : ¬ IsMulCommutative N := by
      intro hc
      apply hreg
      rw [eq_bot_iff]
      rintro x ⟨hxN, hxs⟩
      rw [Subgroup.mem_bot]
      apply hfaith
      intro ω
      obtain ⟨n, hn, rfl⟩ := hNtr ω
      have : x * n = n * x := congrArg Subtype.val (isMulCommutative_iff.1 hc (⟨x, hxN⟩ : N) ⟨n, hn⟩)
      rw [← mul_smul, this, mul_smul, (hxs : x • α = α)]
    obtain ⟨m, T, hT, hsimp, hnabT, hcomm, hsup, hcard, hconj, -⟩ :=
      exists_simple_factors N hNne hmin hnab
    have hm : 2 ≤ m := two_le_factors N hNne hmin hNG0 hnab T hsimp hsup
    rcases onanScott_lite N hmin m hm T hT hsimp hnabT hcomm hsup hcard hconj α hreg with
      hdiag | ⟨d, β, hd, hβ, hβi, hHprod, hHlt⟩
    · have hinj := factors_injective T hnabT hcomm
      have hid : BlockInvariant T (id : Fin m → Fin m) := by
        intro x i i' j j' hi hj hj'
        have : i = i' := hi
        subst this
        exact hinj (hj.symm.trans hj')
      obtain ⟨i, hi⟩ := exists_not_mem_blockStab hy N hmin T hT hnabT hcomm hsup hconj id hm
        Function.surjective_id hid
      have hmove : ∃ i j, (T j).map (MulAut.conj (y i)).toMonoidHom ≠ T j := by
        by_contra hno
        push Not at hno
        exact hi fun i' => ⟨i', hno i i', rfl⟩
      obtain ⟨i, hi⟩ := diag_fpp N hmin m hm T hT hsimp hnabT hcomm hsup hcard hconj α hdiag y hmove
      exact ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := exists_not_mem_blockStab hy N hmin T hT hnabT hcomm hsup hconj β hd hβ hβi
      have hmv := one_le_movedBlocks_of_not_mem (factors_injective T hnabT hcomm) hconj hi
      have := prod_fixed_le N m T hT hsimp hnabT hcomm hsup hcard hconj α d β hd hβ hβi hHprod
        hHlt (y i) hmv
      have := hmov i
      exact ⟨i, by omega⟩

/-- **Primitive `G`-sets, faithful case** (NS12 Prop `epsilon-prop`, second half). -/
theorem primSet_fpp_faithful (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G) (Ω : Type u) [MulAction G Ω] [Finite Ω]
      [FaithfulSMul G Ω] [MulAction.IsPreprimitive G Ω], 3 ≤ Nat.card Ω → FppHyp y →
      ∃ i, Nat.card Ω ≤ R * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  refine ⟨max r 3, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro G _ _ y Ω _ _ _ _ h3 hy
  classical
  haveI : Nonempty Ω := Finite.card_pos_iff.1 (by omega)
  by_cases hfix : ∃ α : Ω, ∀ i, y i • α = α
  · obtain ⟨α, hα⟩ := hfix
    obtain ⟨i, hi⟩ := primSet_core h3 y hy α hα
    exact ⟨i, hi.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩
  · push Not at hfix
    obtain ⟨i, hi⟩ := card_le_mul_moved_of_no_common_fixed y (fun ω => by simpa using hfix ω)
    exact ⟨i, hi.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

/-- **Primitive `G`-sets** (NS12 Prop `epsilon-prop`, second half); not nec. faithful. -/
theorem primSet_fpp (r : ℕ) : ∃ R : ℕ, 1 ≤ R ∧
    ∀ (G : Type u) [Group G] [Finite G] (y : Fin r → G) (Ω : Type u) [MulAction G Ω] [Finite Ω]
      [MulAction.IsPreprimitive G Ω], 3 ≤ Nat.card Ω → FppHyp y →
      ∃ i, Nat.card Ω ≤ R * Nat.card {ω : Ω // y i • ω ≠ ω} := by
  obtain ⟨R, hR, hRQ⟩ := primSet_fpp_faithful.{u} r
  refine ⟨R, hR, ?_⟩
  intro G _ _ y Ω _ _ _ h3 hy
  let f : G →* (MulAction.toPermHom G Ω).range := (MulAction.toPermHom G Ω).rangeRestrict
  have hf : Function.Surjective f := (MulAction.toPermHom G Ω).rangeRestrict_surjective
  let φ : G → (MulAction.toPermHom G Ω).range := f
  let e : Ω →ₑ[φ] Ω := { toFun := id, map_smul' := fun _ _ => rfl }
  haveI : MulAction.IsPreprimitive (MulAction.toPermHom G Ω).range Ω :=
    MulAction.IsPreprimitive.of_surjective (f := e) Function.surjective_id
  obtain ⟨i, hi⟩ := hRQ _ (fun i => f (y i)) Ω h3 (hy.map f hf)
  exact ⟨i, hi⟩

end NikolovSegal.RelComm
