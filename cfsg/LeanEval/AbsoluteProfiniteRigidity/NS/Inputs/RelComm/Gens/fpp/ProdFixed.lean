module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Structure
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.NoncommPiCoprod
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab

/-! # Helpers for `prod_fixed_le` (NS12 Subcase 2.2)

* a perfect group has no proper subgroup of index `< 5`;
* elements of `A ⊔ L` for elementwise commuting `A, L`;
* disjointness of products of disjoint sets of factors of an internal direct product. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- A perfect finite group has no proper subgroup of index `< 5`. -/
theorem five_le_index_of_perfect {M : Type u} [Group M] [Finite M]
    (hM : commutator M = ⊤) (Q : Subgroup M) (hQ : Q ≠ ⊤) : 5 ≤ Q.index := by
  by_contra hlt
  push Not at hlt
  have hfin : Finite (M ⧸ Q) := inferInstance
  have hcard : Nat.card (M ⧸ Q) ≤ 4 := by
    have : Q.index = Nat.card (M ⧸ Q) := rfl
    omega
  have hsolv := Equiv.Perm.isSolvable (α := M ⧸ Q) hcard
  obtain ⟨n, hn⟩ := hsolv.1
  let f : M →* Equiv.Perm (M ⧸ Q) := MulAction.toPermHom M (M ⧸ Q)
  have hder : ∀ k, derivedSeries M k = ⊤ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [derivedSeries_succ, ih]
      rw [← commutator_def] at *
      simpa [commutator_def] using hM
  have h1 := map_derivedSeries_le_derivedSeries f n
  rw [hn, hder n] at h1
  apply hQ
  rw [eq_top_iff]
  intro g _
  have hg : f g = 1 := by
    have : f g ∈ (⊥ : Subgroup (Equiv.Perm (M ⧸ Q))) :=
      h1 ⟨g, Subgroup.mem_top g, rfl⟩
    simpa using this
  have h2 : g • ((1 : M) : M ⧸ Q) = ((1 : M) : M ⧸ Q) := by
    have := Equiv.Perm.ext_iff.1 hg ((1 : M) : M ⧸ Q)
    simpa [f] using this
  have h3 : ((g * 1 : M) : M ⧸ Q) = ((1 : M) : M ⧸ Q) := h2
  rw [QuotientGroup.eq] at h3
  simpa using h3

/-- Elements of `A ⊔ L` for elementwise commuting subgroups are products. -/
theorem mem_sup_exists_mul {G : Type u} [Group G] (A L : Subgroup G)
    (h : ∀ a ∈ A, ∀ l ∈ L, a * l = l * a) {x : G} (hx : x ∈ A ⊔ L) :
    ∃ a ∈ A, ∃ l ∈ L, x = a * l := by
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction (p := fun x _ => ∃ a ∈ A, ∃ l ∈ L, x = a * l) ?_ ?_ ?_ ?_ hx
  · rintro x (hx | hx)
    · exact ⟨x, hx, 1, one_mem _, (mul_one _).symm⟩
    · exact ⟨1, one_mem _, x, hx, (one_mul _).symm⟩
  · exact ⟨1, one_mem _, 1, one_mem _, (mul_one _).symm⟩
  · rintro _ _ _ _ ⟨a, ha, l, hl, rfl⟩ ⟨a', ha', l', hl', rfl⟩
    refine ⟨a * a', mul_mem ha ha', l * l', mul_mem hl hl', ?_⟩
    calc a * l * (a' * l') = a * (l * a') * l' := by group
      _ = a * (a' * l) * l' := by rw [← h a' ha' l hl]
      _ = _ := by group
  · rintro _ _ ⟨a, ha, l, hl, rfl⟩
    refine ⟨a⁻¹, inv_mem ha, l⁻¹, inv_mem hl, ?_⟩
    have := h a ha l hl
    calc (a * l)⁻¹ = l⁻¹ * a⁻¹ := mul_inv_rev _ _
      _ = a⁻¹ * l⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, this]


theorem commutator_map_subtype {G : Type u} [Group G] (P : Subgroup G) :
    (commutator P).map P.subtype = ⁅P, P⁆ := by
  unfold commutator
  rw [Subgroup.map_commutator]
  have : (⊤ : Subgroup P).map P.subtype = P := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [this]

theorem commutator_eq_top_of_le {G : Type u} [Group G] (P : Subgroup G) (h : P ≤ ⁅P, P⁆) :
    commutator P = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : G) ∈ (commutator P).map P.subtype := by
    rw [commutator_map_subtype]; exact h x.2
  obtain ⟨z, hz, hzx⟩ := hx
  have : z = x := Subtype.ext hzx
  rwa [this] at hz

theorem le_commutator_of_simple {G : Type u} [Group G] (T : Subgroup G) [IsSimpleGroup T]
    (hnab : ¬ IsMulCommutative T) : T ≤ ⁅T, T⁆ := by
  have h : commutator T = ⊤ := by
    rcases (inferInstance : (commutator T).Normal).eq_bot_or_eq_top with h | h
    · exfalso
      apply hnab
      refine ⟨⟨fun a b => ?_⟩⟩
      have : a * b * a⁻¹ * b⁻¹ ∈ commutator T :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [h] at this
      have h1 : a * b * a⁻¹ * b⁻¹ = 1 := by simpa using this
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [h1, one_mul]
    · exact h
  intro x hx
  have : (⟨x, hx⟩ : T) ∈ commutator T := by rw [h]; trivial
  have h2 : x ∈ (commutator T).map T.subtype := ⟨_, this, rfl⟩
  rwa [commutator_map_subtype] at h2

section Family

variable {G : Type u} [Group G] [Finite G] {m : ℕ} (T : Fin m → Subgroup G)

/-- Disjoint index sets give disjoint products of the factors of an internal direct product. -/
theorem iSup_inf_iSup_eq_bot (N : Subgroup G)
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (p q : Fin m → Prop) (hpq : ∀ i, p i → ¬ q i) :
    (⨆ (i) (_ : p i), T i) ⊓ (⨆ (i) (_ : q i), T i) = ⊥ := by
  classical
  have hc : Pairwise fun i j : Fin m => ∀ x y : G, x ∈ T i → y ∈ T j → Commute x y :=
    fun i j hij x y hx hy => hcomm i j hij x hx y hy
  let Φ := Subgroup.noncommPiCoprod (H := T) hc
  have hrange : Φ.range = N := by rw [← hsup]; exact Subgroup.noncommPiCoprod_range
  have hinj : Function.Injective Φ := by
    have hsurj : Function.Surjective Φ.rangeRestrict := Φ.rangeRestrict_surjective
    have hcd : Nat.card Φ.range = Nat.card (∀ i, T i) := by
      rw [hrange, hcard, Nat.card_pi]
    have hb := hsurj.bijective_of_nat_card_le (by rw [hcd])
    intro a b hab
    apply hb.1
    exact Subtype.ext hab
  have hle : ∀ r : Fin m → Prop, (⨆ (i) (_ : r i), T i) ≤
      (Subgroup.pi {i | ¬ r i} (fun _ => (⊥ : Subgroup _))).map Φ := by
    intro r
    refine iSup_le fun i => iSup_le fun hi x hx => ?_
    refine ⟨Pi.mulSingle i ⟨x, hx⟩, ?_, Subgroup.noncommPiCoprod_mulSingle i ⟨x, hx⟩⟩
    intro j hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [Pi.mulSingle_eq_of_ne hji]
  rw [eq_bot_iff]
  rintro x ⟨hxp, hxq⟩
  obtain ⟨a, ha, rfl⟩ := hle p hxp
  obtain ⟨b, hb, hba⟩ := hle q hxq
  have hab : b = a := hinj hba
  subst hab
  have : b = 1 := by
    funext i
    by_cases hi : p i
    · exact hb i (hpq i hi)
    · exact ha i hi
  subst this
  simp

end Family


section Action

variable {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]

/-- Every point is moved by some element of `P`, if `N` is transitive, `P` is normalized by `N`
and `P` moves the base point. -/
theorem exists_mem_smul_ne (N P : Subgroup G) [MulAction.IsPretransitive N Ω]
    (hNP : ∀ n ∈ N, ∀ x, n * x * n⁻¹ ∈ P ↔ x ∈ P) (α : Ω) (p0 : G) (hp0 : p0 ∈ P)
    (hp0α : p0 • α ≠ α) (ω : Ω) : ∃ p ∈ P, p • ω ≠ ω := by
  obtain ⟨n, rfl⟩ := MulAction.exists_smul_eq N α ω
  refine ⟨(n : G) * p0 * (n : G)⁻¹, (hNP n n.2 p0).2 hp0, fun h => hp0α ?_⟩
  have h' : (n : G) • (p0 • α) = (n : G) • α := by
    have h2 : ((n : G) * p0 * (n : G)⁻¹) • ((n : G) • α) = (n : G) • α := h
    rwa [mul_smul, mul_smul, inv_smul_smul] at h2
  exact MulAction.injective (n : G) h'

/-- Product case counting: abstract form of NS12 Subcase 2.2. -/
theorem fixed_le_of_decomp (N P K : Subgroup G) [MulAction.IsPretransitive N Ω]
    (hPN : P ≤ N) (hKN : K ≤ N) (hPK : P ⊓ K = ⊥)
    (hcomm : ∀ a ∈ P, ∀ l ∈ K, a * l = l * a)
    (hNP : ∀ n ∈ N, ∀ x, n * x * n⁻¹ ∈ P ↔ x ∈ P)
    (hNK : ∀ n ∈ N, ∀ x, n * x * n⁻¹ ∈ K ↔ x ∈ K)
    (α : Ω)
    (hdec : N ⊓ MulAction.stabilizer G α ≤ ((N ⊓ MulAction.stabilizer G α) ⊓ P) ⊔ K)
    (p0 : G) (hp0 : p0 ∈ P) (hp0α : p0 • α ≠ α) (hperf : P ≤ ⁅P, P⁆)
    (y : G) (hyK : ∀ p ∈ P, y * p * y⁻¹ ∈ K) :
    5 * Nat.card {ω : Ω // y • ω = ω} ≤ Nat.card Ω := by
  classical
  haveI : Fintype Ω := Fintype.ofFinite Ω
  -- key step
  have key : ∀ ω : Ω, y • ω = ω → ∀ p ∈ P, y • (p • ω) = p • ω → p • ω = ω := by
    intro ω hω p hp hpω
    obtain ⟨n, rfl⟩ := MulAction.exists_smul_eq N α ω
    have hyinv : y⁻¹ • ((n : N) • α) = (n : N) • α := by
      rw [inv_smul_eq_iff]; exact hω.symm
    have hg : (p⁻¹ * (y * p * y⁻¹)) • ((n : N) • α) = (n : N) • α := by
      have : (y * p * y⁻¹) • ((n : N) • α) = p • ((n : N) • α) := by
        rw [mul_smul, mul_smul, hyinv]; exact hpω
      rw [mul_smul, this, ← mul_smul]; simp
    have hgN : p⁻¹ * (y * p * y⁻¹) ∈ N :=
      mul_mem (inv_mem (hPN hp)) (hKN (hyK p hp))
    have hg' : (n : G)⁻¹ * (p⁻¹ * (y * p * y⁻¹)) * (n : G) ∈ N ⊓ MulAction.stabilizer G α := by
      refine Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem n.2) hgN) n.2, ?_⟩
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul]
      have : (p⁻¹ * (y * p * y⁻¹)) • ((n : G) • α) = (n : G) • α := hg
      rw [this]; simp
    obtain ⟨h1, hh1, k, hk, hdk⟩ := mem_sup_exists_mul _ _
      (fun a ha l hl => hcomm a (Subgroup.mem_inf.1 ha).2 l hl) (hdec hg')
    set s1 : G := (n : G) * h1 * (n : G)⁻¹ with hs1
    set k2 : G := (n : G) * k * (n : G)⁻¹ with hk2
    have hs1P : s1 ∈ P := (hNP n n.2 h1).2 (Subgroup.mem_inf.1 hh1).2
    have hk2K : k2 ∈ K := (hNK n n.2 k).2 hk
    have hgeq : p⁻¹ * (y * p * y⁻¹) = s1 * k2 := by
      have : p⁻¹ * (y * p * y⁻¹) =
          (n : G) * ((n : G)⁻¹ * (p⁻¹ * (y * p * y⁻¹)) * (n : G)) * (n : G)⁻¹ := by group
      rw [this, hdk, hs1, hk2]; group
    have hs1ω : s1 • ((n : N) • α) = (n : N) • α := by
      have : h1 • α = α := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hh1).1).2
      show ((n : G) * h1 * (n : G)⁻¹) • ((n : G) • α) = (n : G) • α
      rw [mul_smul, mul_smul, inv_smul_smul, this]
    have hmem : s1⁻¹ * p⁻¹ ∈ P ⊓ K := by
      refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem hs1P) (inv_mem hp), ?_⟩
      have : s1⁻¹ * p⁻¹ = k2 * (y * p * y⁻¹)⁻¹ := by
        have h2 : s1⁻¹ * (p⁻¹ * (y * p * y⁻¹)) = k2 := by
          rw [hgeq]; group
        calc s1⁻¹ * p⁻¹ = (s1⁻¹ * (p⁻¹ * (y * p * y⁻¹))) * (y * p * y⁻¹)⁻¹ := by group
          _ = _ := by rw [h2]
      rw [this]
      exact mul_mem hk2K (inv_mem (hyK p hp))
    rw [hPK, Subgroup.mem_bot] at hmem
    have hps : p = s1⁻¹ := by
      have : p⁻¹ = s1 := by
        have := congrArg (s1 * ·) hmem; simpa using this
      rw [← this]; simp
    rw [hps, inv_smul_eq_iff]; exact hs1ω.symm
  -- orbits of `P` have at least 5 points
  have horb : ∀ ω : Ω, 5 ≤ Nat.card (MulAction.orbit P ω) := by
    intro ω
    haveI : Finite P := inferInstance
    have hperf' : commutator P = ⊤ := commutator_eq_top_of_le P hperf
    obtain ⟨q, hq, hqω⟩ := exists_mem_smul_ne N P hNP α p0 hp0 hp0α ω
    have hne : MulAction.stabilizer P ω ≠ ⊤ := by
      intro h
      have : (⟨q, hq⟩ : P) ∈ MulAction.stabilizer P ω := by rw [h]; trivial
      exact hqω this
    have := five_le_index_of_perfect hperf' _ hne
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer P ω)]
    exact this
  set Q := MulAction.orbitRel.Quotient P Ω
  haveI : Fintype Q := Fintype.ofFinite Q
  have hcardΩ : 5 * Nat.card Q ≤ Nat.card Ω := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits P Ω)]
    haveI : ∀ q : Q, Finite (MulAction.orbit P q.out) := fun _ => inferInstance
    rw [Nat.card_sigma]
    calc 5 * Nat.card Q = ∑ _q : Q, 5 := by simp [Nat.card_eq_fintype_card, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun q _ => horb _
  have hinj : Function.Injective
      (fun ω : {ω : Ω // y • ω = ω} => (Quotient.mk (MulAction.orbitRel P Ω) ω.1 : Q)) := by
    intro a b hab
    have hab' : MulAction.orbitRel P Ω a.1 b.1 := Quotient.exact hab
    rw [MulAction.orbitRel_apply] at hab'
    obtain ⟨⟨p, hp⟩, hpb⟩ := hab'
    have hpb' : p • b.1 = a.1 := hpb
    have hfix : y • (p • b.1) = p • b.1 := by rw [hpb']; exact a.2
    have := key b.1 b.2 p hp hfix
    exact Subtype.ext (by rw [← hpb', this])
  calc 5 * Nat.card {ω : Ω // y • ω = ω} ≤ 5 * Nat.card Q :=
        Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hinj)
    _ ≤ _ := hcardΩ

end Action


section Prod

variable {G : Type u} [Group G] [Finite G] {Ω : Type u} [MulAction G Ω] [Finite Ω]

/-- Product case counting (NS12 Subcase 2.2), unfolded form of `prod_fixed_le`. -/
theorem prod_fixed_le_aux (N : Subgroup G) [N.Normal] [MulAction.IsPretransitive N Ω]
    (m : ℕ) (T : Fin m → Subgroup G)
    (hT : ∀ i, T i ≤ N) (hsimp : ∀ i, IsSimpleGroup (T i)) (hnab : ∀ i, ¬ IsMulCommutative (T i))
    (hcomm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a)
    (hsup : (⨆ i, T i) = N) (hcard : Nat.card N = ∏ i, Nat.card (T i))
    (hconj : ∀ (x : G) (i : Fin m), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j)
    (α : Ω) (d : ℕ) (β : Fin m → Fin d)
    (hβi : BlockInvariant T β)
    (hHprod : N ⊓ MulAction.stabilizer G α =
      ⨆ c, (N ⊓ MulAction.stabilizer G α) ⊓ ⨆ (i) (_ : β i = c), T i)
    (hHlt : ∀ c, (N ⊓ MulAction.stabilizer G α) ⊓ (⨆ (i) (_ : β i = c), T i) <
      ⨆ (i) (_ : β i = c), T i)
    (y : G) (hy : 1 ≤ movedBlocks T β y) :
    5 * Nat.card {ω : Ω // y • ω = ω} ≤ Nat.card Ω := by
  classical
  -- a moved block
  obtain ⟨c0, i0, j0, hi0, hj0, hj0c⟩ : ∃ (c0 : Fin d) (i0 j0 : Fin m), β i0 = c0 ∧
      (T i0).map (MulAut.conj y).toMonoidHom = T j0 ∧ β j0 ≠ c0 := by
    by_contra hcon
    push Not at hcon
    have h0 : movedBlocks T β y = 0 := by
      unfold movedBlocks
      haveI : IsEmpty {c : Fin d // ∃ i j, β i = c ∧
          (T i).map (MulAut.conj y).toMonoidHom = T j ∧ β j ≠ c} :=
        ⟨fun ⟨c, i, j, h1, h2, h3⟩ => h3 (hcon c i j h1 h2)⟩
      exact Nat.card_of_isEmpty
    omega
  set P : Subgroup G := ⨆ (i) (_ : β i = c0), T i with hP
  set K : Subgroup G := ⨆ (i) (_ : β i ≠ c0), T i with hK
  have hTN : ∀ i, N ≤ nz (T i) := by
    intro i
    rw [← hsup]
    refine iSup_le fun j x hx => ?_
    by_cases hji : j = i
    · subst hji; exact Subgroup.le_normalizer hx
    · refine mem_normalizer_of_conj (S := T j) (fun a ha h hh => ?_) hx
      rw [hcomm j i hji a ha h hh]; simpa using hh
  have hnzP : N ≤ nz P := le_normalizer_iSup _ N
    (fun i => le_normalizer_iSup _ N (fun _ => hTN i))
  have hnzK : N ≤ nz K := le_normalizer_iSup _ N
    (fun i => le_normalizer_iSup _ N (fun _ => hTN i))
  have hNP : ∀ n ∈ N, ∀ x, n * x * n⁻¹ ∈ P ↔ x ∈ P :=
    fun n hn x => (Subgroup.mem_normalizer_iff.1 (hnzP hn) x).symm
  have hNK : ∀ n ∈ N, ∀ x, n * x * n⁻¹ ∈ K ↔ x ∈ K :=
    fun n hn x => (Subgroup.mem_normalizer_iff.1 (hnzK hn) x).symm
  have hPN : P ≤ N := iSup_le fun i => iSup_le fun _ => hT i
  have hKN : K ≤ N := iSup_le fun i => iSup_le fun _ => hT i
  have hPK : P ⊓ K = ⊥ :=
    iSup_inf_iSup_eq_bot T N hcomm hsup hcard (fun i => β i = c0) (fun i => β i ≠ c0)
      (fun i h h' => h' h)
  have hPKc : ∀ a ∈ P, ∀ l ∈ K, a * l = l * a := by
    have h1 : P ≤ Subgroup.centralizer (K : Set G) := by
      refine iSup_le fun i => iSup_le fun hi a ha => ?_
      rw [Subgroup.mem_centralizer_iff]
      intro l hl
      have : ∀ l ∈ K, a * l = l * a := by
        refine comm_iSup_right (fun j => ⨆ (_ : β j ≠ c0), T j) a (fun j => ?_)
        refine comm_iSup_right (fun _ : β j ≠ c0 => T j) a (fun hj b hb => ?_)
        exact hcomm i j (fun h => hj (h ▸ hi)) a ha b hb
      exact (this l hl).symm
    intro a ha l hl
    exact ((Subgroup.mem_centralizer_iff.1 (h1 ha)) l hl).symm
  have hdec : N ⊓ MulAction.stabilizer G α ≤ ((N ⊓ MulAction.stabilizer G α) ⊓ P) ⊔ K := by
    refine hHprod.le.trans (iSup_le fun c => ?_)
    by_cases hc : c = c0
    · rw [hc]; exact le_sup_left
    · refine inf_le_right.trans (le_sup_of_le_right ?_)
      refine iSup_le fun i => iSup_le fun hi => ?_
      exact le_iSup_of_le i (le_iSup_of_le (hi ▸ hc) le_rfl)
  obtain ⟨p0, hp0, hp0H⟩ := SetLike.exists_of_lt (hHlt c0)
  have hp0α : p0 • α ≠ α := by
    intro h
    exact hp0H (Subgroup.mem_inf.2
      ⟨Subgroup.mem_inf.2 ⟨hPN hp0, h⟩, hp0⟩)
  have hperf : P ≤ ⁅P, P⁆ := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    haveI := hsimp i
    have hTP : T i ≤ P := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    exact (le_commutator_of_simple (T i) (hnab i)).trans (Subgroup.commutator_mono hTP hTP)
  have hyK : ∀ p ∈ P, y * p * y⁻¹ ∈ K := by
    have : P ≤ K.comap (MulAut.conj y).toMonoidHom := by
      refine iSup_le fun i => iSup_le fun hi x hx => ?_
      obtain ⟨j, hj⟩ := hconj y i
      have hjc : β j ≠ c0 := by
        have := hβi y i i0 j j0 (hi.trans hi0.symm) hj hj0
        rw [this]; exact hj0c
      have hxj : (MulAut.conj y).toMonoidHom x ∈ T j := hj ▸ Subgroup.mem_map_of_mem _ hx
      have hTK : T j ≤ K := le_iSup_of_le j (le_iSup_of_le hjc le_rfl)
      exact hTK hxj
    intro p hp
    simpa [MulAut.conj_apply] using this hp
  exact fixed_le_of_decomp N P K hPN hKN hPK hPKc hNP hNK α hdec p0 hp0 hp0α hperf y hyK

end Prod

end NikolovSegal.RelComm
