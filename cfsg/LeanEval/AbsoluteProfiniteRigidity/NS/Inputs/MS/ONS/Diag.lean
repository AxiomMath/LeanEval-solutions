module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Gen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.ONS.Transitive

/-!
# O'Nan–Scott-lite: regular and diagonal non-abelian socles
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open Equiv


/-- An internal direct product of commuting subgroups, with all factors isomorphic to `S`, is
isomorphic to `Fin m → S`; the coordinate `i` of the image vanishes only on `∏_{j ≠ i} T j`. -/
theorem exists_mulEquiv_pi {G : Type*} [Group G] [Finite G] {N : Subgroup G} {m : ℕ}
    {T : Fin m → Subgroup G} {S : Type*} [Group S]
    (comm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) (sup : (⨆ i, T i) = N)
    (card : Nat.card N = ∏ i, Nat.card (T i)) (f : ∀ i, T i ≃* S) :
    ∃ π : N ≃* (Fin m → S), ∀ (x : N) (i : Fin m), π x i = 1 →
      (x : G) ∈ ⨆ (j : Fin m) (_ : j ≠ i), T j := by
  classical
  have hc : Pairwise fun i j : Fin m => ∀ x y : G, x ∈ T i → y ∈ T j → Commute x y :=
    fun i j h x y hx hy => comm i j h x hx y hy
  let Φ := Subgroup.noncommPiCoprod hc
  have hrange : Φ.range = N := by rw [Subgroup.noncommPiCoprod_range]; exact sup
  let Φ' : (∀ i, T i) →* N := Φ.codRestrict N (fun g => hrange ▸ MonoidHom.mem_range.2 ⟨g, rfl⟩)
  have hsurj : Function.Surjective Φ' := fun x => by
    have hx : (x : G) ∈ Φ.range := hrange.symm ▸ x.2
    obtain ⟨g, hg⟩ := hx
    exact ⟨g, Subtype.ext hg⟩
  have hbij : Function.Bijective Φ' :=
    hsurj.bijective_of_nat_card_le (by rw [Nat.card_pi, card])
  let E1 := MulEquiv.ofBijective Φ' hbij
  refine ⟨E1.symm.trans (MulEquiv.piCongrRight f), fun x i hxi => ?_⟩
  have hg : (E1.symm x) i = 1 := by
    have : f i ((E1.symm x) i) = 1 := hxi
    exact (map_eq_one_iff _ (f i).injective).1 this
  have hx : (x : G) = Φ (E1.symm x) := by
    have := congrArg Subtype.val (E1.apply_symm_apply x)
    exact this.symm
  rw [hx, Subgroup.noncommPiCoprod_apply]
  refine Subgroup.noncommProd_mem _ _ fun j _ => ?_
  by_cases hji : j = i
  · subst hji; rw [hg]; exact one_mem _
  · exact Subgroup.mem_iSup_of_mem j (Subgroup.mem_iSup_of_mem hji (E1.symm x j).2)

/-- A subgroup `E ≤ S^m` meeting every coordinate kernel trivially and of order `|S|` is the
image of the constant diagonal under an automorphism of `S^m`. -/
theorem exists_mulEquiv_diag_pi {S : Type*} [Group S] [Finite S] {m : ℕ} (hm : 1 ≤ m)
    (E : Subgroup (Fin m → S)) (hE : ∀ i, ∀ f ∈ E, f i = 1 → f = 1)
    (hcard : Nat.card E = Nat.card S) :
    ∃ θ : (Fin m → S) ≃* (Fin m → S), ∀ f, f ∈ E ↔ ∀ i, θ f i = θ f ⟨0, hm⟩ := by
  have hbij : ∀ i : Fin m, Function.Bijective
      ((Pi.evalMonoidHom (fun _ : Fin m => S) i).comp E.subtype) := fun i => by
    refine Function.Injective.bijective_of_nat_card_le ?_ hcard.ge
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_bot]
    exact Subtype.ext (hE i x.1 x.2 hx)
  let qe : ∀ i : Fin m, E ≃* S := fun i => MulEquiv.ofBijective _ (hbij i)
  have hqe : ∀ i (e : E), qe i e = (e : Fin m → S) i := fun i e => rfl
  let lam : ∀ i : Fin m, S ≃* S := fun i => (qe ⟨0, hm⟩).symm.trans (qe i)
  refine ⟨MulEquiv.piCongrRight fun i => (lam i).symm, fun f => ?_⟩
  simp only [MulEquiv.piCongrRight_apply]
  have hlam : ∀ i a, (lam i).symm a = qe ⟨0, hm⟩ ((qe i).symm a) := fun i a => rfl
  constructor
  · intro hf i
    have h1 : ∀ i, (lam i).symm (f i) = f ⟨0, hm⟩ := fun i => by
      rw [hlam]
      have : (qe i).symm (f i) = ⟨f, hf⟩ := by
        rw [MulEquiv.symm_apply_eq]; rfl
      rw [this]; rfl
    show (lam i).symm (f i) = (lam ⟨0, hm⟩).symm (f ⟨0, hm⟩)
    rw [h1 i, h1]
  · intro h
    set a := (lam ⟨0, hm⟩).symm (f ⟨0, hm⟩) with ha
    have h2 : f = (((qe ⟨0, hm⟩).symm a : E) : Fin m → S) := by
      funext i
      have := (lam i).apply_symm_apply (f i)
      rw [h i] at this
      rw [← this]
      rfl
    rw [h2]
    exact ((qe ⟨0, hm⟩).symm a).2

/-- A full diagonal `D ≤ N = T₁ × ⋯ × T_m` corresponds, in `Fin m → S`, to the constant diagonal
up to an automorphism. -/
theorem exists_mulEquiv_diag_N {G : Type*} [Group G] [Finite G] {N D : Subgroup G} {m : ℕ}
    {T : Fin m → Subgroup G} {S : Type*} [Group S] [Finite S] (hm : 1 ≤ m)
    (comm : ∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) (sup : (⨆ i, T i) = N)
    (card : Nat.card N = ∏ i, Nat.card (T i)) (f : ∀ i, T i ≃* S) (hD : D ≤ N)
    (hdiag : ∀ i, D ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧ Nat.card D = Nat.card (T i)) :
    ∃ ρ : N ≃* (Fin m → S), ∀ x : N, (x : G) ∈ D ↔ ∀ i, ρ x i = ρ x ⟨0, hm⟩ := by
  obtain ⟨π, hπ⟩ := exists_mulEquiv_pi comm sup card f
  let E : Subgroup (Fin m → S) := (D.subgroupOf N).map π.toMonoidHom
  have hmem : ∀ x : N, π x ∈ E ↔ (x : G) ∈ D := fun x => by
    exact Subgroup.mem_map_iff_mem (f := π.toMonoidHom) π.injective
  have hE : ∀ i, ∀ g ∈ E, g i = 1 → g = 1 := by
    intro i g hg hgi
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hg
    have hx1 : (x : G) ∈ D := hx
    have h2 := hπ x i hgi
    have : (x : G) ∈ D ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) := ⟨hx1, h2⟩
    rw [(hdiag i).1, Subgroup.mem_bot] at this
    have hx0 : x = 1 := Subtype.ext this
    simp [hx0]
  have hcard : Nat.card E = Nat.card S := by
    have h1 : Nat.card E = Nat.card (D.subgroupOf N) :=
      Subgroup.card_map_of_injective π.injective
    rw [h1, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hD).toEquiv, (hdiag ⟨0, hm⟩).2]
    exact Nat.card_congr (f _).toEquiv
  obtain ⟨θ, hθ⟩ := exists_mulEquiv_diag_pi hm E hE hcard
  exact ⟨π.trans θ, fun x => by rw [← hmem]; exact hθ _⟩


/-- A non-commutative subgroup is non-trivial. -/
theorem ne_bot_of_not_isMulCommutative {G : Type*} [Group G] {H : Subgroup G}
    (h : ¬ IsMulCommutative H) : H ≠ ⊥ := by
  intro hb
  subst hb
  apply h
  refine ⟨⟨fun a b => ?_⟩⟩
  have ha : (a : G) = 1 := Subgroup.mem_bot.1 a.2
  have hb' : (b : G) = 1 := Subgroup.mem_bot.1 b.2
  exact Subtype.ext (by simp [ha, hb'])

/-- The factors of a minimal normal subgroup `N = T₁ × ⋯ × T_m` are permuted transitively by `M`. -/
theorem htr_of_isMinNormalIn {G : Type*} [Group G] {M N : Subgroup G} {m : ℕ}
    {T : Fin m → Subgroup G} (hmin : IsMinNormalIn N M) (hN : SimpleProdIn M N m T)
    (i j : Fin m) : ∃ x ∈ M, (T i).map (MulAut.conj x).toMonoidHom = T j := by
  by_contra hcon
  let O : Set (Fin m) := {k | ∃ x ∈ M, (T i).map (MulAut.conj x).toMonoidHom = T k}
  have hjO : j ∉ O := fun h => hcon h
  let K : Subgroup G := ⨆ k ∈ O, T k
  have hKN : K ≤ N := iSup₂_le fun k _ => hN.le k
  have hiO : i ∈ O := ⟨1, M.one_mem, by
    ext z; simp [Subgroup.mem_map]⟩
  have hTK : T i ≤ K := fun x hx => Subgroup.mem_iSup_of_mem i (Subgroup.mem_iSup_of_mem hiO hx)
  have hKne : K ≠ ⊥ := fun hK =>
    ne_bot_of_not_isMulCommutative (hN.nonab i) (le_bot_iff.1 (hK ▸ hTK))
  have hconj : ∀ g ∈ M, ∀ x ∈ K, g * x * g⁻¹ ∈ K := by
    intro g hg
    have : K ≤ K.comap (MulAut.conj g).toMonoidHom := by
      refine iSup₂_le fun k hk x hx => ?_
      obtain ⟨y, hy, hyk⟩ := hk
      obtain ⟨j', hj'⟩ := hN.conj g hg k
      have hj'O : j' ∈ O := by
        refine ⟨g * y, M.mul_mem hg hy, ?_⟩
        rw [← hj', ← hyk]
        ext z
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨y * a * y⁻¹, ⟨a, ha, rfl⟩, by group⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by group⟩
      have hx' : g * x * g⁻¹ ∈ T j' := by
        rw [← hj']; exact ⟨x, hx, rfl⟩
      exact Subgroup.mem_iSup_of_mem j' (Subgroup.mem_iSup_of_mem hj'O hx')
    exact fun x hx => this hx
  have hnormal : (K.subgroupOf M).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hconj g g.2 x hx⟩
  have hKeq : K = N := hmin.2.2.2 K hKN hKne hnormal
  have hTj : T j ≤ K := hKeq ▸ hN.le j
  have hKc : K ≤ Subgroup.centralizer (T j : Set G) := by
    refine iSup₂_le fun k hk a ha b hb => ?_
    have hkj : k ≠ j := fun h => hjO (h ▸ hk)
    exact (hN.comm k j hkj a ha b hb).symm
  apply hN.nonab j
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subtype.ext (Subgroup.mem_centralizer_iff.1 (hKc (hTj b.2)) a a.2)

/-- A non-trivial normal subgroup of a preprimitive subgroup `M` of `Perm Ω` is transitive. -/
theorem isPretransitive_of_isMinNormalIn {Ω : Type*} {M N : Subgroup (Perm Ω)}
    [MulAction.IsPreprimitive M Ω] (hN : N ≤ M) (hN0 : N ≠ ⊥) (hn : (N.subgroupOf M).Normal) :
    MulAction.IsPretransitive N Ω := by
  haveI := hn
  have hfix : MulAction.fixedPoints (N.subgroupOf M) Ω ≠ Set.univ := by
    intro h
    apply hN0
    refine eq_bot_iff.2 fun g hg => ?_
    rw [Subgroup.mem_bot]
    refine Equiv.ext fun a => ?_
    have ha : a ∈ MulAction.fixedPoints (N.subgroupOf M) Ω := h ▸ Set.mem_univ a
    exact ha ⟨⟨g, hN hg⟩, hg⟩
  haveI := MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := M) (N := N.subgroupOf M) hfix
  refine ⟨fun a b => ?_⟩
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq (N.subgroupOf M) a b
  exact ⟨⟨(y : M), y.2⟩, hy⟩

/-- Conjugating `H ⊓ N(N₁)` by an element `g` with `N₁^g = N₂` (for `H` normal) gives
`H ⊓ N(N₂)`. -/
theorem map_conj_inf_normalizer {G : Type*} [Group G] {H N₁ N₂ : Subgroup G} (hH : H.Normal)
    {g : G} (hg : N₁.map (MulAut.conj g).toMonoidHom = N₂) :
    (H ⊓ Subgroup.normalizer (N₁ : Set G)).map (MulAut.conj g).toMonoidHom =
      H ⊓ Subgroup.normalizer (N₂ : Set G) := by
  have hmem : ∀ h, h ∈ N₂ ↔ g⁻¹ * h * g ∈ N₁ := fun h => by
    rw [← hg, Subgroup.mem_map_equiv]; simp [MulAut.conj_symm_apply]
  ext z
  rw [Subgroup.mem_map_equiv]
  simp only [MulAut.conj_symm_apply, Subgroup.mem_inf, Subgroup.mem_normalizer_iff]
  have hHz : g⁻¹ * z * g ∈ H ↔ z ∈ H := by
    constructor
    · intro h; simpa [mul_assoc] using hH.conj_mem _ h g
    · intro h; simpa [mul_assoc] using hH.conj_mem _ h g⁻¹
  refine and_congr hHz ⟨fun hn h => ?_, fun hn h => ?_⟩
  · rw [hmem, hmem]
    have := hn (g⁻¹ * h * g)
    have e : g⁻¹ * (z * h * z⁻¹) * g = g⁻¹ * z * g * (g⁻¹ * h * g) * (g⁻¹ * z * g)⁻¹ := by group
    rw [e]; exact this
  · have := hn (g * h * g⁻¹)
    rw [hmem, hmem] at this
    have e1 : g⁻¹ * (g * h * g⁻¹) * g = h := by group
    have e2 : g⁻¹ * (z * (g * h * g⁻¹) * z⁻¹) * g = g⁻¹ * z * g * h * (g⁻¹ * z * g)⁻¹ := by group
    rw [e1, e2] at this
    exact this


/-- Counting: `m ≤ n` for a regular / diagonal non-abelian socle `T^m` of a transitive-or-not
permutation group on `n` points. -/
theorem le_of_regular_or_diagonal {n : ℕ} {M N : Subgroup (Perm (Fin n))} {m : ℕ}
    {T : Fin m → Subgroup (Perm (Fin n))} (hm : 1 ≤ m) (hN : SimpleProdIn M N m T)
    (htr : ∀ i j, ∃ x ∈ M, (T i).map (MulAut.conj x).toMonoidHom = T j) (α : Fin n)
    (hk : N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥ ∨
        ∀ i, (N ⊓ MulAction.stabilizer (Perm (Fin n)) α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
          Nat.card ↥(N ⊓ MulAction.stabilizer (Perm (Fin n)) α) = Nat.card (T i)) :
    m ≤ n := by
  classical
  set i0 : Fin m := ⟨0, hm⟩
  have hcT : ∀ i, Nat.card (T i) = Nat.card (T i0) := fun i => by
    obtain ⟨x, -, hx⟩ := htr i i0
    exact Nat.card_congr
      ((MulEquiv.subgroupMap (MulAut.conj x) (T i)).trans (MulEquiv.subgroupCongr hx)).toEquiv
  set t := Nat.card (T i0) with ht
  have ht0 : 0 < t := Nat.card_pos
  have ht2 : 2 ≤ t := by
    have h1 : t ≠ 1 := fun h1 =>
      ne_bot_of_not_isMulCommutative (hN.nonab i0) (Subgroup.card_eq_one.1 h1)
    omega
  have hNt : Nat.card N = t ^ m := by
    rw [hN.card, Finset.prod_congr rfl (fun i _ => hcT i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hstab : Nat.card (MulAction.stabilizer N α) =
      Nat.card ↥(N ⊓ MulAction.stabilizer (Perm (Fin n)) α) :=
    Nat.card_congr
      { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have horb : Nat.card (MulAction.orbit N α) * Nat.card (MulAction.stabilizer N α) =
      Nat.card N := by
    letI : Fintype N := Fintype.ofFinite _
    letI : Fintype (MulAction.orbit N α) := Fintype.ofFinite _
    letI : Fintype (MulAction.stabilizer N α) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group N α
  have hle : Nat.card (MulAction.orbit N α) ≤ n := by
    have := Nat.card_le_card_of_injective (Subtype.val : MulAction.orbit N α → Fin n)
      Subtype.val_injective
    simpa using this
  rw [hstab, hNt] at horb
  rcases hk with h0 | hd
  · rw [h0, Subgroup.card_bot, mul_one] at horb
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ m ≤ t ^ m := Nat.pow_le_pow_left ht2 m
    omega
  · rw [(hd i0).2] at horb
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ] at horb
    have h3 := Nat.eq_of_mul_eq_mul_right ht0 horb
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ t ^ k := Nat.pow_le_pow_left ht2 k
    omega

/-- **D2 (normal form).**  `N = T₁ × ⋯ × T_m` (`SimpleProdIn`), and `D ≤ N` is either trivial or
a full diagonal (meets each `∏_{j≠i} T j` trivially and `|D| = |T i|`); same for `(N', D')`, with
`T₁ ≃* T'₁`.  Then there is `ψ : N ≃* N'` with `ψ D = D'`.  Proof: both `N ≃* (Fin m → T₁)`
(the factors are pairwise isomorphic: conjugate under `M`, or via the diagonal projections)
carrying `D` to `⊥`, resp. to the constant diagonal (a full diagonal is the graph of
isomorphisms `T₁ → T i`; compose with their inverses). -/
theorem exists_mulEquiv_diag {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G']
    {M N D : Subgroup G} {m : ℕ} {T : Fin m → Subgroup G} (hm : 1 ≤ m)
    (hN : SimpleProdIn M N m T) (htr : ∀ i j, ∃ x ∈ M, (T i).map (MulAut.conj x).toMonoidHom = T j)
    {M' N' D' : Subgroup G'} {T' : Fin m → Subgroup G'} (hN' : SimpleProdIn M' N' m T')
    (htr' : ∀ i j, ∃ x ∈ M', (T' i).map (MulAut.conj x).toMonoidHom = T' j)
    (hT : Nonempty (T ⟨0, hm⟩ ≃* T' ⟨0, hm⟩)) (hD : D ≤ N) (hD' : D' ≤ N')
    (hkind : (D = ⊥ ∧ D' = ⊥) ∨
      ((∀ i, D ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧ Nat.card D = Nat.card (T i)) ∧
       (∀ i, D' ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T' j) = ⊥ ∧ Nat.card D' = Nat.card (T' i)))) :
    ∃ ψ : N ≃* N', ∀ x : N, (x : G) ∈ D ↔ ((ψ x : N') : G') ∈ D' := by
  classical
  set i0 : Fin m := ⟨0, hm⟩ with hi0
  have hf : ∀ i, Nonempty (T i ≃* T i0) := fun i => by
    obtain ⟨x, -, hx⟩ := htr i i0
    exact ⟨(MulEquiv.subgroupMap (MulAut.conj x) (T i)).trans (MulEquiv.subgroupCongr hx)⟩
  have hf' : ∀ i, Nonempty (T' i ≃* T i0) := fun i => by
    obtain ⟨x, -, hx⟩ := htr' i i0
    exact ⟨((MulEquiv.subgroupMap (MulAut.conj x) (T' i)).trans
      (MulEquiv.subgroupCongr hx)).trans (Classical.choice hT).symm⟩
  let f : ∀ i, T i ≃* T i0 := fun i => Classical.choice (hf i)
  let f' : ∀ i, T' i ≃* T i0 := fun i => Classical.choice (hf' i)
  rcases hkind with ⟨h0, h0'⟩ | ⟨hd, hd'⟩
  · obtain ⟨π, -⟩ := exists_mulEquiv_pi hN.comm hN.sup hN.card f
    obtain ⟨π', -⟩ := exists_mulEquiv_pi hN'.comm hN'.sup hN'.card f'
    refine ⟨π.trans π'.symm, fun x => ?_⟩
    rw [h0, h0', Subgroup.mem_bot, Subgroup.mem_bot, OneMemClass.coe_eq_one,
      OneMemClass.coe_eq_one, map_eq_one_iff _ (π.trans π'.symm).injective]
  · obtain ⟨ρ, hρ⟩ := exists_mulEquiv_diag_N hm hN.comm hN.sup hN.card f hD hd
    obtain ⟨ρ', hρ'⟩ := exists_mulEquiv_diag_N hm hN'.comm hN'.sup hN'.card f' hD' hd'
    refine ⟨ρ.trans ρ'.symm, fun x => ?_⟩
    rw [hρ, hρ']
    simp


/-- Every subgroup of `Perm (Fin n)` containing `Alt n` is normal. -/
theorem normal_of_alternatingGroup_le {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) : H.Normal := ⟨fun h hh g => by
  have hc : h⁻¹ * (g * h * g⁻¹) ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, map_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign h) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h2 | h2 <;> simp [h1, h2]
  have := H.mul_mem hh (hAH hc)
  simpa using this⟩

variable {c : ℕ}

/-- The data classifying a member of `FamDR`: generators `y` of the first factor, the number `m`
of factors and the kind (`false`: regular, `true`: diagonal point stabiliser). -/
def DRData (n : ℕ) (H : Subgroup (Perm (Fin n))) (y : Fin c → Perm (Fin n)) (m : ℕ) (b : Bool)
    (M : Subgroup (Perm (Fin n))) : Prop :=
  M ∈ PrimMax n H ∧ ∃ N : Subgroup (Perm (Fin n)), IsMinNormalIn N M ∧ ∃ (hm : 1 ≤ m)
    (T : Fin m → Subgroup (Perm (Fin n))), SimpleProdIn M N m T ∧
    T ⟨0, hm⟩ = Subgroup.closure (Set.range y) ∧ ∃ α : Fin n,
      (b = false → N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥) ∧
      (b = true → ∀ i, (N ⊓ MulAction.stabilizer (Perm (Fin n)) α) ⊓
          (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
        Nat.card ↥(N ⊓ MulAction.stabilizer (Perm (Fin n)) α) = Nat.card (T i))

/-- Two members with the same data are conjugate. -/
theorem exists_conj_of_drData {n : ℕ} (hn : 5 ≤ n) {H : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) {y : Fin c → Perm (Fin n)} {m : ℕ} {b : Bool}
    {M M' : Subgroup (Perm (Fin n))} (hM : DRData n H y m b M) (hM' : DRData n H y m b M') :
    ∃ g : Perm (Fin n), M.map (MulAut.conj g).toMonoidHom = M' := by
  obtain ⟨hMP, N, hmin, hm, T, hT, hT0, α, hα0, hα1⟩ := hM
  obtain ⟨hMP', N', hmin', hm', T', hT', hT0', α', hα0', hα1'⟩ := hM'
  have hTT : Nonempty (T ⟨0, hm⟩ ≃* T' ⟨0, hm⟩) :=
    ⟨MulEquiv.subgroupCongr (hT0.trans hT0'.symm)⟩
  have hkind : ((N ⊓ MulAction.stabilizer (Perm (Fin n)) α) = ⊥ ∧
        (N' ⊓ MulAction.stabilizer (Perm (Fin n)) α') = ⊥) ∨
      ((∀ i, (N ⊓ MulAction.stabilizer (Perm (Fin n)) α) ⊓ (⨆ (j : Fin m) (_ : j ≠ i), T j) = ⊥ ∧
          Nat.card ↥(N ⊓ MulAction.stabilizer (Perm (Fin n)) α) = Nat.card (T i)) ∧
       (∀ i, (N' ⊓ MulAction.stabilizer (Perm (Fin n)) α') ⊓
          (⨆ (j : Fin m) (_ : j ≠ i), T' j) = ⊥ ∧
          Nat.card ↥(N' ⊓ MulAction.stabilizer (Perm (Fin n)) α') = Nat.card (T' i))) := by
    cases b
    · exact Or.inl ⟨hα0 rfl, hα0' rfl⟩
    · exact Or.inr ⟨hα1 rfl, hα1' rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_diag hm hT (htr_of_isMinNormalIn hmin hT) hT'
    (htr_of_isMinNormalIn hmin' hT') hTT inf_le_left inf_le_left hkind
  haveI := hMP.2.1
  haveI := hMP'.2.1
  haveI := isPretransitive_of_isMinNormalIn hmin.1 hmin.2.1 hmin.2.2.1
  haveI := isPretransitive_of_isMinNormalIn hmin'.1 hmin'.2.1 hmin'.2.2.1
  obtain ⟨g, hg⟩ := exists_conj_of_mulEquiv ψ α α' (fun x => by
    have h := hψ x
    constructor
    · intro hx
      exact (h.1 ⟨x.2, hx⟩).2
    · intro hx
      exact (h.2 ⟨(ψ x).2, hx⟩).2)
  refine ⟨g, ?_⟩
  have e := eq_inf_normalizer hn hAH hMP hmin.1 hmin.2.1 hmin.2.2.1
  have e' := eq_inf_normalizer hn hAH hMP' hmin'.1 hmin'.2.1 hmin'.2.2.1
  exact (congrArg (fun K => K.map (MulAut.conj g).toMonoidHom) e).trans
    ((map_conj_inf_normalizer (normal_of_alternatingGroup_le hAH) hg).trans e'.symm)

/-- **D3.**  With `c` generators for every finite non-abelian simple group, `FamDR n H` lies in
`≤ (n!)^c · 2 (n + 1)` classes: each member is determined up to conjugacy by the isomorphism type
of `T₁` (which is `≃*` to `closure (range x)` for some `x : Fin c → Perm (Fin n)`, since `T₁` is
itself a subgroup of `Perm (Fin n)`), by `m ≤ n` and by the kind (regular / diagonal):
`exists_mulEquiv_diag`, `exists_conj_of_mulEquiv`, `eq_inf_normalizer`.  (`M` permutes the `T i`
transitively by minimality of `N`.) -/
theorem hasClassReps_famDR {c : ℕ}
    (hc : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S → ¬ IsMulCommutative S →
      ∃ x : Fin c → S, Subgroup.closure (Set.range x) = ⊤)
    {n : ℕ} (hn : 5 ≤ n) {H : Subgroup (Perm (Fin n))} (hAH : alternatingGroup (Fin n) ≤ H) :
    ∃ R : Set (Subgroup (Perm (Fin n))), Nat.card R ≤ n.factorial ^ c * (2 * (n + 1)) ∧
      HasClassReps (FamDR n H) R := by
  classical
  have hex : ∀ M ∈ FamDR n H, ∃ (y : Fin c → Perm (Fin n)) (m : ℕ) (b : Bool),
      m ≤ n ∧ DRData n H y m b M := by
    rintro M ⟨hMP, N, hmin, m, T, hm, hT, α, hk⟩
    set i0 : Fin m := ⟨0, hm⟩
    haveI := hT.simple i0
    obtain ⟨x, hx⟩ := hc (T i0) (hT.simple i0) (hT.nonab i0)
    refine ⟨fun k => (x k : Perm (Fin n)), m, decide (¬ N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥),
      le_of_regular_or_diagonal hm hT (htr_of_isMinNormalIn hmin hT) α hk, hMP, N, hmin, hm, T,
      hT, ?_, α, ?_, ?_⟩
    · have h1 : Set.range (fun k => (x k : Perm (Fin n))) =
          (T i0).subtype '' Set.range x := by
        rw [← Set.range_comp]; rfl
      rw [h1, ← MonoidHom.map_closure, hx, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    · intro hb
      by_contra h
      simp [h] at hb
    · intro hb
      have : ¬ N ⊓ MulAction.stabilizer (Perm (Fin n)) α = ⊥ := by simpa using hb
      exact fun i => (hk.resolve_left this) i
  let r : (Fin c → Perm (Fin n)) × Fin (n + 1) × Bool → Subgroup (Perm (Fin n)) := fun k =>
    if h : ∃ M, DRData n H k.1 k.2.1 k.2.2 M then h.choose else ⊥
  refine ⟨Set.range r, ?_, ?_⟩
  · calc Nat.card (Set.range r) ≤ Nat.card ((Fin c → Perm (Fin n)) × Fin (n + 1) × Bool) :=
          Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := r))
      _ = n.factorial ^ c * (2 * (n + 1)) := by
          rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_perm]
          simp [mul_comm]
  · intro M hM
    obtain ⟨y, m, b, hmn, hd⟩ := hex M hM
    have hr : ∃ M', DRData n H (y : Fin c → Perm (Fin n)) m b M' := ⟨M, hd⟩
    have hrk : r (y, ⟨m, by omega⟩, b) = hr.choose := dif_pos hr
    obtain ⟨g, hg⟩ := exists_conj_of_drData hn hAH hr.choose_spec hd
    exact ⟨r (y, ⟨m, by omega⟩, b), ⟨_, rfl⟩, g, by rw [hrk]; exact hg⟩

end NikolovSegal.MS.ONS
