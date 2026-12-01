module

public import LeanEval.NikolovSegal.Inputs.RelComm.LiftNonab.Setup

/-! # Counting maximal supplements of product type (NS07 Lemma `M(e)`, Mann–Shalev)

Let `M` be a coatom with `M ⊔ N = ⊤`, `M ⊓ N ≠ ⊥` and `M ⊓ N = ∏ (M ⊓ T i)`.  Then `D` is not
normal in `G`, so `M = N_G(D) ≥ C_G(N)`.  With `N₁ = N_G(T₁)`, `A₁ = N₁/C_G(T₁)` almost simple
with socle `T̄₁` (`IsASSocle`): `R₁ = M ∩ T₁` is not normal in `T₁`, `N_{A₁}(R₁)` is a maximal
subgroup of `A₁` supplementing `T̄₁` (product action of `G` on `∏ T_i/R_i` is primitive), of
index `e^{1/n}`; so there are `≤ e^{C_M}` possible `R₁`.  `M` is determined by `D = ∏ R₁^{g_i}`
(`g_i`: a fixed transversal with `T₁^{g_i} = T_i`) up to conjugation by `N` (`M` is transitive on
the `T_i`), and `D` has `≤ [N:D] = e` `N`-conjugates.  Hence `≤ e^{C_M + 1}`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

section Structure

variable {G : Type u} [Group G] {n : ℕ} {N : Subgroup G} {T : Fin n → Subgroup G}

theorem NonabSetup.N_le_nz (hS : NonabSetup N T) (i : Fin n) : N ≤ nz (T i) := by
  rw [← hS.iSup_eq]
  refine iSup_le fun j => ?_
  by_cases hji : j = i
  · subst hji; exact Subgroup.le_normalizer
  · intro x hx
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    exact (hS.comm j i hji x hx h hh).symm

theorem NonabSetup.cj_fix (hS : NonabSetup N T) {a : G} (ha : a ∈ N) (i : Fin n) :
    cjSub a (T i) = T i := by
  ext x
  rw [mem_cj]
  have := Subgroup.mem_normalizer_iff.1 (hS.N_le_nz i (inv_mem ha)) x
  simpa using this.symm

theorem NonabSetup.T_ne_bot (hS : NonabSetup N T) (i : Fin n) : T i ≠ ⊥ := by
  haveI := hS.simple i
  exact (Subgroup.nontrivial_iff_ne_bot _).1 inferInstance

theorem NonabSetup.exists_conj (hS : NonabSetup N T) (i0 i : Fin n) :
    ∃ g : G, cjSub g (T i0) = T i := by
  classical
  let O : Set (Fin n) := {j | ∃ g : G, cjSub g (T i0) = T j}
  let P : Subgroup G := ⨆ j : O, T j
  have hO : ∀ (x : G) (j : O), ∃ k : O, cjSub x (T j) = T k := by
    rintro x ⟨j, g, hg⟩
    obtain ⟨k, hk⟩ := hS.perm x j
    refine ⟨⟨k, x * g, ?_⟩, hk⟩
    rw [← cj_cj, hg]; exact hk
  have hPn : P.Normal := by
    refine ⟨fun y hy x => ?_⟩
    refine Subgroup.iSup_induction (fun j : O => T j) (C := fun y => x * y * x⁻¹ ∈ P) hy ?_ ?_ ?_
    · intro j y hy
      obtain ⟨k, hk⟩ := hO x j
      have : x * y * x⁻¹ ∈ T k := by
        rw [← hk, mem_cj]; simpa [mul_assoc] using hy
      exact Subgroup.mem_iSup_of_mem k this
    · simp
    · intro a b ha hb
      have := mul_mem ha hb
      convert this using 1; group
  have hPle : P ≤ N := iSup_le fun j => hS.le j
  have hi0 : i0 ∈ O := ⟨1, by rw [cj_one]⟩
  have hP0 : P ≠ ⊥ := by
    intro h
    apply hS.T_ne_bot i0
    rw [eq_bot_iff, ← h]
    exact le_iSup (fun j : O => T j) ⟨i0, hi0⟩
  have hPN : P = N := by
    rcases hS.minimal P hPn hPle with h | h
    · exact absurd h hP0
    · exact h
  by_contra hno
  have hiO : i ∉ O := by
    rintro ⟨g, hg⟩
    exact hno ⟨g, hg⟩
  apply hS.nonab_factor i
  refine ⟨⟨fun a b => ?_⟩⟩
  have haP : (a : G) ∈ P := hPN ▸ hS.le i a.2
  have := comm_iSup_right (fun j : O => T j) (b : G) (fun j y hy => by
    have hne : i ≠ j.1 := fun h => hiO (h ▸ j.2)
    exact (hS.comm i j.1 hne b b.2 y hy)) (a : G) haP
  exact Subtype.ext this.symm

theorem NonabSetup.exists_mul (hS : NonabSetup N T) (i0 : Fin n) {ν : G} (hν : ν ∈ N) :
    ∃ τ ∈ T i0, ∃ c ∈ Subgroup.centralizer (T i0 : Set G), ν = τ * c := by
  rw [← hS.iSup_eq] at hν
  refine Subgroup.iSup_induction T (C := fun ν => ∃ τ ∈ T i0, ∃ c ∈ Subgroup.centralizer (T i0 : Set
      G), ν = τ * c) hν ?_ ?_ ?_
  · intro j x hx
    by_cases hj : j = i0
    · subst hj; exact ⟨x, hx, 1, one_mem _, by simp⟩
    · refine ⟨1, one_mem _, x, ?_, by simp⟩
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      exact hS.comm i0 j (Ne.symm hj) h hh x hx
  · exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  · rintro _ _ ⟨τ, hτ, c, hc, rfl⟩ ⟨τ', hτ', c', hc', rfl⟩
    refine ⟨τ * τ', mul_mem hτ hτ', c * c', mul_mem hc hc', ?_⟩
    have := (Subgroup.mem_centralizer_iff.1 hc) τ' hτ'
    calc τ * c * (τ' * c') = τ * (c * τ') * c' := by group
      _ = τ * (τ' * c) * c' := by rw [this]
      _ = _ := by group

end Structure

section PerM

variable {G : Type u} [Group G] [Finite G] {n : ℕ} {N : Subgroup G} {T : Fin n → Subgroup G}
  {M : Subgroup G}

theorem mem_iff_conj_mem {m x : G} (hm : m ∈ M) : m⁻¹ * x * m ∈ M ↔ x ∈ M := by
  constructor
  · intro h
    have := mul_mem (mul_mem hm h) (inv_mem hm)
    simpa [mul_assoc] using this
  · intro h
    exact mul_mem (mul_mem (inv_mem hm) h) hm

theorem cj_inf_of_mem {m : G} (hm : m ∈ M) (K : Subgroup G) :
    cjSub m (M ⊓ K) = M ⊓ cjSub m K := by
  ext x
  simp only [mem_cj, Subgroup.mem_inf, mem_iff_conj_mem hm]

theorem cj_le_of_mem {m : G} (hm : m ∈ M) {K : Subgroup G} (hK : K ≤ M) : cjSub m K ≤ M := by
  intro x hx
  rw [mem_cj] at hx
  exact (mem_iff_conj_mem hm).1 (hK hx)

theorem exists_mul_M (hS : NonabSetup N T) (hMN : M ⊔ N = ⊤) (g : G) :
    ∃ m ∈ M, ∃ ν ∈ N, g = m * ν := by
  haveI := hS.normal
  have : g ∈ (↑(M ⊔ N) : Set G) := by rw [hMN]; trivial
  rw [Subgroup.mul_normal] at this
  obtain ⟨m, hm, ν, hν, rfl⟩ := this
  exact ⟨m, hm, ν, hν, rfl⟩

theorem exists_mem_conj (hS : NonabSetup N T) (hMN : M ⊔ N = ⊤) (i0 i : Fin n) :
    ∃ m ∈ M, cjSub m (T i0) = T i := by
  obtain ⟨g, hg⟩ := hS.exists_conj i0 i
  obtain ⟨m, hm, ν, hν, rfl⟩ := exists_mul_M hS hMN g
  refine ⟨m, hm, ?_⟩
  rw [← cj_cj, hS.cj_fix hν] at hg
  exact hg

theorem R_ne_bot (hS : NonabSetup N T) (hMN : M ⊔ N = ⊤) (hbot : M ⊓ N ≠ ⊥)
    (hprod : IsProdType N T M) (i0 : Fin n) : M ⊓ T i0 ≠ ⊥ := by
  intro h
  apply hbot
  rw [hprod, eq_bot_iff]
  refine iSup_le fun i => ?_
  obtain ⟨m, hm, hmT⟩ := exists_mem_conj hS hMN i0 i
  rw [← hmT, ← cj_inf_of_mem hm, h, cj_bot]

theorem T_not_le (hS : NonabSetup N T) (hMc : IsCoatom M) (hMN : M ⊔ N = ⊤) (i0 : Fin n) :
    ¬ T i0 ≤ M := by
  intro h
  apply hMc.1
  rw [← hMN]
  symm
  rw [sup_eq_left]
  rw [← hS.iSup_eq]
  refine iSup_le fun i => ?_
  obtain ⟨m, hm, hmT⟩ := exists_mem_conj hS hMN i0 i
  rw [← hmT]
  exact cj_le_of_mem hm h

theorem M_eq_nz (hS : NonabSetup N T) (hMc : IsCoatom M) (hMN : M ⊔ N = ⊤) (hbot : M ⊓ N ≠ ⊥) :
    M = nz (M ⊓ N) := by
  haveI := hS.normal
  have h1 : M ≤ nz (M ⊓ N) := by
    intro a ha
    refine mem_normalizer_of_conj (S := M) ?_ ha
    intro a ha h hh
    rw [Subgroup.mem_inf] at hh ⊢
    exact ⟨mul_mem (mul_mem ha hh.1) (inv_mem ha), hS.normal.conj_mem h hh.2 a⟩
  have h2 : nz (M ⊓ N) ≠ ⊤ := by
    intro htop
    have hnorm : (M ⊓ N).Normal := by
      refine ⟨fun x hx g => ?_⟩
      have : g ∈ nz (M ⊓ N) := htop ▸ Subgroup.mem_top g
      exact (Subgroup.mem_normalizer_iff.1 this x).1 hx
    rcases hS.minimal (M ⊓ N) hnorm inf_le_right with h | h
    · exact hbot h
    · apply hMc.1
      rw [← hMN]
      have : N ≤ M := by rw [← h]; exact inf_le_left
      simp [this]
  exact ((hMc.le_iff.1 h1).resolve_left h2).symm

end PerM

section AS

variable {G : Type u} [Group G] [Finite G]

theorem mem_nz_iff {T0 : Subgroup G} {g : G} (hg : g ∈ nz T0) {t : G} :
    t ∈ T0 ↔ g * t * g⁻¹ ∈ T0 := Subgroup.mem_normalizer_iff.1 hg t

theorem inv_conj_mem {T0 : Subgroup G} {g : G} (hg : g ∈ nz T0) {t : G} (ht : t ∈ T0) :
    g⁻¹ * t * g ∈ T0 := by
  have := (mem_nz_iff (inv_mem hg)).1 ht
  simpa using this

theorem eq_one_of_mem_centralizer {T0 : Subgroup G} (hs : IsSimpleGroup T0)
    (hn : ¬ IsMulCommutative T0) {t : G} (ht : t ∈ T0)
    (hc : t ∈ Subgroup.centralizer (T0 : Set G)) : t = 1 := by
  have hz : Subgroup.center T0 = ⊥ := by
    haveI := hs
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T0) with h | h
    · exact h
    · exfalso; apply hn
      refine ⟨⟨fun a b => ?_⟩⟩
      have : (a : T0) ∈ Subgroup.center T0 := by rw [h]; trivial
      exact (Subgroup.mem_center_iff.1 this b).symm
  have : (⟨t, ht⟩ : T0) ∈ Subgroup.center T0 := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.1 hc) g g.2)
  rw [hz] at this
  exact congrArg Subtype.val (Subgroup.mem_bot.1 this)

theorem centralizer_subgroupOf_normal (T0 : Subgroup G) :
    ((Subgroup.centralizer (T0 : Set G)).subgroupOf (nz T0)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  intro t ht
  have hg := g.2
  have h1 := hx _ (inv_conj_mem hg ht)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc t * (↑g * ↑x * (↑g)⁻¹) = ↑g * (((↑g)⁻¹ * t * ↑g) * ↑x) * (↑g)⁻¹ := by group
    _ = ↑g * (↑x * ((↑g)⁻¹ * t * ↑g)) * (↑g)⁻¹ := by rw [h1]
    _ = _ := by group

theorem exists_AS (T0 : Subgroup G) (hs : IsSimpleGroup T0) (hn : ¬ IsMulCommutative T0) :
    ∃ (A : Type u) (_ : Group A) (_ : Finite A) (π : nz T0 →* A) (S : Subgroup A),
      Function.Surjective π ∧
      (∀ h : nz T0, π h = 1 ↔ (h : G) ∈ Subgroup.centralizer (T0 : Set G)) ∧
      IsASSocle S ∧ S = (T0.subgroupOf (nz T0)).map π := by
  haveI := centralizer_subgroupOf_normal T0
  set K := (Subgroup.centralizer (T0 : Set G)).subgroupOf (nz T0) with hK
  have hle : T0 ≤ nz T0 := Subgroup.le_normalizer
  let π : nz T0 →* nz T0 ⧸ K := QuotientGroup.mk' K
  have hsurj : Function.Surjective π := QuotientGroup.mk_surjective
  have hker : ∀ h : nz T0, π h = 1 ↔ (h : G) ∈ Subgroup.centralizer (T0 : Set G) :=
    fun h => (QuotientGroup.eq_one_iff h).trans Subgroup.mem_subgroupOf
  let φ : T0 →* nz T0 ⧸ K := π.comp (Subgroup.inclusion hle)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro t ht
    have : ((Subgroup.inclusion hle t : nz T0) : G) ∈ Subgroup.centralizer (T0 : Set G) :=
      (hker _).1 ht
    exact Subtype.ext (eq_one_of_mem_centralizer hs hn t.2 this)
  have hSmap : φ.range = (T0.subgroupOf (nz T0)).map π := by
    ext x
    simp only [MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Subgroup.inclusion hle t, t.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  refine ⟨nz T0 ⧸ K, inferInstance, inferInstance, π, φ.range, hsurj, hker, ?_, hSmap⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hSmap]
    refine Subgroup.Normal.map ?_ π hsurj
    rw [Subgroup.normal_subgroupOf_iff hle]
    intro h k hh hk
    exact (mem_nz_iff hk).1 hh
  · haveI := hs
    exact (MonoidHom.ofInjective hinj).symm.isSimpleGroup
  · rintro ⟨⟨hc⟩⟩
    apply hn
    refine ⟨⟨fun a b => ?_⟩⟩
    have := congrArg Subtype.val (hc ⟨φ a, a, rfl⟩ ⟨φ b, b, rfl⟩)
    apply hinj
    simpa using this
  · rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    show π h = 1
    rw [hker]
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    have h1 := (Subgroup.mem_centralizer_iff.1 hx) (φ ⟨t, ht⟩) ⟨⟨t, ht⟩, rfl⟩
    have h2 : π (Subgroup.inclusion hle ⟨t, ht⟩ * h) = π (h * Subgroup.inclusion hle ⟨t, ht⟩) := by
      rw [map_mul, map_mul]; exact h1
    have h3 := (QuotientGroup.eq (s := K)).1 h2
    rw [Subgroup.mem_subgroupOf] at h3
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion, mul_inv_rev] at h3
    have hh := h.2
    have hu : (h : G)⁻¹ * t⁻¹ * h * t ∈ T0 := by
      have := mul_mem (inv_conj_mem hh (inv_mem ht)) ht
      simpa [mul_assoc] using this
    have := eq_one_of_mem_centralizer hs hn hu (by simpa [mul_assoc] using h3)
    calc t * (h : G) = h * t * ((h : G)⁻¹ * t⁻¹ * h * t)⁻¹ := by group
      _ = h * t := by rw [this]; simp

end AS

section Counting

theorem card_le_mul_of_fibres {α β : Type*} [Finite α] (f : α → β) (s : Set β) [Finite s]
    (hs : ∀ a, f a ∈ s) (k : ℕ) (hk : ∀ b, Nat.card {a // f a = b} ≤ k) :
    Nat.card α ≤ k * Nat.card s := by
  classical
  haveI := Fintype.ofFinite s
  let g : α → s := fun a => ⟨f a, hs a⟩
  have h1 : Nat.card α = ∑ b : s, Nat.card {a // g a = b} := by
    rw [← Nat.card_sigma]
    exact (Nat.card_congr (Equiv.sigmaFiberEquiv g).symm)
  rw [h1]
  calc ∑ b : s, Nat.card {a // g a = b} ≤ ∑ _b : s, k := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine le_trans (le_of_eq ?_) (hk b.1)
        exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
          simp only [g]; exact Subtype.ext_iff)
    _ = k * Nat.card s := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

theorem card_iSup_le_prod_cp {G : Type u} [Group G] [Finite G] {n : ℕ} (R : Fin n → Subgroup G)
    (hc : ∀ i j, i ≠ j → ∀ x ∈ R i, ∀ y ∈ R j, x * y = y * x) :
    Nat.card (⨆ i, R i : Subgroup G) ≤ ∏ i, Nat.card (R i) := by
  have hcomm : Pairwise fun i j : Fin n => ∀ x y : G, x ∈ R i → y ∈ R j → Commute x y :=
    fun i j hij x y hx hy => hc i j hij x hx y hy
  have hr := Subgroup.noncommPiCoprod_range (hcomm := hcomm)
  rw [← hr]
  calc Nat.card (Subgroup.noncommPiCoprod hcomm).range ≤ Nat.card (∀ i, R i) :=
        Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    _ = _ := by rw [Nat.card_pi]

end Counting

section Core

variable {G : Type u} [Group G] [Finite G] {n : ℕ} {N : Subgroup G} {T : Fin n → Subgroup G}
  {M : Subgroup G}

/-- The conditions on `M` in `card_prodType_le` (other than the index). -/
def ValidM (N : Subgroup G) (T : Fin n → Subgroup G) (M : Subgroup G) : Prop :=
  IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ ⊥ ∧ IsProdType N T M

theorem T_le_centralizer (hS : NonabSetup N T) {i0 j : Fin n} (h : j ≠ i0) :
    T j ≤ Subgroup.centralizer (T i0 : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro h' hh'
  exact hS.comm i0 j (Ne.symm h) h' hh' x hx

theorem mem_nz_of_cj_eq {T0 : Subgroup G} {m : G} (h : cjSub m T0 = T0) : m ∈ nz T0 := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have : m * x * m⁻¹ ∈ cjSub m T0 ↔ x ∈ T0 := by
    have e : m⁻¹ * (m * x * m⁻¹) * m = x := by group
    rw [mem_cj, e]
  rw [h] at this
  exact this.symm

/-- Key dichotomy: a subgroup `Z` with `M ⊓ H ≤ Z`, `C ≤ Z ≤ H` either meets `T i0` in `M ⊓ T i0`
or is all of `H`. -/
theorem core_dichotomy (hS : NonabSetup N T) (hv : ValidM N T M) (i0 : Fin n) (Z : Subgroup G)
    (hZ1 : M ⊓ nz (T i0) ≤ Z) (hZ2 : Subgroup.centralizer (T i0 : Set G) ≤ Z)
    (hZ3 : Z ≤ nz (T i0)) : Z ⊓ T i0 = M ⊓ T i0 ∨ nz (T i0) ≤ Z := by
  obtain ⟨hMc, hMN, hbot, hprod⟩ := hv
  set Q := Z ⊓ T i0 with hQ
  set D' : Subgroup G := ⨆ m : M, cjSub (m : G) Q with hD'
  have hQD : ∀ m ∈ M, cjSub m Q ≤ D' := fun m hm => le_iSup (fun m : M => cjSub (m : G) Q) ⟨m, hm⟩
  have hnorm : ∀ m ∈ M, ∀ x ∈ D', m * x * m⁻¹ ∈ D' := by
    intro m hm x hx
    refine Subgroup.iSup_induction (fun m : M => cjSub (m : G) Q) (C := fun x => m * x * m⁻¹ ∈ D')
        hx ?_ ?_ ?_
    · rintro ⟨m', hm'⟩ y hy
      apply hQD (m * m') (mul_mem hm hm')
      rw [mem_cj] at hy ⊢
      simpa [mul_assoc] using hy
    · simp
    · intro a b ha hb
      have := mul_mem ha hb
      convert this using 1; group
  have hle : ∀ m ∈ M, cjSub m Q ≤ Z ∧ cjSub m Q ≤ N := by
    intro m hm
    obtain ⟨j, hj⟩ := hS.perm m i0
    have hj' : cjSub m (T i0) = T j := hj
    have hQT : cjSub m Q ≤ T j := by
      rw [← hj']; exact cj_mono m inf_le_right
    refine ⟨?_, hQT.trans (hS.le j)⟩
    by_cases hji : j = i0
    · subst hji
      have hmH : m ∈ nz (T j) := mem_nz_of_cj_eq hj'
      have hmZ : m ∈ Z := hZ1 ⟨hm, hmH⟩
      intro x hx
      rw [mem_cj] at hx
      exact (mem_iff_conj_mem hmZ).1 (Subgroup.mem_inf.1 hx).1
    · exact fun x hx => hZ2 (T_le_centralizer hS hji (hQT hx))
  have hD'Z : D' ≤ Z := iSup_le fun m => (hle m m.2).1
  have hD'N : D' ≤ N := iSup_le fun m => (hle m m.2).2
  by_cases hDM : D' ≤ M
  · left
    have hQM : Q ≤ M ⊓ T i0 := by
      refine le_inf ?_ inf_le_right
      refine le_trans ?_ hDM
      refine le_trans ?_ (hQD 1 (one_mem _))
      rw [cj_one]
    refine le_antisymm hQM ?_
    intro x hx
    exact ⟨hZ1 ⟨hx.1, Subgroup.le_normalizer hx.2⟩, hx.2⟩
  · right
    obtain ⟨d, hd, hdM⟩ := Set.not_subset.1 hDM
    let E : Subgroup G :=
      { carrier := {x | ∃ m ∈ M, ∃ d ∈ D', x = m * d}
        mul_mem' := by
          rintro _ _ ⟨m, hm, d, hd, rfl⟩ ⟨m', hm', d', hd', rfl⟩
          refine ⟨m * m', mul_mem hm hm', m'⁻¹ * d * m' * d', ?_, ?_⟩
          · have := hnorm m'⁻¹ (inv_mem hm') d hd
            exact mul_mem (by simpa using this) hd'
          · group
        one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
        inv_mem' := by
          rintro _ ⟨m, hm, d, hd, rfl⟩
          refine ⟨m⁻¹, inv_mem hm, m * d⁻¹ * m⁻¹, ?_, by group⟩
          exact hnorm m hm _ (inv_mem hd) }
    have hME : M ≤ E := fun m hm => ⟨m, hm, 1, one_mem _, by simp⟩
    have hdE : d ∈ E := ⟨1, one_mem _, d, hd, by simp⟩
    have hE : E = ⊤ := by
      refine hMc.2 E (lt_of_le_of_ne hME ?_)
      intro h
      exact hdM (h ▸ hdE)
    have hDle : M ⊓ N ≤ D' := by
      rw [hprod]
      refine iSup_le fun i => ?_
      obtain ⟨m', hm', hmT⟩ := exists_mem_conj hS hMN i0 i
      rw [← hmT, ← cj_inf_of_mem hm']
      refine le_trans (cj_mono m' ?_) (hQD m' hm')
      refine le_inf ?_ inf_le_right
      intro x hx
      exact hZ1 ⟨hx.1, Subgroup.le_normalizer hx.2⟩
    have hND : N ≤ D' := by
      intro ν hν
      have : ν ∈ E := by rw [hE]; trivial
      obtain ⟨m, hm, d', hd', rfl⟩ := this
      have hmN : m ∈ N := by
        have := mul_mem hν (inv_mem (hD'N hd'))
        simpa using this
      exact mul_mem (hDle ⟨hm, hmN⟩) hd'
    intro h hh
    obtain ⟨m, hm, ν, hν, rfl⟩ := exists_mul_M hS hMN h
    have hνH : ν ∈ nz (T i0) := hS.N_le_nz i0 hν
    have hmH : m ∈ nz (T i0) := by
      have := mul_mem hh (inv_mem hνH)
      simpa using this
    exact mul_mem (hZ1 ⟨hm, hmH⟩) (hD'Z (hND hν))

/-- The subgroup `X = (M ⊓ H) ⊔ C` of `H = N_G(T i0)`, `C = C_G(T i0)`. -/
def Xsub (T : Fin n → Subgroup G) (M : Subgroup G) (i0 : Fin n) : Subgroup G :=
  (M ⊓ nz (T i0)) ⊔ Subgroup.centralizer (T i0 : Set G)

theorem centralizer_le_nz (T0 : Subgroup G) : Subgroup.centralizer (T0 : Set G) ≤ nz T0 :=
  Subgroup.centralizer_le_normalizer _

theorem Xsub_le (T : Fin n → Subgroup G) (M : Subgroup G) (i0 : Fin n) :
    Xsub T M i0 ≤ nz (T i0) :=
  sup_le inf_le_right (centralizer_le_nz _)

theorem Xsub_le_nz_R (hS : NonabSetup N T) (M : Subgroup G) (i0 : Fin n) :
    Xsub T M i0 ≤ nz (M ⊓ T i0) := by
  refine sup_le ?_ ?_
  · refine fun a ha => mem_normalizer_of_conj (S := M ⊓ nz (T i0)) ?_ ha
    intro a ha h hh
    rw [Subgroup.mem_inf] at hh ⊢
    exact ⟨mul_mem (mul_mem ha.1 hh.1) (inv_mem ha.1), (mem_nz_iff ha.2).1 hh.2⟩
  · refine fun a ha => mem_normalizer_of_conj (S := Subgroup.centralizer (T i0 : Set G)) ?_ ha
    intro a ha h hh
    have := (Subgroup.mem_centralizer_iff.1 ha) h hh.2
    have e : a * h * a⁻¹ = h := by
      rw [← this]; group
    rw [e]; exact hh

/-- Properties of `X`: it meets `T i0` in `M ⊓ T i0`, and it is a maximal proper subgroup of `H`. -/
theorem Xsub_inf (hS : NonabSetup N T) (hv : ValidM N T M) (i0 : Fin n) :
    Xsub T M i0 ⊓ T i0 = M ⊓ T i0 := by
  rcases core_dichotomy hS hv i0 (Xsub T M i0) le_sup_left le_sup_right (Xsub_le T M i0) with h | h
  · exact h
  · exfalso
    have hT : T i0 ≤ Xsub T M i0 := fun x hx => h (Subgroup.le_normalizer hx)
    have hnorm : ∀ k ∈ T i0, ∀ x ∈ M ⊓ T i0, k * x * k⁻¹ ∈ M ⊓ T i0 := fun k hk x hx =>
      (mem_nz_iff (Xsub_le_nz_R hS M i0 (hT hk))).1 hx
    haveI := hS.simple i0
    have hN : ((M ⊓ T i0).subgroupOf (T i0)).Normal := by
      rw [Subgroup.normal_subgroupOf_iff inf_le_right]
      intro h k hh hk
      exact hnorm k hk h hh
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((M ⊓ T i0).subgroupOf (T i0)) with h1 | h1
    · apply R_ne_bot hS hv.2.1 hv.2.2.1 hv.2.2.2 i0
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx.2⟩ : T i0) ∈ (M ⊓ T i0).subgroupOf (T i0) := hx
      rw [h1] at this
      exact Subgroup.mem_bot.2 (congrArg Subtype.val (Subgroup.mem_bot.1 this))
    · apply T_not_le hS hv.1 hv.2.1 i0
      intro x hx
      have : (⟨x, hx⟩ : T i0) ∈ (M ⊓ T i0).subgroupOf (T i0) := by rw [h1]; trivial
      exact this.1

theorem Xsub_ge (hS : NonabSetup N T) (hv : ValidM N T M) (i0 : Fin n) (Z : Subgroup G)
    (hXZ : Xsub T M i0 ≤ Z) (hZ : Z ≤ nz (T i0)) : Z = Xsub T M i0 ∨ Z = nz (T i0) := by
  rcases core_dichotomy hS hv i0 Z (le_sup_left.trans hXZ) (le_sup_right.trans hXZ) hZ with h | h
  · left
    refine le_antisymm ?_ hXZ
    intro x hx
    obtain ⟨m, hm, ν, hν, rfl⟩ := exists_mul_M hS hv.2.1 x
    have hνH : ν ∈ nz (T i0) := hS.N_le_nz i0 hν
    have hmH : m ∈ nz (T i0) := by
      have := mul_mem (hZ hx) (inv_mem hνH)
      simpa using this
    have hmZ : m ∈ Z := hXZ (le_sup_left (a := M ⊓ nz (T i0)) ⟨hm, hmH⟩)
    have hνZ : ν ∈ Z := by
      have := mul_mem (inv_mem hmZ) hx
      simpa using this
    obtain ⟨τ, hτ, c, hc, rfl⟩ := hS.exists_mul i0 hν
    have hcZ : c ∈ Z := hXZ (le_sup_right (b := Subgroup.centralizer (T i0 : Set G)) hc)
    have hτZ : τ ∈ Z := by
      have := mul_mem hνZ (inv_mem hcZ)
      simpa using this
    have hτM : τ ∈ M := by
      have : τ ∈ Z ⊓ T i0 := ⟨hτZ, hτ⟩
      rw [h] at this
      exact this.1
    have e : m * (τ * c) = (m * τ) * c := by group
    rw [e]
    exact mul_mem (mul_mem (le_sup_left (b := Subgroup.centralizer (T i0 : Set G)) ⟨hm, hmH⟩)
      (le_sup_left (b := Subgroup.centralizer (T i0 : Set G)) ⟨hτM, Subgroup.le_normalizer hτ⟩))
      (Subgroup.mem_sup_right hc)
  · right; exact le_antisymm hZ h

theorem cj_eq_of_mem_nz {T0 : Subgroup G} {m : G} (hm : m ∈ nz T0) : cjSub m T0 = T0 := by
  ext x
  rw [mem_cj]
  have := (mem_nz_iff (inv_mem hm) (t := x))
  simpa using this.symm

theorem card_cj (g : G) (H : Subgroup G) : Nat.card (cjSub g H) = Nat.card H :=
  (Nat.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv).symm

theorem card_conj_le (T0 R : Subgroup G) :
    Nat.card {B : Subgroup G // ∃ τ ∈ T0, B = cjSub τ R} ≤ (R.subgroupOf T0).index := by
  let f : T0 ⧸ R.subgroupOf T0 → {B : Subgroup G // ∃ τ ∈ T0, B = cjSub τ R} :=
    Quotient.lift (fun τ : T0 => (⟨cjSub τ R, τ, τ.2, rfl⟩ : {B : Subgroup G // ∃ τ ∈ T0,
        B = cjSub τ R}))
      (fun a b hab => by
        have h := QuotientGroup.leftRel_apply.1 hab
        rw [Subgroup.mem_subgroupOf] at h
        apply Subtype.ext
        show cjSub (a : G) R = cjSub (b : G) R
        have hb : (b : G) = a * (a⁻¹ * b : T0) := by simp
        rw [hb, ← cj_cj]
        congr 1
        ext x
        rw [mem_cj]
        simpa using (mem_iff_conj_mem (M := R) h (x := x)).symm)
  have hf : Function.Surjective f := by
    rintro ⟨B, τ, hτ, rfl⟩
    exact ⟨QuotientGroup.mk ⟨τ, hτ⟩, rfl⟩
  exact Nat.card_le_card_of_surjective f hf

/-- `[G:M] · |M ⊓ N| = |N|` when `M ⊔ N = ⊤` and `N ⊴ G`. -/
theorem index_mul_card_inf' (N M : Subgroup G) [N.Normal] (h : M ⊔ N = ⊤) :
    M.index * Nat.card (M ⊓ N : Subgroup G) = Nat.card N := by
  have a := Subgroup.card_mul_index M
  have b := Subgroup.card_mul_index N
  have c : N.relIndex M = N.index := by
    rw [← Subgroup.relIndex_top_right, ← h, Subgroup.relIndex_sup_right]
  have d := Subgroup.relIndex_mul_card (H := N) (K := M)
  rw [c, inf_comm] at d
  have hN := Nat.card_pos (α := N)
  have hi : 0 < N.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have : N.index * (M.index * Nat.card (M ⊓ N : Subgroup G)) = N.index * Nat.card N := by
    calc _ = (N.index * Nat.card (M ⊓ N : Subgroup G)) * M.index := by ring
      _ = Nat.card M * M.index := by rw [d]
      _ = Nat.card N * N.index := by rw [a, b]
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_left hi this

theorem card_R_eq (hS : NonabSetup N T) (hMN : M ⊔ N = ⊤) (i0 i : Fin n) :
    Nat.card (M ⊓ T i : Subgroup G) = Nat.card (M ⊓ T i0 : Subgroup G) := by
  obtain ⟨m, hm, hmT⟩ := exists_mem_conj hS hMN i0 i
  rw [← hmT, ← cj_inf_of_mem hm, card_cj]

theorem index_pow_le (hS : NonabSetup N T) (hv : ValidM N T M) (i0 : Fin n) :
    ((M ⊓ T i0).subgroupOf (T i0)).index ^ n ≤ M.index := by
  obtain ⟨hMc, hMN, hbot, hprod⟩ := hv
  haveI := hS.normal
  set R := M ⊓ T i0 with hR
  have h1 := index_mul_card_inf' N M hMN
  have hD : Nat.card (M ⊓ N : Subgroup G) ≤ Nat.card R ^ n := by
    rw [hprod]
    refine le_trans (card_iSup_le_prod_cp (fun i => M ⊓ T i) ?_) ?_
    · intro i j hij x hx y hy
      exact hS.comm i j hij x hx.2 y hy.2
    · rw [Finset.prod_congr rfl (fun i _ => card_R_eq hS hMN i0 i)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact le_rfl
  have hN : Nat.card N = Nat.card (T i0) ^ n := by
    have hTi : ∀ i, Nat.card (T i) = Nat.card (T i0) := fun i => by
      obtain ⟨g, hg⟩ := hS.exists_conj i0 i
      rw [← hg, card_cj]
    rw [hS.card_eq, Finset.prod_congr rfl (fun i _ => hTi i)]
    simp
  have hT : Nat.card (T i0) = Nat.card R * (R.subgroupOf (T i0)).index := by
    rw [← Subgroup.card_mul_index (R.subgroupOf (T i0))]
    congr 1
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hRpos : 0 < Nat.card R := Nat.card_pos
  have key : M.index * Nat.card R ^ n ≥ ((R.subgroupOf (T i0)).index ^ n) * Nat.card R ^ n := by
    calc M.index * Nat.card R ^ n ≥ M.index * Nat.card (M ⊓ N : Subgroup G) :=
          Nat.mul_le_mul_left _ hD
      _ = Nat.card (T i0) ^ n := by rw [h1, hN]
      _ = _ := by rw [hT, mul_pow, mul_comm]
  exact Nat.le_of_mul_le_mul_right key (pow_pos hRpos n)

end Core

section Final

variable {G : Type u} [Group G] [Finite G] {n : ℕ} {N : Subgroup G} {T : Fin n → Subgroup G}
  {M : Subgroup G}

theorem isCoatom_map_of_ker_le {H A : Type*} [Group H] [Group A] {π : H →* A}
    (hπ : Function.Surjective π) {X : Subgroup H} (hX : IsCoatom X) (hk : π.ker ≤ X) :
    IsCoatom (X.map π) := by
  have hc : (X.map π).comap π = X := Subgroup.comap_map_eq_self hk
  refine ⟨fun h => hX.1 ?_, fun Z hZ => ?_⟩
  · rw [← hc, h, Subgroup.comap_top]
  · have h1 : X ≤ Z.comap π := by
      rw [← hc]; exact Subgroup.comap_mono hZ.le
    have h2 : X ≠ Z.comap π := by
      intro h
      rw [h, Subgroup.map_comap_eq_self_of_surjective hπ] at hZ
      exact lt_irrefl _ hZ
    have h3 := hX.2 _ (lt_of_le_of_ne h1 h2)
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ Z, h3, Subgroup.map_top_of_surjective _ hπ]

theorem isCoatom_Xsub (hS : NonabSetup N T) (hv : ValidM N T M) (i0 : Fin n) :
    IsCoatom ((Xsub T M i0).subgroupOf (nz (T i0))) := by
  have hX := Xsub_inf hS hv i0
  refine ⟨fun h => ?_, fun Z' hZ' => ?_⟩
  · apply T_not_le hS hv.1 hv.2.1 i0
    intro x hx
    have : (⟨x, Subgroup.le_normalizer hx⟩ : nz (T i0)) ∈ (Xsub T M i0).subgroupOf (nz (T i0)) := by
      rw [h]; trivial
    have h2 : x ∈ Xsub T M i0 ⊓ T i0 := ⟨this, hx⟩
    rw [hX] at h2
    exact h2.1
  · set Z := Z'.map (nz (T i0)).subtype with hZ
    have hXZ : Xsub T M i0 ≤ Z := by
      intro x hx
      exact ⟨⟨x, Xsub_le T M i0 hx⟩, hZ'.le hx, rfl⟩
    have hZH : Z ≤ nz (T i0) := by
      rintro _ ⟨y, -, rfl⟩; exact y.2
    rcases Xsub_ge hS hv i0 Z hXZ hZH with h | h
    · exfalso
      apply hZ'.not_ge
      intro y hy
      have : (y : G) ∈ Z := ⟨y, hy, rfl⟩
      rw [h] at this
      exact this
    · rw [eq_top_iff]
      intro y _
      have : (y : G) ∈ Z := by rw [h]; exact y.2
      obtain ⟨y', hy', hyy⟩ := this
      have : y' = y := Subtype.ext hyy
      rwa [← this]

theorem H_decomp (hS : NonabSetup N T) (hMN : M ⊔ N = ⊤) (i0 : Fin n) {h : G}
    (hh : h ∈ nz (T i0)) :
    ∃ m ∈ M, m ∈ nz (T i0) ∧ ∃ τ ∈ T i0, ∃ c ∈ Subgroup.centralizer (T i0 : Set G),
      h = m * τ * c := by
  obtain ⟨m, hm, ν, hν, rfl⟩ := exists_mul_M hS hMN h
  have hνH : ν ∈ nz (T i0) := hS.N_le_nz i0 hν
  have hmH : m ∈ nz (T i0) := by
    have := mul_mem hh (inv_mem hνH)
    simpa using this
  obtain ⟨τ, hτ, c, hc, rfl⟩ := hS.exists_mul i0 hν
  exact ⟨m, hm, hmH, τ, hτ, c, hc, by group⟩

theorem relIndex_Xsub_le (hS : NonabSetup N T) (M : Subgroup G) (i0 : Fin n) :
    (Xsub T M i0).relIndex (nz (T i0)) ≤ M.index := by
  have h1 : ((M ⊓ nz (T i0)).relIndex (nz (T i0))) ≠ 0 := Subgroup.index_ne_zero_of_finite
  calc (Xsub T M i0).relIndex (nz (T i0)) ≤ (M ⊓ nz (T i0)).relIndex (nz (T i0)) :=
        Subgroup.relIndex_le_of_le_left le_sup_left h1
    _ = M.relIndex (nz (T i0)) := Subgroup.inf_relIndex_right _ _
    _ ≤ M.relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top Subgroup.index_ne_zero_of_finite
    _ = M.index := Subgroup.relIndex_top_right _

theorem cj_eq_of_mem_centralizer {R T0 : Subgroup G} (hR : R ≤ T0) {c : G}
    (hc : c ∈ Subgroup.centralizer (T0 : Set G)) : cjSub c R = R := by
  have comm : ∀ y ∈ T0, y * c = c * y := fun y hy => (Subgroup.mem_centralizer_iff.1 hc) y hy
  ext x
  rw [mem_cj]
  constructor
  · intro hx
    have hy := comm _ (hR hx)
    have e1 : c * (c⁻¹ * x * c) = x * c := by group
    rw [e1] at hy
    have : c⁻¹ * x * c = x := mul_right_cancel hy
    rwa [this] at hx
  · intro hx
    have hy := comm _ (hR hx)
    have : c⁻¹ * x * c = x := by
      calc c⁻¹ * x * c = c⁻¹ * (x * c) := by group
        _ = x := by rw [hy]; group
    rwa [this]

theorem cj_inj {g : G} {A B : Subgroup G} (h : cjSub g A = cjSub g B) : A = B := by
  have := congrArg (cjSub g⁻¹) h
  rwa [cj_cj, cj_cj, inv_mul_cancel, cj_one, cj_one] at this

theorem conj_form (hS : NonabSetup N T) (hv : ValidM N T M) (i0 i : Fin n) (g : G)
    (hg : cjSub g (T i0) = T i) :
    ∃ τ ∈ T i0, cjSub g⁻¹ (M ⊓ T i) = cjSub τ (M ⊓ T i0) := by
  obtain ⟨m, hm, hmT⟩ := exists_mem_conj hS hv.2.1 i0 i
  have hMT : M ⊓ T i = cjSub m (M ⊓ T i0) := by rw [cj_inf_of_mem hm, hmT]
  rw [hMT, cj_cj]
  have hh : g⁻¹ * m ∈ nz (T i0) := by
    apply mem_nz_of_cj_eq
    rw [← cj_cj, hmT, ← hg, cj_cj, inv_mul_cancel, cj_one]
  obtain ⟨m'', hm'', ν, hν, hmν⟩ := exists_mul_M hS hv.2.1 (g⁻¹ * m)⁻¹
  have hνH : ν ∈ nz (T i0) := hS.N_le_nz i0 hν
  have hm''H : m'' ∈ nz (T i0) := by
    have := mul_mem (inv_mem hh) (inv_mem hνH)
    rw [hmν] at this
    simpa using this
  have e : g⁻¹ * m = ν⁻¹ * m''⁻¹ := by
    have := congrArg (·⁻¹) hmν
    simpa using this
  obtain ⟨τ, hτ, c, hc, hτc⟩ := hS.exists_mul i0 (inv_mem hν)
  refine ⟨τ, hτ, ?_⟩
  rw [e, hτc, ← cj_cj, ← cj_cj, cj_inf_of_mem (inv_mem hm''), cj_eq_of_mem_nz (inv_mem hm''H),
    cj_eq_of_mem_centralizer (inf_le_right) hc]

end Final

theorem card_prodType_le (hM : MaxSubgroupGrowthASWeak.{u}) :
    ∃ K : ℕ, ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) (n : ℕ) (T : Fin n → Subgroup G),
      NonabSetup N T → ∀ e : ℕ,
      Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ ⊥ ∧ IsProdType N T M ∧
        M.index = e} ≤ e ^ K := by
  obtain ⟨C, hC⟩ := hM
  refine ⟨C + 3, fun G _ _ N n T hS e => ?_⟩
  by_cases he : e ≤ 1
  · have : IsEmpty {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ ⊥ ∧ IsProdType N T M ∧
        M.index = e} := by
      refine ⟨fun ⟨M, hM', _, _, _, hi⟩ => ?_⟩
      have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have : M.index = 1 := by omega
      exact hM'.1 (Subgroup.index_eq_one.1 this)
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  have he2 : 2 ≤ e := by omega
  have hn3 := hS.three_le
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨A, _, _, π, S, hsurj, hker, hAS, hSmap⟩ :=
    exists_AS (T i0) (hS.simple i0) (hS.nonab_factor i0)
  let V := {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ ⊥ ∧ IsProdType N T M ∧
        M.index = e}
  have hVv : ∀ M : V, ValidM N T M.1 := fun M => ⟨M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2.1⟩
  let f : V → Subgroup A := fun M => ((Xsub T M.1 i0).subgroupOf (nz (T i0))).map π
  let Ys : Set (Subgroup A) := {Y | IsCoatom Y ∧ Y ⊔ S = ⊤ ∧ Y.index ≤ e}
  have hkerle : ∀ M : V, π.ker ≤ (Xsub T M.1 i0).subgroupOf (nz (T i0)) := by
    intro M x hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_subgroupOf]
    exact Subgroup.mem_sup_right ((hker x).1 hx)
  have hf : ∀ M : V, f M ∈ Ys := by
    intro M
    have hv := hVv M
    refine ⟨isCoatom_map_of_ker_le hsurj (isCoatom_Xsub hS hv i0) (hkerle M), ?_, ?_⟩
    · rw [hSmap, ← Subgroup.map_sup]
      have : (Xsub T M.1 i0).subgroupOf (nz (T i0)) ⊔ (T i0).subgroupOf (nz (T i0)) = ⊤ := by
        rw [eq_top_iff]
        intro h _
        obtain ⟨m, hm, hmH, τ, hτ, c, hc, hh⟩ := H_decomp hS hv.2.1 i0 h.2
        have h1 : (⟨m, hmH⟩ : nz (T i0)) ∈ (Xsub T M.1 i0).subgroupOf (nz (T i0)) :=
          Subgroup.mem_sup_left ⟨hm, hmH⟩
        have h2 : (⟨τ, Subgroup.le_normalizer hτ⟩ : nz (T i0)) ∈
            (T i0).subgroupOf (nz (T i0)) := hτ
        have h3 : (⟨c, centralizer_le_nz _ hc⟩ : nz (T i0)) ∈
            (Xsub T M.1 i0).subgroupOf (nz (T i0)) := Subgroup.mem_sup_right hc
        have := mul_mem (mul_mem (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2))
          (Subgroup.mem_sup_left h3)
        convert this using 1
        exact Subtype.ext hh
      rw [this, Subgroup.map_top_of_surjective _ hsurj]
    · rw [Subgroup.index_map_eq _ hsurj (hkerle M)]
      exact (relIndex_Xsub_le hS M.1 i0).trans M.2.2.2.2.2.le
  -- fibres
  have hfib : ∀ Y, Nat.card {M : V // f M = Y} ≤ e := by
    intro Y
    rcases isEmpty_or_nonempty {M : V // f M = Y} with hemp | ⟨⟨M0, hM0⟩⟩
    · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
    set R := M0.1 ⊓ T i0 with hR
    have hsame : ∀ M : {M : V // f M = Y}, M.1.1 ⊓ T i0 = R := by
      intro M
      have h1 : f M.1 = f M0 := M.2.trans hM0.symm
      have h2 : (Xsub T M.1.1 i0).subgroupOf (nz (T i0)) =
          (Xsub T M0.1 i0).subgroupOf (nz (T i0)) := by
        have := congrArg (fun Z => Z.comap π) h1
        simpa only [f, Subgroup.comap_map_eq_self (hkerle _)] using this
      rw [Subgroup.subgroupOf_inj, inf_eq_left.2 (Xsub_le T _ i0),
        inf_eq_left.2 (Xsub_le T _ i0)] at h2
      calc M.1.1 ⊓ T i0 = Xsub T M.1.1 i0 ⊓ T i0 := (Xsub_inf hS (hVv M.1) i0).symm
        _ = Xsub T M0.1 i0 ⊓ T i0 := by rw [h2]
        _ = R := Xsub_inf hS (hVv M0) i0
    choose gtr hgtr using fun i => hS.exists_conj i0 i
    let Conj := {B : Subgroup G // ∃ τ ∈ T i0, B = cjSub τ R}
    let F : {M : V // f M = Y} → (Fin n → Conj) := fun M i =>
      ⟨cjSub (gtr i)⁻¹ (M.1.1 ⊓ T i), by
        obtain ⟨τ, hτ, h⟩ := conj_form hS (hVv M.1) i0 i (gtr i) (hgtr i)
        exact ⟨τ, hτ, by rw [h, ← hsame M]⟩⟩
    have hFinj : Function.Injective F := by
      intro M M' h
      have hi : ∀ i, M.1.1 ⊓ T i = M'.1.1 ⊓ T i := by
        intro i
        have := congrFun h i
        exact cj_inj (congrArg Subtype.val this)
      have hD : M.1.1 ⊓ N = M'.1.1 ⊓ N := by
        rw [(hVv M.1).2.2.2, (hVv M'.1).2.2.2]
        exact iSup_congr hi
      have hMM : M.1.1 = M'.1.1 := by
        rw [M_eq_nz hS (hVv M.1).1 (hVv M.1).2.1 (hVv M.1).2.2.1,
          M_eq_nz hS (hVv M'.1).1 (hVv M'.1).2.1 (hVv M'.1).2.2.1, hD]
      exact Subtype.ext (Subtype.ext hMM)
    calc Nat.card {M : V // f M = Y} ≤ Nat.card (Fin n → Conj) :=
          Nat.card_le_card_of_injective F hFinj
      _ = Nat.card Conj ^ n := by rw [Nat.card_fun]; simp
      _ ≤ ((R.subgroupOf (T i0)).index) ^ n :=
          Nat.pow_le_pow_left (card_conj_le (T i0) R) n
      _ ≤ M0.1.index := index_pow_le hS (hVv M0) i0
      _ = e := M0.2.2.2.2.2
  -- the maximal subgroups of the almost simple group
  have hYs : Nat.card Ys ≤ e ^ C * (e + 1) := by
    have := card_le_mul_of_fibres (fun Y : Ys => Y.1.index) (↑(Finset.range (e + 1)) : Set ℕ)
      (fun Y => by simpa [Nat.lt_succ_iff] using Y.2.2.2) (e ^ C) (fun t => ?_)
    · simpa [Nat.card_eq_fintype_card] using this
    · rcases isEmpty_or_nonempty {Y : Ys // Y.1.index = t} with hemp | ⟨⟨Y0, hY0⟩⟩
      · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
      · have ht : t ≤ e := hY0 ▸ Y0.2.2.2
        refine le_trans ?_ (Nat.pow_le_pow_left ht C)
        refine le_trans (Nat.card_le_card_of_injective
          (fun Y : {Y : Ys // Y.1.index = t} =>
            (⟨Y.1.1, Y.1.2.1, Y.1.2.2.1, Y.2⟩ :
              {M : Subgroup A // IsCoatom M ∧ M ⊔ S = ⊤ ∧ M.index = t})) ?_) (hC A S hAS t)
        intro a b hab
        have h := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext h)
  have hmain := card_le_mul_of_fibres f Ys hf e hfib
  have hfin : Nat.card V ≤ e * (e ^ C * (e + 1)) := hmain.trans (Nat.mul_le_mul_left _ hYs)
  have h2 : e + 1 ≤ e ^ 2 := by
    have : 2 * e ≤ e * e := Nat.mul_le_mul_right e he2
    rw [pow_two]; omega
  have h3 : e * (e ^ C * (e + 1)) ≤ e * (e ^ C * e ^ 2) :=
    Nat.mul_le_mul_left e (Nat.mul_le_mul_left _ h2)
  have h4 : e * (e ^ C * e ^ 2) = e ^ (C + 3) := by ring
  exact le_trans hfin (le_trans h3 (le_of_eq h4))

end NikolovSegal.RelComm
