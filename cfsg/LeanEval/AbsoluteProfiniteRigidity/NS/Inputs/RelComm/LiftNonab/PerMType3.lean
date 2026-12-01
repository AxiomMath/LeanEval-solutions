module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Blocks
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.UnionBound
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.SubdirectDep
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.BlockModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Type 3 (`D = M ⊓ N` a single diagonal, `n ≥ 3`): the per-`M` bound with `β = id` -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u


/-- `[G:M] · |M ⊓ N| = |N|` when `M ⊔ N = ⊤` and `N ⊴ G`. -/
theorem index_mul_card_inf {G : Type u} [Group G] [Finite G] (N M : Subgroup G) [N.Normal]
    (h : M ⊔ N = ⊤) : M.index * Nat.card (M ⊓ N : Subgroup G) = Nat.card N := by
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

/-- `card_conj_mem_eq` with the centraliser of `y' = b⁻¹ y b` instead of that of `y`. -/
theorem card_conj_mem_eq' {G : Type u} [Group G] [Finite G] (N M : Subgroup G) [N.Normal] (y : G)
    (b : N) (hb : ((b : G))⁻¹ * y * (b : G) ∈ M) :
    Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} =
      Nat.card {c : N // (c : G) * ((b : G)⁻¹ * y * b) = ((b : G)⁻¹ * y * b) * (c : G)} *
        Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * ((b : G)⁻¹ * y * b)⁻¹ * (n : G) *
          ((b : G)⁻¹ * y * b)) ∧ z ∈ M} := by
  rw [card_conj_mem_eq N M y b hb]
  congr 1
  set y' : G := (b : G)⁻¹ * y * (b : G) with hy'
  refine Nat.card_congr (Equiv.subtypeEquiv
      ⟨fun c => b⁻¹ * c * b, fun c => b * c * b⁻¹, fun c => by group, fun c => by group⟩ fun c => ?_)
  have e1 : (((b⁻¹ * c * b : N) : G)) * y' = (b : G)⁻¹ * ((c : G) * y) * b := by
    simp only [hy', Subgroup.coe_mul, Subgroup.coe_inv]; group
  have e2 : y' * (((b⁻¹ * c * b : N) : G)) = (b : G)⁻¹ * (y * (c : G)) * b := by
    simp only [hy', Subgroup.coe_mul, Subgroup.coe_inv]; group
  show _ ↔ ((b⁻¹ * c * b : N) : G) * y' = y' * ((b⁻¹ * c * b : N) : G)
  rw [e1, e2]; simp

theorem blockSub_id {G : Type u} [Group G] {n : ℕ} (T : Fin n → Subgroup G) (c : Fin n) :
    blockSub T (id : Fin n → Fin n) c = T c := by
  unfold blockSub
  simp

theorem conj_mem_of_perm {G : Type u} [Group G] {n : ℕ} {T : Fin n → Subgroup G} {y' : G}
    {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ c, (T c).map (MulAut.conj y').toMonoidHom = T (σ c)) (s : Fin n) (x : G)
    (hx : x ∈ T (σ s)) : y'⁻¹ * x * y' ∈ T s := by
  rw [← hσ s] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have e : y'⁻¹ * ((MulAut.conj y').toMonoidHom u) * y' = u := by
    show y'⁻¹ * (y' * u * y'⁻¹) * y' = u
    group
  rw [e]; exact hu

theorem card_commutators_le_inf {G : Type u} [Group G] [Finite G] (N M : Subgroup G) [N.Normal]
    (y' : G) :
    Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M} ≤
      Nat.card (M ⊓ N : Subgroup G) := by
  have hN : ∀ z : G, (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') → z ∈ N := by
    rintro z ⟨n, hn⟩
    have h := Subgroup.Normal.conj_mem inferInstance (n : G) n.2 y'⁻¹
    have h2 := N.mul_mem (N.inv_mem n.2) h
    have e : z = ((n : G))⁻¹ * (y'⁻¹ * (n : G) * y'⁻¹⁻¹) := by rw [hn]; group
    rw [e]; exact h2
  exact Nat.card_le_card_of_injective
    (fun z => (⟨z.1, z.2.2, hN z.1 z.2.1⟩ : (M ⊓ N : Subgroup G)))
    fun a b h => Subtype.ext (by
      have := congrArg (fun x : (M ⊓ N : Subgroup G) => (x : G)) h
      exact this)

/-- Crude bound: `|C_N(y')| · |[N,y'] ∩ M| ≤ |T|^(p+1)`. -/
theorem type3_crude {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ}
    {T : Fin n → Subgroup G} (hS : NonabSetup N T) (M : Subgroup G) (t : ℕ)
    (ht : ∀ i, Nat.card (T i) = t) (hD : Nat.card (M ⊓ N : Subgroup G) = t)
    (y' : G) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ c, (T c).map (MulAut.conj y').toMonoidHom = T (σ c)) :
    haveI := hS.normal
    Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
      Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M} ≤
        t ^ (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) + 1) := by
  haveI := hS.normal
  have key := card_comm_mul_card_commutators_le T (fun _ => (⊥ : Subgroup G)) N ⊥
    (fun s => bot_le) (fun s t h => hS.comm s t h) hS.iSup_eq (by rw [hS.card_eq])
    (by simp) σ y' (conj_mem_of_perm hσ) 1 (fun s => by simp)
    (fun s x hx => by
      rw [Subgroup.mem_bot] at hx ⊢; subst hx; group)
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ) with hQ
  have hfp : (∏ᶠ c : Q, Nat.card (T (c.out))) = t ^ Nat.card Q := by
    haveI : Fintype Q := Fintype.ofFinite Q
    rw [finprod_eq_prod_of_fintype]
    simp [ht, Nat.card_eq_fintype_card]
  rw [hfp, one_pow, mul_one] at key
  have hpos : 0 < Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧
      z ∈ (⊥ : Subgroup G)} := by
    haveI : Nonempty {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧
      z ∈ (⊥ : Subgroup G)} := ⟨⟨1, ⟨1, by simp⟩, one_mem _⟩⟩
    exact Nat.card_pos
  have h1 : Nat.card {c : N // (c : G) * y' = y' * (c : G)} ≤ t ^ Nat.card Q :=
    le_trans (Nat.le_mul_of_pos_right _ hpos) key
  have h2 := card_commutators_le_inf N M y'
  rw [hD] at h2
  rw [pow_succ]
  exact Nat.mul_le_mul h1 h2


theorem conj_mem_iSup {ι : Sort*} {G : Type u} [Group G] (K : Subgroup G) (S : ι → Subgroup G)
    (g : G) (h : ∀ i, ∀ x ∈ S i, g⁻¹ * x * g ∈ K) : ∀ x ∈ (⨆ i, S i), g⁻¹ * x * g ∈ K := by
  intro x hx
  refine Subgroup.iSup_induction S (C := fun x => g⁻¹ * x * g ∈ K) hx
    (fun i x hx => h i x hx) (by simp) (fun x y hx hy => ?_)
  have : g⁻¹ * (x * y) * g = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
  rw [this]; exact K.mul_mem hx hy

theorem prod_ite_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s) (t : ℕ) :
    ∏ x ∈ s, (if x = a then 1 else t) = t ^ (s.card - 1) := by
  rw [← Finset.mul_prod_erase s _ ha, if_pos rfl, one_mul,
    Finset.prod_congr rfl (g := fun _ => t) (fun x hx => if_neg (Finset.ne_of_mem_erase hx)),
    Finset.prod_const, Finset.card_erase_of_mem ha]

/-- The product of all the factors except `T i0`. -/
def restSub {G : Type u} [Group G] {n : ℕ} (T : Fin n → Subgroup G) (i0 : Fin n) : Subgroup G :=
  ⨆ j, ⨆ (_ : j ≠ i0), T j

section Fixed

variable {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ} {T : Fin n → Subgroup G}

theorem restSub_le (hS : NonabSetup N T) (i0 : Fin n) : restSub T i0 ≤ N :=
  iSup₂_le fun j _ => hS.le j

theorem comm_restSub (hS : NonabSetup N T) (i0 : Fin n) {x : G} (hx : x ∈ T i0) {c : G}
    (hc : c ∈ restSub T i0) : x * c = c * x := by
  have h : restSub T i0 ≤ Subgroup.centralizer (T i0 : Set G) :=
    iSup₂_le fun j hj x hx => Subgroup.mem_centralizer_iff.2 fun h hh =>
      hS.comm i0 j (Ne.symm hj) h hh x hx
  exact Subgroup.mem_centralizer_iff.1 (h hc) x hx

theorem inf_restSub (hS : NonabSetup N T) (i0 : Fin n) : T i0 ⊓ restSub T i0 = ⊥ := by
  haveI := hS.simple i0
  let H : Subgroup (T i0) := (T i0 ⊓ restSub T i0).subgroupOf (T i0)
  haveI : H.Normal := ⟨fun h hh g => by
    have hh' : (h : G) ∈ restSub T i0 := (Subgroup.mem_subgroupOf.1 hh).2
    have : (g : G) * h = h * g := comm_restSub hS i0 g.2 hh'
    have e : g * h * g⁻¹ = h := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [this]; group
    rw [e]; exact hh⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h | h
  · rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hx.1⟩ : T i0) ∈ H := Subgroup.mem_subgroupOf.2 hx
    rw [h, Subgroup.mem_bot] at this
    have := congrArg Subtype.val this
    simpa using this
  · exfalso
    apply hS.nonab_factor i0
    refine ⟨⟨fun a b => ?_⟩⟩
    have hb : (b : G) ∈ restSub T i0 :=
      (Subgroup.mem_subgroupOf.1 (show b ∈ H by rw [h]; trivial)).2
    exact Subtype.ext (comm_restSub hS i0 a.2 hb)

theorem uniq_decomp (hS : NonabSetup N T) (i0 : Fin n) {a a' c c' : G} (ha : a ∈ T i0)
    (ha' : a' ∈ T i0) (hc : c ∈ restSub T i0) (hc' : c' ∈ restSub T i0) (h : a * c = a' * c') :
    a = a' ∧ c = c' := by
  have h1 : a'⁻¹ * a = c' * c⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * c) * c⁻¹ := by group
      _ = c' * c⁻¹ := by rw [h]; group
  have hm : a'⁻¹ * a ∈ T i0 ⊓ restSub T i0 :=
    ⟨(T i0).mul_mem ((T i0).inv_mem ha') ha, h1 ▸ (restSub T i0).mul_mem hc' ((restSub T i0).inv_mem hc)⟩
  rw [inf_restSub hS i0, Subgroup.mem_bot] at hm
  have haa : a = a' := by
    have : a = a' * (a'⁻¹ * a) := by group
    rw [this, hm, mul_one]
  subst haa
  exact ⟨rfl, mul_left_cancel h⟩

theorem mem_decomp (hS : NonabSetup N T) (i0 : Fin n) {x : G} (hx : x ∈ N) :
    ∃ a ∈ T i0, ∃ c ∈ restSub T i0, x = a * c := by
  let K : Subgroup G :=
    { carrier := {x | ∃ a ∈ T i0, ∃ c ∈ restSub T i0, x = a * c}
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, c, hc, rfl⟩ ⟨a', ha', c', hc', rfl⟩
        refine ⟨a * a', mul_mem ha ha', c * c', mul_mem hc hc', ?_⟩
        have := comm_restSub hS i0 ha' hc
        calc a * c * (a' * c') = a * (c * a') * c' := by group
          _ = a * (a' * c) * c' := by rw [this]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨a, ha, c, hc, rfl⟩
        refine ⟨a⁻¹, inv_mem ha, c⁻¹, inv_mem hc, ?_⟩
        have := comm_restSub hS i0 (inv_mem ha) (inv_mem hc)
        rw [mul_inv_rev, this] }
  have hle : N ≤ K := by
    rw [← hS.iSup_eq]
    refine iSup_le fun j y hy => ?_
    by_cases hj : j = i0
    · subst hj; exact ⟨y, hy, 1, one_mem _, by simp⟩
    · exact ⟨1, one_mem _, y, (show T j ≤ restSub T i0 from le_iSup₂_of_le j hj le_rfl) hy, by simp⟩
  exact hle hx

theorem card_restSub (hS : NonabSetup N T) (i0 : Fin n) (t : ℕ) (ht : ∀ i, Nat.card (T i) = t) :
    Nat.card (restSub T i0) = t ^ (n - 1) := by
  have hmem : ∀ (p : T i0 × restSub T i0), (p.1 : G) * p.2 ∈ N :=
    fun p => N.mul_mem (hS.le i0 p.1.2) (restSub_le hS i0 p.2.2)
  have hbij : Function.Bijective (fun p : T i0 × restSub T i0 => (⟨p.1 * p.2, hmem p⟩ : N)) := by
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ ⟨⟨a', ha'⟩, ⟨c', hc'⟩⟩ h
      have h' : a * c = a' * c' := congrArg Subtype.val h
      obtain ⟨h1, h2⟩ := uniq_decomp hS i0 ha ha' hc hc' h'
      subst h1; subst h2; rfl
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, c, hc, rfl⟩ := mem_decomp hS i0 hx
      exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), rfl⟩
  have h1 := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [Nat.card_prod, ht i0] at h1
  have h2 : Nat.card N = t ^ n := by
    rw [hS.card_eq]; simp [ht]
  have hn : 1 ≤ n := by have := hS.three_le; omega
  have htpos : 0 < t := by rw [← ht i0]; exact Nat.card_pos
  have h3 : t * Nat.card (restSub T i0) = t * t ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← h2, ← h1]
  exact Nat.eq_of_mul_eq_mul_left htpos h3


theorem comm_mem_normal {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (nn : N) (y' : G) :
    ((nn : G))⁻¹ * y'⁻¹ * (nn : G) * y' ∈ N := by
  have h := Subgroup.Normal.conj_mem inferInstance (nn : G) nn.2 y'⁻¹
  have h2 := N.mul_mem (N.inv_mem nn.2) h
  have e : ((nn : G))⁻¹ * y'⁻¹ * (nn : G) * y' = ((nn : G))⁻¹ * (y'⁻¹ * (nn : G) * y'⁻¹⁻¹) := by
    group
  rw [e]; exact h2

/-- Fixed-factor bound: if `y'` fixes the factor `T i0` then
`|C_N(y')| · |[N,y'] ∩ M| ≤ |T|^p`. -/
theorem type3_fixed {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ}
    {T : Fin n → Subgroup G} (hS : NonabSetup N T) (M : Subgroup G) (t : ℕ)
    (ht : ∀ i, Nat.card (T i) = t) (i0 : Fin n)
    (hinj : (M ⊓ N) ⊓ restSub T i0 = ⊥)
    (y' : G) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ c, (T c).map (MulAut.conj y').toMonoidHom = T (σ c)) (hfix : σ i0 = i0) :
    haveI := hS.normal
    Nat.card {c : N // (c : G) * y' = y' * (c : G)} *
      Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M} ≤
        t ^ (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  classical
  haveI := hS.normal
  set R0 := restSub T i0 with hR0
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ) with hQ
  have hconjT : ∀ x ∈ T i0, y'⁻¹ * x * y' ∈ T i0 := fun x hx =>
    conj_mem_of_perm hσ i0 x (by rw [hfix]; exact hx)
  have hconjR : ∀ x ∈ R0, y'⁻¹ * x * y' ∈ R0 := by
    refine conj_mem_iSup R0 _ y' (fun j => conj_mem_iSup R0 _ y' (fun hj x hx => ?_))
    have hs : σ (σ.symm j) = j := σ.apply_symm_apply j
    have hsne : σ.symm j ≠ i0 := by
      intro h; apply hj; rw [← hs, h, hfix]
    have := conj_mem_of_perm hσ (σ.symm j) x (by rw [hs]; exact hx)
    exact (show T (σ.symm j) ≤ R0 from le_iSup₂_of_le (σ.symm j) hsne le_rfl) this
  -- the commuting product model for `R0`
  let A : Fin n → Subgroup G := fun s => if s = i0 then ⊥ else T s
  have hAle : ∀ s, A s ≤ T s := fun s => by
    by_cases h : s = i0 <;> simp [A, h]
  have hAcard : ∀ s, Nat.card (A s) = if s = i0 then 1 else t := fun s => by
    by_cases h : s = i0 <;> simp [A, h, ht]
  have hN0 : (⨆ s, A s) = R0 := by
    refine le_antisymm (iSup_le fun s => ?_) (iSup₂_le fun j hj => ?_)
    · by_cases h : s = i0
      · simp [A, h]
      · exact (show T s ≤ R0 from le_iSup₂_of_le s h le_rfl).trans' (hAle s)
    · exact le_iSup_of_le j (show T j ≤ A j by simp [A, hj])
  have hcardA : Nat.card R0 = ∏ s, Nat.card (A s) := by
    rw [hR0, card_restSub hS i0 t ht]
    simp only [hAcard]
    rw [prod_ite_one Finset.univ i0 (Finset.mem_univ _) t]
    simp
  have hAmono : ∀ s, ∀ x ∈ A (σ s), y'⁻¹ * x * y' ∈ A s := by
    intro s x hx
    by_cases hs : s = i0
    · subst hs
      have : A (σ s) = ⊥ := by simp [A, hfix]
      rw [this, Subgroup.mem_bot] at hx
      subst hx
      simp [A]
    · have hs' : σ s ≠ i0 := fun h => hs (σ.injective (h.trans hfix.symm))
      have hx' : x ∈ T (σ s) := by simpa [A, hs'] using hx
      have := conj_mem_of_perm hσ s x hx'
      simpa [A, hs] using this
  have key := card_comm_mul_card_commutators_le A (fun _ => (⊥ : Subgroup G)) R0 ⊥
    (fun s => bot_le) (fun s s' h x hx y hy => hS.comm s s' h x (hAle s hx) y (hAle s' hy))
    hN0 hcardA (by simp) σ y' hAmono 1 (fun s => by simp)
    (fun s x hx => by
      rw [Subgroup.mem_bot] at hx ⊢; subst hx; group)
  -- product over cycles
  set c0 : Q := Quotient.mk _ i0 with hc0
  have hout : ∀ c : Q, c.out = i0 ↔ c = c0 := by
    intro c
    constructor
    · intro h; rw [← Quotient.out_eq c, h]
    · intro h
      have h1 : Equiv.Perm.SameCycle σ i0 c.out := by
        have := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) i0
        rw [← hc0, ← h] at this
        exact this.symm
      exact (h1.eq_of_left hfix).symm
  have hfp : (∏ᶠ c : Q, Nat.card (A c.out)) = t ^ (Nat.card Q - 1) := by
    haveI : Fintype Q := Fintype.ofFinite Q
    rw [finprod_eq_prod_of_fintype]
    have : ∀ c : Q, Nat.card (A c.out) = if c = c0 then 1 else t := fun c => by
      rw [hAcard]; simp only [hout]
    simp only [this]
    rw [prod_ite_one Finset.univ c0 (Finset.mem_univ _) t, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  rw [hfp, one_pow, mul_one] at key
  have hpos : 0 < Nat.card {z : G // (∃ n : R0, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧
      z ∈ (⊥ : Subgroup G)} := by
    haveI : Nonempty {z : G // (∃ n : R0, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧
      z ∈ (⊥ : Subgroup G)} := ⟨⟨1, ⟨1, by simp⟩, one_mem _⟩⟩
    exact Nat.card_pos
  have hCR : Nat.card {c : R0 // (c : G) * y' = y' * (c : G)} ≤ t ^ (Nat.card Q - 1) :=
    le_trans (Nat.le_mul_of_pos_right _ hpos) key
  have hq1 : 1 ≤ Nat.card Q := by
    haveI : Nonempty Q := ⟨c0⟩
    exact Nat.card_pos
  -- the factor `T i0`
  have hfib := card_fiber_aux (T i0) ⊤ y'
  have hT : Nat.card {c : T i0 // ((c : G))⁻¹ * y'⁻¹ * (c : G) * y' ∈ (⊤ : Subgroup G)} = t := by
    rw [← ht i0]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun c => Subgroup.mem_top _)
  rw [hT] at hfib
  -- centraliser splitting
  have hdecC : ∀ c : {c : N // (c : G) * y' = y' * (c : G)}, ∃ a ∈ T i0, ∃ d ∈ R0,
      ((c.1 : N) : G) = a * d := fun c => mem_decomp hS i0 c.1.2
  choose a ha d hd hcd using hdecC
  have hcomm' : ∀ c, a c * y' = y' * a c ∧ d c * y' = y' * d c := by
    intro c
    have hc' : y'⁻¹ * ((c.1 : N) : G) * y' = ((c.1 : N) : G) := by
      rw [mul_assoc, c.2]; group
    have e : a c * d c = (y'⁻¹ * a c * y') * (y'⁻¹ * d c * y') := by
      calc a c * d c = ((c.1 : N) : G) := (hcd c).symm
        _ = y'⁻¹ * ((c.1 : N) : G) * y' := hc'.symm
        _ = _ := by rw [hcd c]; group
    obtain ⟨h1, h2⟩ := uniq_decomp hS i0 (ha c) (hconjT _ (ha c)) (hd c) (hconjR _ (hd c)) e
    constructor
    · calc a c * y' = y' * (y'⁻¹ * a c * y') := by group
        _ = y' * a c := by rw [← h1]
    · calc d c * y' = y' * (y'⁻¹ * d c * y') := by group
        _ = y' * d c := by rw [← h2]
  have hCle : Nat.card {c : N // (c : G) * y' = y' * (c : G)} ≤
      Nat.card {c : T i0 // (c : G) * y' = y' * (c : G)} *
        Nat.card {c : R0 // (c : G) * y' = y' * (c : G)} := by
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun c => (⟨⟨a c, ha c⟩, (hcomm' c).1⟩, ⟨⟨d c, hd c⟩, (hcomm' c).2⟩)) ?_
    intro c c' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext; apply Subtype.ext
    rw [hcd c, hcd c', h1, h2]
  -- the commutators
  have hdecZ : ∀ z : {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M},
      ∃ a ∈ T i0, ∃ d ∈ R0, z.1 = (a⁻¹ * y'⁻¹ * a * y') * (d⁻¹ * y'⁻¹ * d * y') := by
    rintro ⟨z, ⟨nn, hn⟩, hzM⟩
    obtain ⟨a, ha, d, hd, hnd⟩ := mem_decomp hS i0 nn.2
    refine ⟨a, ha, d, hd, ?_⟩
    have hr : a⁻¹ * y'⁻¹ * a * y' ∈ T i0 := by
      have : a⁻¹ * y'⁻¹ * a * y' = a⁻¹ * (y'⁻¹ * a * y') := by group
      rw [this]; exact mul_mem (inv_mem ha) (hconjT a ha)
    have hc := comm_restSub hS i0 hr (inv_mem hd)
    show z = _
    rw [hn, hnd]
    calc (a * d)⁻¹ * y'⁻¹ * (a * d) * y'
        = d⁻¹ * (a⁻¹ * y'⁻¹ * a * y') * (y'⁻¹ * d * y') := by group
      _ = ((a⁻¹ * y'⁻¹ * a * y') * d⁻¹) * (y'⁻¹ * d * y') := by rw [hc]
      _ = _ := by group
  choose a2 ha2 d2 hd2 hz2 using hdecZ
  have hZle : Nat.card {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M} ≤
      Nat.card {z : G // (∃ n : T i0, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ (⊤ : Subgroup G)} := by
    refine Nat.card_le_card_of_injective
      (fun z => (⟨(a2 z)⁻¹ * y'⁻¹ * a2 z * y', ⟨⟨a2 z, ha2 z⟩, rfl⟩, Subgroup.mem_top _⟩ :
        {z : G // (∃ n : T i0, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ (⊤ : Subgroup G)}))
      ?_
    intro z z' h
    have hr : (a2 z)⁻¹ * y'⁻¹ * a2 z * y' = (a2 z')⁻¹ * y'⁻¹ * a2 z' * y' :=
      congrArg Subtype.val h
    have hw : ∀ z : {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M},
        (d2 z)⁻¹ * y'⁻¹ * d2 z * y' ∈ R0 := by
      intro z
      have : (d2 z)⁻¹ * y'⁻¹ * d2 z * y' = (d2 z)⁻¹ * (y'⁻¹ * d2 z * y') := by group
      rw [this]; exact mul_mem (inv_mem (hd2 z)) (hconjR _ (hd2 z))
    have hzN : ∀ z : {z : G // (∃ n : N, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧ z ∈ M},
        z.1 ∈ N := by
      rintro ⟨z, ⟨nn, hn⟩, hzM⟩
      show z ∈ N
      exact hn ▸ comm_mem_normal N nn y'
    have hmem : z.1⁻¹ * z'.1 ∈ (M ⊓ N) ⊓ R0 := by
      refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨mul_mem (inv_mem z.2.2) z'.2.2, mul_mem (inv_mem (hzN z)) (hzN z')⟩, ?_⟩
      have e : z.1⁻¹ * z'.1 = ((d2 z)⁻¹ * y'⁻¹ * d2 z * y')⁻¹ * ((d2 z')⁻¹ * y'⁻¹ * d2 z' * y') := by
        rw [hz2 z, hz2 z', hr]; group
      rw [e]; exact mul_mem (inv_mem (hw z)) (hw z')
    rw [hinj, Subgroup.mem_bot] at hmem
    exact Subtype.ext (inv_mul_eq_one.1 hmem)
  have hfib' := hfib
  rw [mul_comm] at hfib'
  calc _ ≤ (Nat.card {c : T i0 // (c : G) * y' = y' * (c : G)} *
        Nat.card {c : R0 // (c : G) * y' = y' * (c : G)}) *
        Nat.card {z : G // (∃ n : T i0, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧
          z ∈ (⊤ : Subgroup G)} := Nat.mul_le_mul hCle hZle
    _ = (Nat.card {c : T i0 // (c : G) * y' = y' * (c : G)} *
        Nat.card {z : G // (∃ n : T i0, z = ((n : G))⁻¹ * y'⁻¹ * (n : G) * y') ∧
          z ∈ (⊤ : Subgroup G)}) * Nat.card {c : R0 // (c : G) * y' = y' * (c : G)} := by ring
    _ = t * Nat.card {c : R0 // (c : G) * y' = y' * (c : G)} := by rw [← hfib]
    _ ≤ t * t ^ (Nat.card Q - 1) := Nat.mul_le_mul_left _ hCR
    _ = _ := by rw [← pow_succ']; congr 1; omega

end Fixed

theorem type3_final_real (t n e : ℕ) (ht : 1 ≤ t) (ε : ℝ) (idx : ℝ) (hidx : idx = (t : ℝ) ^ (n - 1))
    (h : (e : ℝ) + ((n - 1 : ℕ) : ℝ) * (ε / 2) ≤ n) (X : ℝ) (hX : X ≤ (t : ℝ) ^ e) :
    X ≤ (t : ℝ) ^ n * idx ^ (-(ε / 2)) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : idx ^ (-(ε / 2)) = (t : ℝ) ^ (-(((n - 1 : ℕ) : ℝ) * (ε / 2))) := by
    rw [hidx, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1; ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_add ht0]
  refine hX.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)

/-- NS07 proof of Lemma `subdirect`(ii), diagonal case.  `y' ∈ M` normalises the diagonal
`Δ = M ⊓ N`; `|C_N(y')| ≤ |T|^p` and `|[y',N] ∩ Δ| ≤ |T|`; if there is a fixed factor, elements of
`Δ` are determined by that coordinate, which lies in `[y', T_1]`. -/
theorem block_bound_type3 {G : Type u} [Group G] [Finite G] {N : Subgroup G} {n : ℕ}
    {T : Fin n → Subgroup G} (hS : NonabSetup N T) (M : Subgroup G) (hM : IsCoatom M)
    (hMN : M ⊔ N = ⊤)
    (hD : ∀ i, Nat.card (M ⊓ N : Subgroup G) = Nat.card (T i))
    (hinj : ∀ i, (M ⊓ N) ⊓ (⨆ j, ⨆ (_ : j ≠ i), T j) = ⊥)
    (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∀ y : G, ε * n ≤ movedBlocks T (id : Fin n → Fin n) y →
        haveI := hS.normal
        (Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} : ℝ) ≤
          Nat.card N * (M.index : ℝ) ^ (-(ε / 2)) := by
  classical
  haveI := hS.normal
  intro y hy
  have hn3 := hS.three_le
  set t := Nat.card (M ⊓ N : Subgroup G) with htdef
  have ht : ∀ i, Nat.card (T i) = t := fun i => (hD i).symm
  have htpos : 0 < t := Nat.card_pos
  have hNcard : Nat.card N = t ^ n := by rw [hS.card_eq]; simp [ht]
  have hidx : M.index * t = t ^ n := by
    have := index_mul_card_inf N M hMN
    rwa [hNcard] at this
  have hidxR : (M.index : ℝ) = (t : ℝ) ^ (n - 1) := by
    have h2 : M.index = t ^ (n - 1) := by
      have : M.index * t = t ^ (n - 1) * t := by
        rw [hidx, ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact Nat.eq_of_mul_eq_mul_right htpos this
    exact_mod_cast h2
  by_cases hex : ∃ a0 : N, ((a0 : G))⁻¹ * y * (a0 : G) ∈ M
  swap
  · push Not at hex
    have : Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun a => hex a.1 a.2⟩
    rw [this, Nat.cast_zero]
    have : (0 : ℝ) < M.index := by
      exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    positivity
  obtain ⟨a0, ha0⟩ := hex
  set y' : G := ((a0 : G))⁻¹ * y * (a0 : G) with hy'
  rw [card_conj_mem_eq' N M y a0 ha0]
  obtain ⟨σ, hσ1, hσ2⟩ := exists_blockPerm hS Function.surjective_id hS.blockInvariant_id y'
  have hσ : ∀ c, (T c).map (MulAut.conj y').toMonoidHom = T (σ c) := by
    intro c; have := hσ1 c; rwa [blockSub_id, blockSub_id] at this
  have hmv : movedBlocks T (id : Fin n → Fin n) y' = movedBlocks T (id : Fin n → Fin n) y :=
    movedBlocks_conj_of_mem hS _ a0.2 y
  have hmoved : ε * n ≤ (Nat.card {c // σ c ≠ c} : ℝ) := by
    rw [hσ2, hmv]; exact hy
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ) with hQ
  have hqn : Nat.card Q ≤ n := by
    have := Nat.card_le_card_of_surjective (fun c : Fin n => (Quotient.mk _ c : Q))
      (Quotient.mk_surjective)
    simpa using this
  have hmv2 := card_moved_le_two_mul σ
  have hmv2R : (Nat.card {c // σ c ≠ c} : ℝ) ≤ 2 * ((n : ℝ) - Nat.card Q) := by
    have : ((Nat.card {c // σ c ≠ c} : ℕ) : ℝ) ≤ ((2 * (n - Nat.card Q) : ℕ) : ℝ) := by
      exact_mod_cast hmv2
    rw [Nat.cast_mul, Nat.cast_sub hqn] at this
    simpa using this
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hqR : (Nat.card Q : ℝ) ≤ n := by exact_mod_cast hqn
  rw [hNcard, Nat.cast_pow]
  by_cases hfx : ∃ i0, σ i0 = i0
  · obtain ⟨i0, hi0⟩ := hfx
    have hnat := type3_fixed hS M t ht i0 (hinj i0) y' σ hσ hi0
    have hexp : ((Nat.card Q : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (ε / 2) ≤ n := by
      rw [hn1]
      nlinarith
    exact type3_final_real t n _ htpos ε _ hidxR hexp _ (by exact_mod_cast hnat)
  · push Not at hfx
    have hall : Nat.card {c // σ c ≠ c} = n := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hfx)]; simp
    rw [hall] at hmv2R
    have hnat := type3_crude hS M t ht rfl y' σ hσ
    have hexp : ((Nat.card Q + 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (ε / 2) ≤ n := by
      rw [hn1]
      push_cast
      nlinarith
    exact type3_final_real t n _ htpos ε _ hidxR hexp _ (by exact_mod_cast hnat)

end NikolovSegal.RelComm
