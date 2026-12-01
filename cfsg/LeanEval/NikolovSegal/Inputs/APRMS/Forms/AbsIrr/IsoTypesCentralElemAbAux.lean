module

public import Mathlib

/-! # Auxiliary: central extensions of elementary abelian groups are determined by `(m,r,b,s,t)` -/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Subgroup

section Step

variable {G : Type*} [Group G]

/-- Adjoining an element normalising `K` with `x ^ r ∈ K` multiplies the order by at most `r`. -/
theorem isoTypesAux_step (K : Subgroup G) [Finite K] (x : G) (r : ℕ) (hr : 0 < r)
    (hx : x ∈ Subgroup.normalizer (K : Set G)) (hxr : x ^ r ∈ K) :
    Finite (K ⊔ Subgroup.zpowers x : Subgroup G) ∧
      Nat.card (K ⊔ Subgroup.zpowers x : Subgroup G) ≤ Nat.card K * r := by
  have hle : Subgroup.zpowers x ≤ Subgroup.normalizer (K : Set G) := (Subgroup.zpowers_le).2 hx
  have hco := Subgroup.coe_mul_of_right_le_normalizer_left K _ hle
  let f : K × Fin r → (K ⊔ Subgroup.zpowers x : Subgroup G) := fun p =>
    ⟨(p.1 : G) * x ^ (p.2 : ℕ), mul_mem (Subgroup.mem_sup_left p.1.2)
      (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))⟩
  have hf : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have h2 : g ∈ (↑(K ⊔ Subgroup.zpowers x) : Set G) := hg
    rw [hco] at h2
    obtain ⟨a, ha, y, hy, rfl⟩ := h2
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have hr' : (0 : ℤ) < r := by exact_mod_cast hr
    have h0 : 0 ≤ z % (r : ℤ) := Int.emod_nonneg _ hr'.ne'
    have h1 : z % (r : ℤ) < r := Int.emod_lt_of_pos _ hr'
    have hmem : a * (x ^ r) ^ (z / (r : ℤ)) ∈ K :=
      mul_mem ha (zpow_mem hxr _)
    refine ⟨(⟨a * (x ^ r) ^ (z / (r : ℤ)), hmem⟩, ⟨(z % (r : ℤ)).toNat, ?_⟩), ?_⟩
    · omega
    · apply Subtype.ext
      show a * (x ^ r) ^ (z / (r : ℤ)) * x ^ (z % (r : ℤ)).toNat = a * x ^ z
      rw [mul_assoc, ← zpow_natCast x r, ← zpow_mul, ← zpow_natCast,
        ← zpow_add, Int.toNat_of_nonneg h0]
      congr 2
      have := Int.mul_ediv_add_emod z r
      push_cast
      linarith
  haveI : Finite (K × Fin r) := inferInstance
  exact ⟨Finite.of_surjective f hf,
    (Nat.card_le_card_of_surjective f hf).trans (by simp [Nat.card_prod])⟩

/-- If `x` conjugates the generators of `K` into `K` (both ways), it normalises `K`. -/
theorem isoTypesAux_mem_normalizer (T : Set G) (x : G)
    (h1 : ∀ y ∈ T, x * y * x⁻¹ ∈ Subgroup.closure T)
    (h2 : ∀ y ∈ T, x⁻¹ * y * x ∈ Subgroup.closure T) :
    x ∈ Subgroup.normalizer ((Subgroup.closure T : Subgroup G) : Set G) := by
  have a1 : Subgroup.closure T ≤ (Subgroup.closure T).comap (MulAut.conj x).toMonoidHom := by
    rw [Subgroup.closure_le]; intro y hy; exact h1 y hy
  have a2 : Subgroup.closure T ≤ (Subgroup.closure T).comap (MulAut.conj x⁻¹).toMonoidHom := by
    rw [Subgroup.closure_le]; intro y hy; simpa using h2 y hy
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => a1 hh, fun hh => ?_⟩
  have := a2 hh
  simpa [mul_assoc] using this

end Step

section Pres

variable {G : Type*} [Group G]

/-- The relations `c^m = 1`, `[c,e_i] = 1`, `e_i^r = c^{s_i}`, `[e_i,e_j] = c^{t_ij}`
on elements `c, e_0, …, e_{b-1}` of a group. -/
structure Sat (m r : ℕ) {b : ℕ} (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (c : G) (e : Fin b → G) : Prop where
  pow_c : c ^ m = 1
  comm : ∀ i, Commute c (e i)
  pow_e : ∀ i, e i ^ r = c ^ s i
  comm_e : ∀ i j, e i * e j * (e i)⁻¹ * (e j)⁻¹ = c ^ t i j

theorem Sat.card_le {m r b : ℕ} {s : ℕ → ℕ} {t : ℕ → ℕ → ℕ} {c : G} {e : Fin b → G}
    (h : Sat m r s t c e) (hm : 0 < m) (hr : 0 < r)
    (hgen : Subgroup.closure (insert c (Set.range e)) = ⊤) :
    Finite G ∧ Nat.card G ≤ m * r ^ b := by
  let T : ℕ → Set G := fun j => insert c (e '' {i : Fin b | (i : ℕ) < j})
  have key : ∀ j, j ≤ b → Finite (Subgroup.closure (T j)) ∧
      Nat.card (Subgroup.closure (T j)) ≤ m * r ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hT : T 0 = {c} := by simp [T]
      rw [hT, ← Subgroup.zpowers_eq_closure]
      have hpos : 0 < orderOf c := orderOf_pos_iff.2 ((isOfFinOrder_iff_pow_eq_one).2 ⟨m, hm, h.pow_c⟩)
      have hc : Nat.card (Subgroup.zpowers c) ≤ m := by
        rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one hm h.pow_c
      refine ⟨Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hpos.ne'), ?_⟩
      simpa using hc
    | succ j ih =>
      intro hj
      obtain ⟨hf, hcard⟩ := ih (by omega)
      set x : G := e ⟨j, by omega⟩ with hx
      have hTj : Subgroup.closure (T (j + 1)) =
          Subgroup.closure (T j) ⊔ Subgroup.zpowers x := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          rintro y (rfl | ⟨i, hi, rfl⟩)
          · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert _ _))
          · have : (i : ℕ) < j ∨ i = ⟨j, by omega⟩ := by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Fin.ext h1)
            rcases this with h1 | rfl
            · exact Subgroup.mem_sup_left (Subgroup.subset_closure
                (Set.mem_insert_of_mem _ ⟨i, h1, rfl⟩))
            · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
        · refine sup_le (Subgroup.closure_mono ?_) ?_
          · intro y hy
            rcases hy with rfl | ⟨i, hi, rfl⟩
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
          · rw [Subgroup.zpowers_le]
            exact Subgroup.subset_closure (Set.mem_insert_of_mem _
              ⟨⟨j, by omega⟩, Nat.lt_succ_self _, rfl⟩)
      have hcK : c ∈ Subgroup.closure (T j) := Subgroup.subset_closure (Set.mem_insert _ _)
      have hCx : Commute (c) x := h.comm _
      have hnorm : x ∈ Subgroup.normalizer ((Subgroup.closure (T j) : Subgroup G) : Set G) := by
        apply isoTypesAux_mem_normalizer
        · rintro y (rfl | ⟨i, hi, rfl⟩)
          · rw [← hCx.eq]; simpa using hcK
          · have h1 : x * e i * x⁻¹ = c ^ t j i * e i := by
              have := h.comm_e ⟨j, by omega⟩ i
              calc x * e i * x⁻¹ = (x * e i * x⁻¹ * (e i)⁻¹) * e i := by group
                _ = _ := by rw [this]
            rw [h1]
            exact mul_mem (Subgroup.pow_mem _ hcK _)
              (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
        · rintro y (rfl | ⟨i, hi, rfl⟩)
          · rw [← (hCx.inv_right).eq]; simpa using hcK
          · have h1 : x⁻¹ * e i * x = (c ^ t j i)⁻¹ * e i := by
              have this : x * e i * x⁻¹ * (e i)⁻¹ = c ^ t j i := h.comm_e ⟨j, by omega⟩ i
              have hc : Commute (c ^ t j i) x⁻¹ := (hCx.pow_left _).inv_right
              have h3 : c ^ t j i * e i * x = x * e i := by rw [← this]; group
              have h4 : x⁻¹ * (c ^ t j i * e i * x) = c ^ t j i * (x⁻¹ * e i * x) := by
                calc x⁻¹ * (c ^ t j i * e i * x) = (x⁻¹ * c ^ t j i) * e i * x := by group
                  _ = (c ^ t j i * x⁻¹) * e i * x := by rw [← hc.eq]
                  _ = _ := by group
              calc x⁻¹ * e i * x = (c ^ t j i)⁻¹ * (c ^ t j i * (x⁻¹ * e i * x)) := by group
                _ = (c ^ t j i)⁻¹ * (x⁻¹ * (x * e i)) := by rw [← h4, h3]
                _ = _ := by group
            rw [h1]
            exact mul_mem (inv_mem (Subgroup.pow_mem _ hcK _))
              (Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩))
      have hxr : x ^ r ∈ Subgroup.closure (T j) := by
        rw [hx, h.pow_e]; exact Subgroup.pow_mem _ hcK _
      haveI := hf
      obtain ⟨hf2, hc2⟩ := isoTypesAux_step (Subgroup.closure (T j)) x r hr hnorm hxr
      rw [hTj]
      refine ⟨hf2, hc2.trans ?_⟩
      calc _ ≤ (m * r ^ j) * r := Nat.mul_le_mul_right _ hcard
        _ = _ := by ring
  have hTb : T b = insert c (Set.range e) := by
    ext y; simp [T]
  obtain ⟨hf, hc⟩ := key b le_rfl
  rw [hTb, hgen] at hf hc
  refine ⟨?_, ?_⟩
  · exact Finite.of_equiv _ (Subgroup.topEquiv (G := G)).toEquiv
  · simpa using hc

end Pres

section Iso

/-- The abstract group on `c, e_0, …, e_{b-1}` with the relations of `Sat`. -/
def presRels (m r b : ℕ) (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) : Set (FreeGroup (Option (Fin b))) :=
  {w | w = FreeGroup.of none ^ m ∨
    (∃ i, w = FreeGroup.of none * FreeGroup.of (some i) * (FreeGroup.of none)⁻¹ *
      (FreeGroup.of (some i))⁻¹) ∨
    (∃ i : Fin b, w = FreeGroup.of (some i) ^ r * (FreeGroup.of none ^ s i)⁻¹) ∨
    (∃ i j : Fin b, w = FreeGroup.of (some i) * FreeGroup.of (some j) *
      (FreeGroup.of (some i))⁻¹ * (FreeGroup.of (some j))⁻¹ *
      (FreeGroup.of none ^ t i j)⁻¹)}

/-- The presented group. -/
abbrev Pres (m r b : ℕ) (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) : Type :=
  PresentedGroup (presRels m r b s t)

theorem Pres.sat (m r b : ℕ) (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) :
    Sat m r s t (PresentedGroup.of (rels := presRels m r b s t) none)
      (fun i : Fin b => PresentedGroup.of (rels := presRels m r b s t) (some i)) := by
  have key : ∀ w ∈ presRels m r b s t, (PresentedGroup.mk (presRels m r b s t)) w = 1 :=
    fun w hw => PresentedGroup.one_of_mem hw
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · simpa [PresentedGroup.of] using key _ (Or.inl rfl)
  · have := key _ (Or.inr (Or.inl ⟨i, rfl⟩))
    simp only [map_mul, map_inv, mul_inv_eq_one] at this
    exact (by simpa [PresentedGroup.of, mul_inv_eq_iff_eq_mul] using this : _)
  · have := key _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
    simpa [PresentedGroup.of, mul_inv_eq_one] using this
  · have := key _ (Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩)))
    simpa [PresentedGroup.of, mul_inv_eq_one] using this

variable {G : Type*} [Group G]

theorem Sat.exists_hom {m r b : ℕ} {s : ℕ → ℕ} {t : ℕ → ℕ → ℕ} {c : G} {e : Fin b → G}
    (h : Sat m r s t c e) :
    ∃ φ : Pres m r b s t →* G, φ (PresentedGroup.of none) = c ∧
      ∀ i, φ (PresentedGroup.of (some i)) = e i := by
  let f : Option (Fin b) → G := fun o => o.elim c e
  have hf : ∀ w ∈ presRels m r b s t, FreeGroup.lift f w = 1 := by
    rintro w (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · simpa [f] using h.pow_c
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f, Option.elim]
      rw [(h.comm i).eq]; group
    · simp [f, h.pow_e i]
    · simpa [f, mul_inv_eq_one] using h.comm_e i j
  exact ⟨PresentedGroup.toGroup hf, PresentedGroup.toGroup.of hf, fun i =>
    PresentedGroup.toGroup.of hf⟩

/-- A group generated by `c, e_i` satisfying the relations, of order `m r^b`, is the presented
group. -/
theorem Sat.nonempty_mulEquiv {m r b : ℕ} {s : ℕ → ℕ} {t : ℕ → ℕ → ℕ} {c : G} {e : Fin b → G}
    (h : Sat m r s t c e) (hm : 0 < m) (hr : 0 < r)
    (hgen : Subgroup.closure (insert c (Set.range e)) = ⊤) (hcard : Nat.card G = m * r ^ b) :
    Nonempty (Pres m r b s t ≃* G) := by
  obtain ⟨φ, h1, h2⟩ := h.exists_hom
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨_, h1⟩
    · exact ⟨_, h2 i⟩
  have hgen' : Subgroup.closure (insert (PresentedGroup.of (rels := presRels m r b s t) none)
      (Set.range fun i : Fin b => PresentedGroup.of (rels := presRels m r b s t) (some i))) = ⊤ := by
    rw [← PresentedGroup.closure_range_of]
    congr 1
    ext y
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
    · rintro ⟨(_ | i), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
  obtain ⟨hfin, hle⟩ := (Pres.sat m r b s t).card_le hm hr hgen'
  have hle2 : Nat.card G ≤ Nat.card (Pres m r b s t) := Nat.card_le_card_of_surjective φ hsurj
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_surjective_and_card φ).2 ⟨hsurj, le_antisymm (hcard ▸ hle) hle2⟩
  exact ⟨MulEquiv.ofBijective φ hbij⟩

end Iso

section ElemAb

/-- A finite vector space has a finite basis. -/
theorem isoTypesAux_elemAb_gen {K A : Type*} [Field K] [Finite K] [AddCommGroup A] [Module K A]
    [Finite A] :
    ∃ (b : ℕ) (v : Fin b → A), (∀ x, ∃ k : Fin b → K, x = ∑ i, k i • v i) ∧
      Nat.card A = Nat.card K ^ b := by
  let B := Module.finBasis K A
  refine ⟨_, ⇑B, fun x => ⟨fun i => (B.repr x) i, ?_⟩, ?_⟩
  · exact (B.sum_repr x).symm
  · exact Module.natCard_eq_pow_finrank (K := K) (V := A)

/-- A finite abelian group of prime exponent `r` is a power of `ZMod r`, spanned by `b` vectors. -/
theorem isoTypesAux_elemAb_add {A : Type*} [AddCommGroup A] [Finite A] (r : ℕ) [Fact r.Prime]
    (h : ∀ x : A, r • x = 0) :
    ∃ (b : ℕ) (v : Fin b → A), (∀ x, ∃ k : Fin b → ℕ, x = ∑ i, k i • v i) ∧
      Nat.card A = r ^ b := by
  haveI : NeZero r := ⟨(Fact.out : r.Prime).ne_zero⟩
  letI : Module (ZMod r) A := AddCommGroup.zmodModule h
  obtain ⟨b, v, hv, hc⟩ := isoTypesAux_elemAb_gen (K := ZMod r) (A := A)
  refine ⟨b, v, fun x => ?_, by simpa [Nat.card_zmod] using hc⟩
  obtain ⟨k, hk⟩ := hv x
  refine ⟨fun i => (k i).val, ?_⟩
  rw [hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_zmod_val]

/-- Multiplicative version. -/
theorem isoTypesAux_elemAb {Q : Type*} [CommGroup Q] [Finite Q] (r : ℕ) [Fact r.Prime]
    (h : ∀ x : Q, x ^ r = 1) :
    ∃ (b : ℕ) (v : Fin b → Q), (∀ x, ∃ k : Fin b → ℕ, x = ∏ i, v i ^ k i) ∧
      Nat.card Q = r ^ b := by
  obtain ⟨b, v, hv, hc⟩ := isoTypesAux_elemAb_add (A := Additive Q) r
    (fun x => congrArg Additive.ofMul (h (Additive.toMul x)))
  refine ⟨b, fun i => Additive.toMul (v i), fun x => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hv (Additive.ofMul x)
    refine ⟨k, ?_⟩
    have := congrArg Additive.toMul hk
    simpa [toMul_sum] using this
  · rw [← hc]; exact Nat.card_congr Additive.toMul.symm

end ElemAb

section Data

open scoped IsMulCommutative

/-- Extraction of the presentation data of a finite group with cyclic centre and elementary
abelian central quotient. -/
theorem isoTypesAux_exists_data {H : Type*} [Group H] [Finite H]
    (hcyc : IsCyclic (Subgroup.center H))
    (hab : IsMulCommutative (H ⧸ Subgroup.center H)) (r : ℕ) [Fact r.Prime]
    (hr : ∀ x : H ⧸ Subgroup.center H, x ^ r = 1) :
    ∃ (m b r' : ℕ) (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (c : H) (e : Fin b → H),
      m = Nat.card (Subgroup.center H) ∧ 0 < m ∧ 2 ≤ r' ∧ (b = 0 → r' = 2) ∧
      r' ^ b = Nat.card (H ⧸ Subgroup.center H) ∧ Sat m r' s t c e ∧
      Subgroup.closure (insert c (Set.range e)) = ⊤ ∧ (∀ k, s k < m) ∧ (∀ k l, t k l < m) ∧
      Nat.card H = m * r' ^ b := by
  classical
  obtain ⟨c0, hc0⟩ := IsCyclic.exists_generator (α := Subgroup.center H)
  set c : H := (c0 : H) with hcdef
  have hcz : ∀ z ∈ Subgroup.center H, ∃ n : ℕ, c ^ n = z := by
    intro z hz
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc0 ⟨z, hz⟩)
    have hk' : c ^ k = z := by simpa using congrArg Subtype.val hk
    have : z ∈ Subgroup.zpowers c := ⟨k, hk'⟩
    exact (Submonoid.mem_powers_iff _ _).1 ((isOfFinOrder_of_finite c).mem_powers_iff_mem_zpowers.2 this)
  set m := Nat.card (Subgroup.center H) with hmdef
  have hmpos : 0 < m := Nat.card_pos
  have hord : m = orderOf c := by
    rw [hcdef, Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hc0]
  have hred : ∀ n : ℕ, c ^ (n % m) = c ^ n := fun n => by
    rw [hord]; exact pow_mod_orderOf c n
  have hcc : ∀ g : H, Commute c g := fun g => (Subgroup.mem_center_iff.1 c0.2 g).symm
  letI : CommGroup (H ⧸ Subgroup.center H) := inferInstance
  obtain ⟨b, v, hv, hQ⟩ := isoTypesAux_elemAb (Q := H ⧸ Subgroup.center H) r hr
  let e : Fin b → H := fun i => (v i).out
  have he : ∀ i, (QuotientGroup.mk (e i) : H ⧸ Subgroup.center H) = v i :=
    fun i => QuotientGroup.out_eq' (v i)
  let r' : ℕ := if b = 0 then 2 else r
  have hr' : r' ^ b = r ^ b := by
    by_cases hb : b = 0
    · simp [hb]
    · simp [r', hb]
  have hr'r : ∀ i : Fin b, r' = r := fun i => by
    have : b ≠ 0 := by have := i.pos; omega
    simp [r', this]
  have hZ : ∀ z ∈ Subgroup.center H, z ∈ Subgroup.closure (insert c (Set.range e)) := by
    intro z hz
    obtain ⟨n, rfl⟩ := hcz z hz
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _
  have hgen : Subgroup.closure (insert c (Set.range e)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨k, hk⟩ := hv (QuotientGroup.mk g)
    let P : H := (List.ofFn fun i => e i ^ k i).prod
    have hP : P ∈ Subgroup.closure (insert c (Set.range e)) :=
      Subgroup.list_prod_mem _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact Subgroup.pow_mem _
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self i))) _
    have hmk : (QuotientGroup.mk P : H ⧸ Subgroup.center H) = QuotientGroup.mk g := by
      rw [hk]
      simp only [P]
      rw [← QuotientGroup.coe_mk', map_list_prod, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl fun i _ => by simp [Function.comp, he]
    have : P⁻¹ * g ∈ Subgroup.center H := QuotientGroup.eq.1 hmk
    have := hZ _ this
    simpa using mul_mem hP this
  have hpow : ∀ i : Fin b, e i ^ r ∈ Subgroup.center H := fun i => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, he]
    exact hr _
  have hcomm : ∀ i j : Fin b, e i * e j * (e i)⁻¹ * (e j)⁻¹ ∈ Subgroup.center H := fun i j => by
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]
    simp [mul_comm, mul_assoc, mul_left_comm]
  have hs : ∀ k : ℕ, ∃ n < m, ∀ hk : k < b, e ⟨k, hk⟩ ^ r = c ^ n := fun k => by
    by_cases hk : k < b
    · obtain ⟨n, hn⟩ := hcz _ (hpow ⟨k, hk⟩)
      exact ⟨n % m, Nat.mod_lt _ hmpos, fun _ => by rw [hred, hn]⟩
    · exact ⟨0, hmpos, fun h => absurd h hk⟩
  have ht : ∀ k l : ℕ, ∃ n < m, ∀ (hk : k < b) (hl : l < b),
      e ⟨k, hk⟩ * e ⟨l, hl⟩ * (e ⟨k, hk⟩)⁻¹ * (e ⟨l, hl⟩)⁻¹ = c ^ n := fun k l => by
    by_cases hk : k < b
    · by_cases hl : l < b
      · obtain ⟨n, hn⟩ := hcz _ (hcomm ⟨k, hk⟩ ⟨l, hl⟩)
        exact ⟨n % m, Nat.mod_lt _ hmpos, fun _ _ => by rw [hred, hn]⟩
      · exact ⟨0, hmpos, fun _ h => absurd h hl⟩
    · exact ⟨0, hmpos, fun h => absurd h hk⟩
  choose s hsm hs using hs
  choose t htm ht using ht
  have hcard : Nat.card H = m * r' ^ b := by
    rw [hr', ← hQ, hmdef, ← Subgroup.card_mul_index (Subgroup.center H), Subgroup.index_eq_card]
  refine ⟨m, b, r', s, t, c, e, rfl, hmpos, ?_, fun hb => by simp [r', hb], by rw [hr', hQ], ?_, hgen,
    hsm, fun k l => htm k l, hcard⟩
  · by_cases hb : b = 0
    · simp [r', hb]
    · simpa [r', hb] using (Fact.out : r.Prime).two_le
  · refine ⟨by rw [hord]; exact pow_orderOf_eq_one c, fun i => hcc _, fun i => ?_, fun i j => ?_⟩
    · rw [hr'r i]; exact hs i i.2
    · exact ht i j i.2 j.2

end Data

section Numeric

theorem isoTypesAux_four (b : ℕ) : b ^ 4 ≤ 21 * 2 ^ b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb : b ≤ 10
    · interval_cases b <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      have := ih k (by omega)
      have hk : 10 ≤ k := by omega
      have h3 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
        have e1 : 10 * k ^ 3 ≤ k ^ 4 := by
          have : k ^ 4 = k * k ^ 3 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hk
        have e2 : 10 * k ^ 2 ≤ k ^ 3 := by
          have : k ^ 3 = k * k ^ 2 := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hk
        have e3 : 10 * k ≤ k ^ 2 := by
          have : k ^ 2 = k * k := by ring
          rw [this]; exact Nat.mul_le_mul_right _ hk
        have : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
        omega
      have h4 : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      omega

theorem isoTypesAux_sq_le (b n : ℕ) (h : 2 ^ b ≤ n ^ 2) : b * b ≤ 5 * n := by
  have h1 := isoTypesAux_four b
  have h2 : (b * b) ^ 2 ≤ (5 * n) ^ 2 := by
    calc (b * b) ^ 2 = b ^ 4 := by ring
      _ ≤ 21 * 2 ^ b := h1
      _ ≤ 21 * n ^ 2 := by omega
      _ ≤ (5 * n) ^ 2 := by nlinarith
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2

theorem isoTypesAux_count (q n B : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hB : B * B ≤ 5 * n) :
    (q + 1) * (n ^ 2 + 1 + 1) * (B + 1) * ((q + 1) ^ B * ((q + 1) ^ B) ^ B) ≤ q ^ (30 * n) := by
  have hq1 : q + 1 ≤ q ^ 2 := by nlinarith
  have h2q : ∀ k, 2 ^ k ≤ q ^ k := fun k => Nat.pow_le_pow_left hq k
  have hnn : n < 2 ^ n := Nat.lt_two_pow_self
  have hn2 : n ^ 2 + 1 + 1 ≤ q ^ (4 * n) := by
    have : n * n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' hnn hnn
    calc n ^ 2 + 1 + 1 ≤ 2 ^ n * 2 ^ n + 1 := by nlinarith
      _ ≤ 2 ^ (4 * n) := by
        have h1 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
        have h3 : 2 ^ (2 * n) * 2 ≤ 2 ^ (4 * n) := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
        omega
      _ ≤ _ := h2q _
  have hBB : B ≤ B * B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · simp [h]
    · exact Nat.le_mul_self B
  have hB1 : B + 1 ≤ q ^ (4 * n) := by
    calc B + 1 ≤ 6 * n := by omega
      _ ≤ 6 * 2 ^ n := by omega
      _ ≤ 2 ^ (n + 3) := by rw [pow_add]; omega
      _ ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := h2q _
  have hmain : ((q + 1) ^ B * ((q + 1) ^ B) ^ B) ≤ q ^ (20 * n) := by
    calc (q + 1) ^ B * ((q + 1) ^ B) ^ B = (q + 1) ^ (B + B * B) := by ring
      _ ≤ (q ^ 2) ^ (B + B * B) := Nat.pow_le_pow_left hq1 _
      _ = q ^ (2 * (B + B * B)) := by rw [← pow_mul]
      _ ≤ q ^ (20 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (q + 1) * (n ^ 2 + 1 + 1) * (B + 1) * ((q + 1) ^ B * ((q + 1) ^ B) ^ B)
      ≤ q ^ 2 * q ^ (4 * n) * q ^ (4 * n) * q ^ (20 * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1 hn2) hB1) hmain
    _ = q ^ (2 + 4 * n + 4 * n + 20 * n) := by simp only [pow_add]
    _ ≤ q ^ (30 * n) := Nat.pow_le_pow_right (by omega) (by omega)

end Numeric

section Dat

/-- A group `G` has presentation data `(m, r, b, s, t)`. -/
def DatP (G : Type*) [Group G] (m r b : ℕ) (s : ℕ → ℕ) (t : ℕ → ℕ → ℕ) : Prop :=
  ∃ (c : G) (e : Fin b → G), Sat m r s t c e ∧ Subgroup.closure (insert c (Set.range e)) = ⊤ ∧
    Nat.card G = m * r ^ b ∧ 0 < m ∧ 0 < r

theorem DatP.nonempty_mulEquiv {G G' : Type*} [Group G] [Group G'] {m r b : ℕ}
    {s t s' t'} (h : DatP G m r b s t)
    (h' : DatP G' m r b s' t') (hs : ∀ i : Fin b, s i = s' i)
    (ht : ∀ i j : Fin b, t i j = t' i j) : Nonempty (G ≃* G') := by
  obtain ⟨c, e, hS, hg, hc, hm, hr⟩ := h
  obtain ⟨c', e', hS', hg', hc', -, -⟩ := h'
  have hS'' : Sat m r s t c' e' :=
    ⟨hS'.pow_c, hS'.comm, fun i => by rw [hs, hS'.pow_e], fun i j => by rw [ht, hS'.comm_e]⟩
  obtain ⟨e1⟩ := hS.nonempty_mulEquiv hm hr hg hc
  obtain ⟨e2⟩ := hS''.nonempty_mulEquiv hm hr hg' hc'
  exact ⟨e1.symm.trans e2⟩

end Dat

end NikolovSegal.MS.Forms.AbsIrr
