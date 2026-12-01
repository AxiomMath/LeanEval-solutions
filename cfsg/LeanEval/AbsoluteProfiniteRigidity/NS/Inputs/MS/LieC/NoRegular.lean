module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.Normalizer
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup

/-!
# A maximal supplement meets the socle non-trivially

`A` almost simple with socle `S` and `A/S` soluble (Schreier; in this project `OutDerivedBound`).
If `M` is maximal with `MS = A` and `M ∩ S = 1`, then `S` would be a regular normal subgroup of the
primitive group `A` on `A/M`.  Elementary proof (no CFSG beyond solubility of `A/S`):
1. every `M`-invariant `X ≤ S` is `1` or `S` (`XM` is a subgroup between `M` and `A`);
2. `M ≅ A/S` is soluble and non-trivial, so it has a normal `r`-subgroup `N ≠ 1`;
3. `C_S(N)` is `M`-invariant, so `C_S(N) = 1` (`C_A(S) = 1`);
4. if `r ∣ |S|`, `N` normalises a Sylow `r`-subgroup `R` of `S` and `C_R(N) ≠ 1`: contradiction;
5. so `N` acts coprimely with `C_S(N) = 1`: for every prime `p` there is a unique `N`-invariant
   Sylow `p`-subgroup `P` of `S` (Frattini argument in `SN` + Sylow conjugacy; uniqueness because
   `N_S(N) = C_S(N) = 1`); `M` normalises `N`, so it permutes these, so `P` is `M`-invariant,
   contradicting 1.
-/

@[expose] public section

namespace NikolovSegal.MS.LieC

open NikolovSegal.RelComm
open scoped Pointwise

universe u

variable {A : Type u} [Group A] [Finite A] {S : Subgroup A}

/-- Conjugation action of a subgroup `N` normalising `K` on `K`. -/
noncomputable abbrev conjAct {N K : Subgroup A} (h : N ≤ Subgroup.normalizer (K : Set A)) :
    MulDistribMulAction N K :=
  MulDistribMulAction.compHom K (K.normalizerMonoidHom.comp (Subgroup.inclusion h))

theorem conjAct_smul_coe {N K : Subgroup A} (h : N ≤ Subgroup.normalizer (K : Set A)) (n : N)
    (x : K) : letI := conjAct h; ((n • x : K) : A) = n * x * (n : A)⁻¹ := rfl

theorem conjAct_smul_eq_iff {N K : Subgroup A} (h : N ≤ Subgroup.normalizer (K : Set A))
    (P : Subgroup K) (n : N) : letI := conjAct h;
    n • P = P ↔ (n : A) ∈ Subgroup.normalizer ((P.map K.subtype : Subgroup A) : Set A) := by
  letI := conjAct h
  rw [Subgroup.mem_normalizer_iff'']
  have hinv : ∀ x : K, ((n⁻¹ • x : K) : A) = (n : A)⁻¹ * x * n := fun x => by
    show ((n⁻¹ : N) : A) * x * ((n⁻¹ : N) : A)⁻¹ = _
    simp
  constructor
  · intro hP y
    have key : ∀ x : K, x ∈ P ↔ n⁻¹ • x ∈ P := fun x => by
      rw [← Subgroup.mem_pointwise_smul_iff_inv_smul_mem, hP]
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨n⁻¹ • x, (key x).mp hx, hinv x⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨n • x, ?_, ?_⟩
      · rw [key, inv_smul_smul]; exact hx
      · rw [conjAct_smul_coe, hxy]; simp [mul_assoc]
  · intro h
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have := h x
    simp only [Subgroup.mem_map, Subgroup.coe_subtype] at this
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := this.mpr ⟨_, hx, hinv x⟩
      have : z = x := Subtype.ext hzx
      exact this ▸ hz
    · intro hx
      obtain ⟨z, hz, hzx⟩ := this.mp ⟨x, hx, rfl⟩
      have : z = n⁻¹ • x := Subtype.ext (hzx.trans (hinv x).symm)
      exact this ▸ hz

/-- Step 1. -/
theorem eq_bot_or_eq_of_inf_eq_bot (hS : IsASSocle S) {M : Subgroup A} (hM : IsCoatom M)
    (hMS : M ⊔ S = ⊤) (hMS1 : M ⊓ S = ⊥) {X : Subgroup A} (hX : X ≤ S)
    (hMX : M ≤ Subgroup.normalizer (X : Set A)) : X = ⊥ ∨ X = S := by
  by_cases hXM : X ≤ M
  · left
    rw [eq_bot_iff, ← hMS1]
    exact le_inf hXM hX
  · right
    have h : X ⊔ M = ⊤ := by
      refine hM.2 _ (lt_of_le_of_ne le_sup_right fun h => hXM ?_)
      exact le_sup_left.trans h.ge
    refine le_antisymm hX fun s hs => ?_
    have hs' : s ∈ ((X ⊔ M : Subgroup A) : Set A) := by rw [h]; trivial
    rw [Subgroup.coe_mul_of_right_le_normalizer_left X M hMX] at hs'
    obtain ⟨x, hx, m, hm, rfl⟩ := hs'
    have hmS : m ∈ M ⊓ S := ⟨hm, by simpa using S.mul_mem (S.inv_mem (hX hx)) hs⟩
    rw [hMS1] at hmS
    have : m = 1 := hmS
    simpa [this] using hx

/-- Step 4: an `r`-group `N` normalising `S` with `r ∣ |S|` centralises a non-trivial element of
`S` (it normalises some Sylow `r`-subgroup `R` of `S` — the number of these is `≡ 1 mod r` — and
an `r`-group acting on a non-trivial `r`-group has non-trivial fixed points). -/
theorem centralizer_inf_ne_bot_of_dvd {N : Subgroup A} {r : ℕ} [Fact r.Prime]
    (hN : IsPGroup r N) (hNS : N ≤ Subgroup.normalizer (S : Set A)) (hr : r ∣ Nat.card S)
    (hS1 : S ≠ ⊥) : Subgroup.centralizer (N : Set A) ⊓ S ≠ ⊥ := by
  letI := conjAct hNS
  have hcard : ¬ r ∣ Nat.card (Sylow r S) := by
    intro hd
    have h1 := card_sylow_modEq_one (p := r) (G := S)
    have : 1 ≡ 0 [MOD r] := h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    have h2 : r ∣ 1 := Nat.modEq_zero_iff_dvd.mp this
    exact (Fact.out : r.Prime).one_lt.ne' (Nat.dvd_one.mp h2)
  obtain ⟨R, hR⟩ := hN.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r S) hcard
  have hRn : ∀ n : N, n • (R : Subgroup S) = R := fun n =>
      congrArg (fun Q : Sylow r S => (Q : Subgroup S)) (hR n)
  have hNR : N ≤ Subgroup.normalizer ((R.map S.subtype : Subgroup A) : Set A) :=
    fun n hn => (conjAct_smul_eq_iff hNS (R : Subgroup S) ⟨n, hn⟩).mp (hRn ⟨n, hn⟩)
  letI instR := conjAct hNR
  have hdvd : r ∣ Nat.card (R.map S.subtype) := by
    rw [Subgroup.card_map_of_injective S.subtype_injective]
    exact R.dvd_card_of_dvd_card hr
  obtain ⟨b, hb, hb1⟩ := hN.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    (α := R.map S.subtype) hdvd (a := 1) (fun n => smul_one n)
  intro hbot
  have hbS : (b : A) ∈ S := by
    obtain ⟨x, -, hx⟩ := Subgroup.mem_map.mp b.2
    exact hx ▸ x.2
  have hbC : (b : A) ∈ Subgroup.centralizer (N : Set A) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have := congrArg (fun z : R.map S.subtype => (z : A)) (hb ⟨h, hh⟩)
    simp only [conjAct_smul_coe] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  have : (b : A) ∈ (⊥ : Subgroup A) := hbot ▸ ⟨hbC, hbS⟩
  exact hb1 (Subtype.ext (by simpa using this.symm))


omit [Finite A] in
/-- Order formula for `C ⊔ X` when `C` normalises `X`. -/
theorem card_sup_mul_card_inf_of_le_normalizer {X C : Subgroup A}
    (hC : C ≤ Subgroup.normalizer (X : Set A)) :
    Nat.card (C ⊔ X : Subgroup A) * Nat.card (X ⊓ C : Subgroup A) =
      Nat.card X * Nat.card C := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hC
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hC
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient C X hC
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (X.subgroupOf C)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (X.subgroupOf (C ⊔ X))
  have h3 : Nat.card (X.subgroupOf (C ⊔ X)) = Nat.card X :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have h4 : Nat.card (X.subgroupOf C) = Nat.card (X ⊓ C : Subgroup A) := by
    rw [← Subgroup.inf_subgroupOf_right]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  rw [h2, h3, h1, h4, Nat.card_congr e.toEquiv]
  ring

/-- An `r`-subgroup meets a subgroup of order prime to `r` trivially. -/
theorem inf_eq_bot_of_isPGroup {Q : Subgroup A} {r : ℕ} [Fact r.Prime] (hQ : IsPGroup r Q)
    (hr : ¬ r ∣ Nat.card S) : Q ⊓ S = ⊥ := by
  have h1 : IsPGroup r (Q ⊓ S : Subgroup A) := hQ.to_inf_left
  have h2 : Nat.card (Q ⊓ S : Subgroup A) ∣ Nat.card S :=
    Subgroup.card_dvd_of_le inf_le_right
  rcases h1.card_eq_or_dvd with h | h
  · exact Subgroup.eq_bot_of_card_eq _ h
  · exact absurd (h.trans h2) hr

/-- Every `r`-subgroup of `S ⊔ N` has order at most `|N|` (`N` an `r`-group normalising `S`,
`r ∤ |S|`). -/
theorem card_le_of_isPGroup_of_le_sup {N Q : Subgroup A} {r : ℕ} [Fact r.Prime]
    (hN : IsPGroup r N) (hNS : N ≤ Subgroup.normalizer (S : Set A)) (hr : ¬ r ∣ Nat.card S)
    (hQ : IsPGroup r Q) (hQT : Q ≤ S ⊔ N) : Nat.card Q ≤ Nat.card N := by
  have hT : S ⊔ N ≤ Subgroup.normalizer (S : Set A) :=
    sup_le Subgroup.le_normalizer hNS
  have hQS := inf_eq_bot_of_isPGroup hQ hr
  have hNS' := inf_eq_bot_of_isPGroup hN hr
  have h1 := card_sup_mul_card_inf_of_le_normalizer (hQT.trans hT)
  have h2 := card_sup_mul_card_inf_of_le_normalizer hNS
  rw [inf_comm, hQS] at h1
  rw [inf_comm, hNS'] at h2
  simp only [Subgroup.card_bot, mul_one] at h1 h2
  have hpos : 0 < Nat.card S := Nat.card_pos
  have h3 : Nat.card (Q ⊔ S : Subgroup A) ≤ Nat.card (N ⊔ S : Subgroup A) :=
    Nat.card_mono (Set.toFinite _) (sup_le_sup_right (hQT.trans (by rw [sup_comm])) _ |>.trans
      (by simp) : (Q ⊔ S) ≤ (N ⊔ S))
  rw [h1, h2] at h3
  exact Nat.le_of_mul_le_mul_left h3 hpos

/-- If `x ∈ S` normalises `N`, where `N` normalises `S`, `N ⊓ S = ⊥` and `C_S(N) = 1`,
then `x = 1`. -/
theorem eq_one_of_mem_normalizer {N : Subgroup A}
    (hNS : N ≤ Subgroup.normalizer (S : Set A)) (hNS1 : N ⊓ S = ⊥)
    (hC : Subgroup.centralizer (N : Set A) ⊓ S = ⊥) {x : A} (hx : x ∈ S)
    (hxN : x ∈ Subgroup.normalizer (N : Set A)) : x = 1 := by
  have hxc : x ∈ Subgroup.centralizer (N : Set A) := by
    rw [Subgroup.mem_centralizer_iff]
    intro n hn
    have h1 : x * n * x⁻¹ * n⁻¹ ∈ N :=
      N.mul_mem ((Subgroup.mem_normalizer_iff.mp hxN n).mp hn) (N.inv_mem hn)
    have h2 : x * n * x⁻¹ * n⁻¹ ∈ S := by
      have : n * x⁻¹ * n⁻¹ ∈ S := (Subgroup.mem_normalizer_iff.mp (hNS hn) _).mp (S.inv_mem hx)
      have e : x * n * x⁻¹ * n⁻¹ = x * (n * x⁻¹ * n⁻¹) := by group
      rw [e]; exact S.mul_mem hx this
    have h3 : x * n * x⁻¹ * n⁻¹ ∈ N ⊓ S := ⟨h1, h2⟩
    rw [hNS1] at h3
    have h4 : x * n * x⁻¹ * n⁻¹ = 1 := h3
    exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h4)).symm
  have : x ∈ Subgroup.centralizer (N : Set A) ⊓ S := ⟨hxc, hx⟩
  rw [hC] at this
  exact this

/-- Sylow conjugacy for maximal `r`-subgroups of a subgroup `H`. -/
theorem exists_conj_of_maximal {H N₁ N₂ : Subgroup A} {r : ℕ} [Fact r.Prime]
    (h₁ : IsPGroup r N₁) (h₂ : IsPGroup r N₂) (hH₁ : N₁ ≤ H) (hH₂ : N₂ ≤ H)
    (m₁ : ∀ Q : Subgroup A, Q ≤ H → IsPGroup r Q → N₁ ≤ Q → Q = N₁)
    (m₂ : ∀ Q : Subgroup A, Q ≤ H → IsPGroup r Q → N₂ ≤ Q → Q = N₂) :
    ∃ y ∈ H, ∀ x : A, x ∈ N₂ ↔ y⁻¹ * x * y ∈ N₁ := by
  let key : ∀ {M : Subgroup A}, IsPGroup r M → M ≤ H →
      (∀ Q : Subgroup A, Q ≤ H → IsPGroup r Q → M ≤ Q → Q = M) → Sylow r H :=
    fun {M} hM hMH hm => ⟨M.subgroupOf H, ⟨hM.comap_subtype, fun Q hQ hle => by
      have hQ' : IsPGroup r (Q.map H.subtype) := hQ.map _
      have hMQ : M ≤ Q.map H.subtype := fun x hx =>
        ⟨⟨x, hMH hx⟩, hle (show (⟨x, hMH hx⟩ : H) ∈ M.subgroupOf H from hx), rfl⟩
      have := hm _ (by rintro _ ⟨z, -, rfl⟩; exact z.2) hQ' hMQ
      intro z hz
      have : (z : A) ∈ Q.map H.subtype := ⟨z, hz, rfl⟩
      rw [‹Q.map H.subtype = M›] at this
      exact this⟩⟩
  let P₁ : Sylow r H := key h₁ hH₁ m₁
  let P₂ : Sylow r H := key h₂ hH₂ m₂
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq H P₁ P₂
  refine ⟨y, y.2, fun x => ?_⟩
  have hmem := congrArg (fun P : Sylow r H => (P : Subgroup H)) hy
  simp only [Sylow.coe_subgroup_smul] at hmem
  have hz : ∀ z : H, z ∈ (P₂ : Subgroup H) ↔ y⁻¹ * z * y ∈ (P₁ : Subgroup H) := fun z => by
    rw [← hmem, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.smul_def, ← map_inv]
  by_cases hxH : x ∈ H
  · have := hz ⟨x, hxH⟩
    exact this
  · have h1 : x ∉ N₂ := fun h => hxH (hH₂ h)
    have h2 : y⁻¹ * x * y ∉ N₁ := fun h => hxH (by
      have := H.mul_mem (H.mul_mem y.2 (hH₁ h)) (H.inv_mem y.2)
      simpa [mul_assoc] using this)
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- Uniqueness part of step 5: two `N`-invariant Sylow `p`-subgroups of `S` coincide. -/
theorem sylow_eq_of_invariant {N : Subgroup A} {r : ℕ} [Fact r.Prime]
    (hN : IsPGroup r N) (hNS : N ≤ Subgroup.normalizer (S : Set A)) (hr : ¬ r ∣ Nat.card S)
    (hC : Subgroup.centralizer (N : Set A) ⊓ S = ⊥) {p : ℕ} [Fact p.Prime] {P Q : Sylow p S}
    (hP : N ≤ Subgroup.normalizer ((P : Subgroup S).map S.subtype : Set A))
    (hQ : N ≤ Subgroup.normalizer ((Q : Subgroup S).map S.subtype : Set A)) : P = Q := by
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S P Q
  set g : A := (s : A) with hg
  have hQmem : ∀ x : A, x ∈ (Q : Subgroup S).map S.subtype ↔
      g⁻¹ * x * g ∈ (P : Subgroup S).map S.subtype := by
    intro x
    have hmem := congrArg (fun P : Sylow p S => (P : Subgroup S)) hs
    simp only [Sylow.coe_subgroup_smul] at hmem
    have hz : ∀ z : S, z ∈ (Q : Subgroup S) ↔ s⁻¹ * z * s ∈ (P : Subgroup S) := fun z => by
      rw [← hmem, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp [MulAut.smul_def, ← map_inv]
    simp only [Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨z, hz', rfl⟩
      exact ⟨s⁻¹ * z * s, (hz z).mp hz', by simp [hg]⟩
    · rintro ⟨z, hz', hzx⟩
      refine ⟨s * z * s⁻¹, (hz _).mpr (by simpa [mul_assoc] using hz'), ?_⟩
      have : (z : A) = g⁻¹ * x * g := hzx
      simp [hg] at this ⊢
      rw [this]; group
  have hNS1 := inf_eq_bot_of_isPGroup hN hr
  set T := S ⊔ N with hT
  set Pa : Subgroup A := (P : Subgroup S).map S.subtype with hPa
  set H : Subgroup A := T ⊓ Subgroup.normalizer (Pa : Set A) with hH
  set N' : Subgroup A := N.map (MulAut.conj g⁻¹).toMonoidHom with hN'
  have hN'mem : ∀ x : A, x ∈ N' ↔ g * x * g⁻¹ ∈ N := by
    intro x
    simp only [hN', Subgroup.mem_map]
    constructor
    · rintro ⟨n, hn, hx⟩
      have e : g * x * g⁻¹ = n := by rw [← hx]; simp [MulAut.conj_apply, mul_assoc]
      exact e ▸ hn
    · intro h; exact ⟨_, h, by simp [mul_assoc]⟩
  have hgT : g ∈ T := Subgroup.mem_sup_left s.2
  have hNH : N ≤ H := fun n hn => ⟨Subgroup.mem_sup_right hn, hP hn⟩
  have hN'H : N' ≤ H := by
    intro x hx
    have hn : g * x * g⁻¹ ∈ N := (hN'mem x).mp hx
    refine ⟨?_, ?_⟩
    · have : x = g⁻¹ * (g * x * g⁻¹) * g := by group
      rw [this]
      exact T.mul_mem (T.mul_mem (T.inv_mem hgT) (Subgroup.mem_sup_right hn)) hgT
    · refine Subgroup.mem_normalizer_iff''.mpr fun y => ?_
      have h1 := Subgroup.mem_normalizer_iff''.mp (hQ hn) (g * y * g⁻¹)
      simp only [hQmem] at h1
      have e1 : g⁻¹ * (g * y * g⁻¹) * g = y := by group
      have e2 : g⁻¹ * ((g * x * g⁻¹)⁻¹ * (g * y * g⁻¹) * (g * x * g⁻¹)) * g = x⁻¹ * y * x := by
          group
      rw [e1, e2] at h1
      exact h1
  have hHT : H ≤ T := inf_le_left
  have hNmax : ∀ Q : Subgroup A, Q ≤ H → IsPGroup r Q → N ≤ Q → Q = N := fun Q hQH hQp hNQ =>
    (Subgroup.eq_of_le_of_card_ge hNQ
      (card_le_of_isPGroup_of_le_sup hN hNS hr hQp (hQH.trans hHT))).symm
  have hcardN' : Nat.card N' = Nat.card N :=
    Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective
  have hN'p : IsPGroup r N' := hN.map _
  have hN'max : ∀ Q : Subgroup A, Q ≤ H → IsPGroup r Q → N' ≤ Q → Q = N' := fun Q hQH hQp hNQ =>
    (Subgroup.eq_of_le_of_card_ge hNQ
      (hcardN' ▸ card_le_of_isPGroup_of_le_sup hN hNS hr hQp (hQH.trans hHT))).symm
  obtain ⟨y, hyH, hy⟩ := exists_conj_of_maximal hN hN'p hNH hN'H hNmax hN'max
  have hgy : g * y ∈ Subgroup.normalizer (N : Set A) := by
    rw [Subgroup.mem_normalizer_iff]
    intro m
    have := hy (y * m * y⁻¹)
    rw [hN'mem] at this
    have e : y⁻¹ * (y * m * y⁻¹) * y = m := by group
    rw [e] at this
    rw [← this]
    have e2 : g * (y * m * y⁻¹) * g⁻¹ = g * y * m * (g * y)⁻¹ := by group
    rw [e2]
  have hyT : y ∈ ((S ⊔ N : Subgroup A) : Set A) := hyH.1
  rw [Subgroup.coe_mul_of_right_le_normalizer_left S N hNS] at hyT
  obtain ⟨a, ha, n0, hn0, hy'⟩ := hyT
  have hga : g * a ∈ Subgroup.normalizer (N : Set A) := by
    have : g * a = (g * y) * n0⁻¹ := by rw [← hy']; group
    rw [this]
    exact Subgroup.mul_mem _ hgy (Subgroup.inv_mem _ (Subgroup.le_normalizer hn0))
  have hga1 : g * a = 1 :=
    eq_one_of_mem_normalizer hNS hNS1 hC (S.mul_mem s.2 ha) hga
  have hgn : g ∈ Subgroup.normalizer (Pa : Set A) := by
    have h1 : a = y * n0⁻¹ := by rw [← hy']; group
    have h2 : a ∈ Subgroup.normalizer (Pa : Set A) := by
      rw [h1]; exact Subgroup.mul_mem _ hyH.2 (Subgroup.inv_mem _ (hP hn0))
    have : g = a⁻¹ := eq_inv_of_mul_eq_one_left hga1
    rw [this]; exact Subgroup.inv_mem _ h2
  have hPQ : Pa = (Q : Subgroup S).map S.subtype := by
    ext x
    rw [hQmem x]
    exact Subgroup.mem_normalizer_iff''.mp hgn x
  exact Sylow.ext (Subgroup.map_injective S.subtype_injective hPQ)

/-- Step 5 (coprime action, Glauberman's lemma for `r`-groups): an `r`-group `N` normalising `S`,
`r ∤ |S|`, with `C_S(N) = 1`, normalises exactly one Sylow `p`-subgroup of `S`, for every prime
`p`. -/
theorem existsUnique_invariant_sylow {N : Subgroup A} {r : ℕ} [Fact r.Prime]
    (hN : IsPGroup r N) (hNS : N ≤ Subgroup.normalizer (S : Set A)) (hr : ¬ r ∣ Nat.card S)
    (hC : Subgroup.centralizer (N : Set A) ⊓ S = ⊥) (p : ℕ) [Fact p.Prime] :
    ∃! P : Sylow p S, N ≤ Subgroup.normalizer ((P : Subgroup S).map S.subtype : Set A) := by
  letI := conjAct hNS
  have hcard : ¬ r ∣ Nat.card (Sylow p S) := fun hd => hr (hd.trans (by
    have P : Sylow p S := default
    exact (P.card_dvd_index).trans (Subgroup.index_dvd_card _)))
  obtain ⟨P, hP⟩ := hN.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p S) hcard
  have hPn : N ≤ Subgroup.normalizer ((P : Subgroup S).map S.subtype : Set A) := fun n hn =>
    (conjAct_smul_eq_iff hNS (P : Subgroup S) ⟨n, hn⟩).mp
      (congrArg (fun Q : Sylow p S => (Q : Subgroup S)) (hP ⟨n, hn⟩))
  exact ⟨P, hPn, fun Q hQ => (sylow_eq_of_invariant hN hNS hr hC hPn hQ).symm⟩

omit [Finite A] in
/-- A soluble non-trivial group has a last non-trivial term of the derived series. -/
theorem exists_derivedSeries_last (M : Subgroup A) (hM1 : M ≠ ⊥) :
    ∀ l : ℕ, derivedSeries M l = ⊥ → ∃ k, derivedSeries M k ≠ ⊥ ∧ derivedSeries M (k + 1) = ⊥ := by
  intro l
  induction l with
  | zero =>
    intro h
    exfalso
    rw [derivedSeries_zero] at h
    apply hM1
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have : (⟨x, hx⟩ : M) ∈ (⊥ : Subgroup M) := h ▸ Subgroup.mem_top _
    exact congrArg Subtype.val (Subgroup.mem_bot.mp this)
  | succ l ih =>
    intro h
    by_cases h' : derivedSeries M l = ⊥
    · exact ih h'
    · exact ⟨l, h', h⟩

/-- A non-trivial soluble subgroup has a non-trivial normal `r`-subgroup. -/
theorem exists_normal_pgroup (M : Subgroup A) (hM1 : M ≠ ⊥) (hsol : ∃ l, derivedSeries M l = ⊥) :
    ∃ (r : ℕ) (_ : Fact r.Prime) (N : Subgroup A), N ≤ M ∧ N ≠ ⊥ ∧ IsPGroup r N ∧
      M ≤ Subgroup.normalizer (N : Set A) := by
  obtain ⟨l, hl⟩ := hsol
  obtain ⟨k, hk, hk1⟩ := exists_derivedSeries_last M hM1 l hl
  set DM := derivedSeries M k with hDM
  set D : Subgroup A := DM.map M.subtype with hD
  have hDne : Nat.card DM ≠ 1 := fun h => hk (Subgroup.card_eq_one.mp h)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hDne
  haveI : Fact r.Prime := ⟨hr⟩
  have hcomm : ∀ x ∈ D, ∀ y ∈ D, Commute x y := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ derivedSeries M (k + 1) := by
      rw [derivedSeries_succ]; exact Subgroup.commutator_mem_commutator ha hb
    rw [hk1] at h1
    have h2 : a * b * a⁻¹ * b⁻¹ = 1 := h1
    have h3 : a * b = b * a :=
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = b * a := by rw [h2, one_mul]
    have := congrArg (fun z : M => (z : A)) h3
    exact this
  have hconj : ∀ m ∈ M, ∀ x ∈ D, m * x * m⁻¹ ∈ D := by
    rintro m hm _ ⟨a, ha, rfl⟩
    refine ⟨⟨m, hm⟩ * a * ⟨m, hm⟩⁻¹, (derivedSeries_normal M k).conj_mem a ha ⟨m, hm⟩, ?_⟩
    simp
  let N : Subgroup A :=
    { carrier := {x | x ∈ D ∧ ∃ j : ℕ, x ^ (r ^ j) = 1}
      one_mem' := ⟨D.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
        refine ⟨D.mul_mem hx hy, a + b, ?_⟩
        rw [(hcomm x hx y hy).mul_pow, pow_add, pow_mul, ha, one_pow, mul_comm (r ^ a), pow_mul,
          hb, one_pow, one_mul]
      inv_mem' := by
        rintro x ⟨hx, a, ha⟩
        exact ⟨D.inv_mem hx, a, by rw [inv_pow, ha, inv_one]⟩ }
  have hNmem : ∀ x, x ∈ N ↔ x ∈ D ∧ ∃ j : ℕ, x ^ (r ^ j) = 1 := fun x => Iff.rfl
  refine ⟨r, ⟨hr⟩, N, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨⟨a, -, rfl⟩, -⟩; exact a.2
  · intro hN
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' r hrd
    have hzD : ((z : M) : A) ∈ N := by
      refine ⟨⟨z.1, z.2, rfl⟩, 1, ?_⟩
      have : z ^ r = 1 := hz ▸ pow_orderOf_eq_one z
      have := congrArg (fun w : DM => ((w : M) : A)) this
      simpa using this
    rw [hN] at hzD
    have h1 : ((z : M) : A) = 1 := hzD
    have : z = 1 := Subtype.ext (Subtype.ext h1)
    rw [this, orderOf_one] at hz
    exact hr.one_lt.ne hz
  · intro x
    obtain ⟨j, hj⟩ := x.2.2
    exact ⟨j, Subtype.ext hj⟩
  · intro m hm
    rw [Subgroup.mem_normalizer_iff]
    have key : ∀ m ∈ M, ∀ x, x ∈ N → m * x * m⁻¹ ∈ N := by
      rintro m hm x ⟨hx, j, hj⟩
      refine ⟨hconj m hm x hx, j, ?_⟩
      rw [conj_pow, hj]; simp
    intro x
    refine ⟨key m hm x, fun h => ?_⟩
    have := key m⁻¹ (M.inv_mem hm) _ h
    simpa [mul_assoc] using this

/-- **No regular socle.** -/
theorem inf_ne_bot (hS : IsASSocle S) (hsol : ∃ l : ℕ, derivedSeries A l ≤ S) {M : Subgroup A}
    (hM : IsCoatom M) (hMS : M ⊔ S = ⊤) : M ⊓ S ≠ ⊥ := by
  intro hMS1
  obtain ⟨hSn, hSs, hSab, hSc⟩ := hS
  have hS1 : S ≠ ⊥ := by
    intro h
    apply hSab
    subst h
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have h1 : (a : A) = 1 := a.2
    show (a : A) * b = b * a
    rw [h1]; simp
  have hM1 : M ≠ ⊥ := by
    intro h
    subst h
    rw [bot_sup_eq] at hMS
    obtain ⟨g, hg⟩ : ∃ g : A, g ∈ S ∧ g ≠ 1 := by
      obtain ⟨a, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hS1
      exact ⟨a, a.2, fun h => ha (Subtype.ext h)⟩
    have hz : Subgroup.zpowers g = ⊤ :=
      hM.2 _ (bot_lt_iff_ne_bot.mpr (by
        intro h0; exact hg.2 (by simpa using (Subgroup.zpowers_eq_bot.mp h0))))
    apply hSab
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    have ha : (a : A) ∈ Subgroup.zpowers g := hz ▸ Subgroup.mem_top _
    have hb : (b : A) ∈ Subgroup.zpowers g := hz ▸ Subgroup.mem_top _
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hb
    show (a : A) * b = b * a
    rw [← hi, ← hj]
    exact (zpow_mul_comm g i j).symm ▸ rfl
  have hsolM : ∃ l, derivedSeries M l = ⊥ := by
    obtain ⟨l, hl⟩ := hsol
    refine ⟨l, ?_⟩
    have h1 : (derivedSeries M l).map M.subtype ≤ derivedSeries A l :=
      map_derivedSeries_le_derivedSeries M.subtype l
    have h2 : (derivedSeries M l).map M.subtype ≤ M ⊓ S :=
      le_inf (by rintro _ ⟨z, -, rfl⟩; exact z.2) (h1.trans hl)
    rw [hMS1, le_bot_iff] at h2
    exact (Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).mp h2
  obtain ⟨r, hrf, N, hNM, hN1, hNp, hMN⟩ := exists_normal_pgroup M hM1 hsolM
  have hNS : N ≤ Subgroup.normalizer (S : Set A) := fun n _ => by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    exact ⟨fun h => hSn.conj_mem x h n, fun h => by simpa [mul_assoc] using hSn.conj_mem _ h n⁻¹⟩
  have hMS' : M ≤ Subgroup.normalizer (S : Set A) := fun n _ => by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    exact ⟨fun h => hSn.conj_mem x h n, fun h => by simpa [mul_assoc] using hSn.conj_mem _ h n⁻¹⟩
  -- the centralizer of `N` in `S`
  have hcen : ∀ m ∈ Subgroup.normalizer (N : Set A), ∀ x ∈ Subgroup.centralizer (N : Set A),
      m * x * m⁻¹ ∈ Subgroup.centralizer (N : Set A) := by
    intro m hm x hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro h hh
    have h' : m⁻¹ * h * m ∈ N := by
      have := (Subgroup.mem_normalizer_iff''.mp hm h).mp hh
      exact this
    have e := hx _ h'
    calc h * (m * x * m⁻¹) = m * ((m⁻¹ * h * m) * x) * m⁻¹ := by group
      _ = m * (x * (m⁻¹ * h * m)) * m⁻¹ := by rw [e]
      _ = m * x * m⁻¹ * h := by group
  have hC : Subgroup.centralizer (N : Set A) ⊓ S = ⊥ := by
    have hMC : M ≤ Subgroup.normalizer ((Subgroup.centralizer (N : Set A) ⊓ S : Subgroup A) :
        Set A) := by
      intro m hm
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have hmN := hMN hm
      have hmN' : m⁻¹ ∈ Subgroup.normalizer (N : Set A) := Subgroup.inv_mem _ hmN
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hcen m hmN x h1, hSn.conj_mem x h2 m⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · simpa [mul_assoc] using hcen m⁻¹ hmN' _ h1
        · simpa [mul_assoc] using hSn.conj_mem _ h2 m⁻¹
    rcases eq_bot_or_eq_of_inf_eq_bot ⟨hSn, hSs, hSab, hSc⟩ hM hMS hMS1 inf_le_right hMC with h | h
    · exact h
    · exfalso
      have hSC : S ≤ Subgroup.centralizer (N : Set A) := by
        rw [← h]; exact inf_le_left
      have : N ≤ Subgroup.centralizer (S : Set A) := Subgroup.le_centralizer_iff.mp hSC
      rw [hSc] at this
      exact hN1 (le_bot_iff.mp this)
  have hr : ¬ r ∣ Nat.card S := fun hd =>
    centralizer_inf_ne_bot_of_dvd hNp hNS hd hS1 hC
  have hS1c : Nat.card S ≠ 1 := fun h => hS1 (Subgroup.card_eq_one.mp h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hS1c
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP, -⟩ := existsUnique_invariant_sylow hNp hNS hr hC p
  set Pa : Subgroup A := (P : Subgroup S).map S.subtype with hPa
  have hMP : M ≤ Subgroup.normalizer (Pa : Set A) := by
    intro m hm
    letI := conjAct hMS'
    let m' : M := ⟨m, hm⟩
    let Q : Sylow p S := m' • P
    have hQmem : ∀ x : A, x ∈ (Q : Subgroup S).map S.subtype ↔ m⁻¹ * x * m ∈ Pa := by
      intro x
      have hinv : ∀ y : S, ((m'⁻¹ • y : S) : A) = m⁻¹ * y * m := fun y => by
        show ((m'⁻¹ : M) : A) * y * ((m'⁻¹ : M) : A)⁻¹ = _
        simp [m']
      have hQ : ∀ y : S, y ∈ (Q : Subgroup S) ↔ m'⁻¹ • y ∈ (P : Subgroup S) := fun y => by
        show y ∈ m' • (P : Subgroup S) ↔ _
        exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem
      simp only [hPa, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, (hQ y).mp hy, hinv y⟩
      · rintro ⟨z, hz, hzx⟩
        have hxS : x ∈ S := by
          have : m * (z : A) * m⁻¹ ∈ S := hSn.conj_mem _ z.2 m
          have e : x = m * (z : A) * m⁻¹ := by rw [hzx]; group
          rw [e]; exact this
        refine ⟨⟨x, hxS⟩, (hQ _).mpr ?_, rfl⟩
        have : m'⁻¹ • (⟨x, hxS⟩ : S) = z := Subtype.ext ((hinv _).trans hzx.symm)
        rw [this]; exact hz
    have hQP : Q = P := by
      refine (existsUnique_invariant_sylow hNp hNS hr hC p).unique ?_ hP
      intro n hn
      rw [Subgroup.mem_normalizer_iff'']
      intro x
      rw [hQmem, hQmem]
      have hn' : m⁻¹ * n * m ∈ N := (Subgroup.mem_normalizer_iff''.mp (hMN hm) n).mp hn
      have hn'' := Subgroup.mem_normalizer_iff''.mp (hP hn') (m⁻¹ * x * m)
      have e : m⁻¹ * (n⁻¹ * x * n) * m = (m⁻¹ * n * m)⁻¹ * (m⁻¹ * x * m) * (m⁻¹ * n * m) := by
        group
      rw [e]; exact hn''
    rw [Subgroup.mem_normalizer_iff'']
    intro x
    have := hQmem x
    rw [hQP] at this
    exact this
  rcases eq_bot_or_eq_of_inf_eq_bot ⟨hSn, hSs, hSab, hSc⟩ hM hMS hMS1
      (by rintro _ ⟨z, -, rfl⟩; exact z.2) hMP with h | h
  · have h0 : (P : Subgroup S) = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective _ S.subtype_injective).mp h
    have := P.dvd_card_of_dvd_card hpd
    rw [h0, Subgroup.card_bot] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · apply hSab
    have hall : ∀ y : S, y ∈ (P : Subgroup S) := by
      intro y
      have : (y : A) ∈ Pa := by rw [h]; exact y.2
      obtain ⟨z, hz, hzy⟩ := this
      exact (Subtype.ext hzy : z = y) ▸ hz
    have hpg : IsPGroup p S := fun y => by
      obtain ⟨k, hk⟩ := P.isPGroup ⟨y, hall y⟩
      exact ⟨k, by simpa using congrArg (fun z : (P : Subgroup S) => (z : S)) hk⟩
    haveI : Group.IsNilpotent S := IsPGroup.isNilpotent hpg
    haveI := hSs
    letI : CommGroup S := inferInstance
    exact ⟨⟨fun a b => mul_comm a b⟩⟩

end NikolovSegal.MS.LieC
