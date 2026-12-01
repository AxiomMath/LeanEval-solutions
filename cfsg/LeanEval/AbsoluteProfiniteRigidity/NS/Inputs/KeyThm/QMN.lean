module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.GroupTheory.Commutator.Basic

/-! # Quasi-minimal normal subgroups (NS 2007 I, Lemma 4.2, without acceptability) — node `kt-qmn` -/

public section

open scoped commutatorElement

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- `N` is a quasi-minimal normal subgroup: `1 < N = [N,G]`, minimal with this property. -/
@[expose] def IsQMN (N : Subgroup G) : Prop :=
  N.Normal ∧ ⁅N, (⊤ : Subgroup G)⁆ = N ∧ N ≠ ⊥ ∧
    ∀ M : Subgroup G, M.Normal → M ≤ N → ⁅M, (⊤ : Subgroup G)⁆ = M → M ≠ ⊥ → M = N

/-- `Z` is the (unique) maximal normal subgroup of `G` properly contained in `N`. -/
@[expose] def IsZOf (N Z : Subgroup G) : Prop :=
  Z.Normal ∧ Z < N ∧ ∀ M : Subgroup G, M.Normal → M < N → M ≤ Z

/-- Iterated commutator with `G`: `[M,_k G]`. -/
@[expose] def cIter (k : ℕ) (M : Subgroup G) : Subgroup G :=
  (fun X : Subgroup G => ⁅X, (⊤ : Subgroup G)⁆)^[k] M

theorem cIter_zero (M : Subgroup G) : cIter 0 M = M := rfl

theorem cIter_succ (k : ℕ) (M : Subgroup G) :
    cIter (k + 1) M = cIter k ⁅M, (⊤ : Subgroup G)⁆ := by
  simp only [cIter, Function.iterate_succ_apply]

theorem cIter_succ' (k : ℕ) (M : Subgroup G) :
    cIter (k + 1) M = ⁅cIter k M, (⊤ : Subgroup G)⁆ := by
  simp only [cIter, Function.iterate_succ_apply']

theorem cIter_normal (k : ℕ) (M : Subgroup G) [M.Normal] : (cIter k M).Normal := by
  induction k with
  | zero => simpa [cIter_zero] using ‹M.Normal›
  | succ k ih => rw [cIter_succ']; exact Subgroup.commutator_normal _ _

theorem cIter_succ_le (k : ℕ) (M : Subgroup G) [M.Normal] : cIter (k + 1) M ≤ cIter k M := by
  haveI := cIter_normal k M
  rw [cIter_succ']
  exact Subgroup.commutator_le_left _ _

theorem cIter_antitone (M : Subgroup G) [M.Normal] : Antitone (fun k => cIter k M) :=
  antitone_nat_of_succ_le fun k => cIter_succ_le k M

theorem cIter_le (k : ℕ) (M : Subgroup G) [M.Normal] : cIter k M ≤ M :=
  cIter_antitone M (Nat.zero_le k)

theorem comm_top_sup (A B : Subgroup G) [A.Normal] [B.Normal] :
    ⁅A ⊔ B, (⊤ : Subgroup G)⁆ = ⁅A, (⊤ : Subgroup G)⁆ ⊔ ⁅B, (⊤ : Subgroup G)⁆ := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro x hx g _
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    have h : ⁅a * b, g⁆ = (a * ⁅b, g⁆ * a⁻¹) * ⁅a, g⁆ := by
      simp only [commutatorElement_def]; group
    rw [h]
    refine Subgroup.mul_mem _ (Subgroup.mem_sup_right ?_) (Subgroup.mem_sup_left ?_)
    · exact (Subgroup.commutator_normal B ⊤).conj_mem _
        (Subgroup.commutator_mem_commutator hb trivial) a
    · exact Subgroup.commutator_mem_commutator ha trivial
  · exact sup_le (Subgroup.commutator_mono le_sup_left le_rfl)
      (Subgroup.commutator_mono le_sup_right le_rfl)

theorem cIter_sup (k : ℕ) (A B : Subgroup G) [A.Normal] [B.Normal] :
    cIter k (A ⊔ B) = cIter k A ⊔ cIter k B := by
  induction k generalizing A B with
  | zero => rfl
  | succ k ih =>
    rw [cIter_succ, cIter_succ, cIter_succ, comm_top_sup]
    haveI := Subgroup.commutator_normal A ⊤
    haveI := Subgroup.commutator_normal B ⊤
    exact ih _ _

theorem comm_mul_left_of_commute {Q : Type*} [Group Q] {a : Q} (ha : ∀ t, Commute a t) (x w : Q) :
    ⁅a * x, w⁆ = ⁅x, w⁆ := by
  have : ⁅a * x, w⁆ = (a * (x * w * x⁻¹) * a⁻¹) * w⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [this, (ha _).mul_inv_cancel]
  simp only [commutatorElement_def]

theorem comm_mul_both_of_commute {Q : Type*} [Group Q] {a b : Q} (ha : ∀ t, Commute a t)
    (hb : ∀ t, Commute b t) (x z : Q) : ⁅a * x, b * z⁆ = ⁅x, z⁆ := by
  rw [comm_mul_left_of_commute ha, ← commutatorElement_inv, comm_mul_left_of_commute hb,
    commutatorElement_inv]

theorem comm_mem_of_central_mod (K M : Subgroup G) [K.Normal] (hKM : K ≤ M) {y y' m m' : G}
    (hy : ∀ t, ⁅y, t⁆ ∈ K) (hy' : ∀ t, ⁅y', t⁆ ∈ K) (hm : m ∈ M) (hm' : m' ∈ M) :
    ⁅y * m, y' * m'⁆ ∈ M := by
  have cen : ∀ {c : G}, (∀ t, ⁅c, t⁆ ∈ K) → ∀ t : G ⧸ K, Commute (QuotientGroup.mk c : G ⧸ K) t := by
    intro c hc t
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
    have h1 : (QuotientGroup.mk ⁅c, t⁆ : G ⧸ K) = 1 := (QuotientGroup.eq_one_iff _).mpr (hc t)
    rw [commutatorElement_def] at h1
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    exact (commutatorElement_eq_one_iff_commute (g₁ := (QuotientGroup.mk c : G ⧸ K))
      (g₂ := (QuotientGroup.mk t : G ⧸ K))).mp (by rw [commutatorElement_def]; exact h1)
  have hq : (QuotientGroup.mk ⁅y * m, y' * m'⁆ : G ⧸ K) = QuotientGroup.mk ⁅m, m'⁆ := by
    have := comm_mul_both_of_commute (cen hy) (cen hy') (QuotientGroup.mk m : G ⧸ K)
      (QuotientGroup.mk m')
    simpa [commutatorElement_def] using this
  have := (QuotientGroup.eq).mp hq.symm
  have h2 := hKM this
  have h3 : ⁅m, m'⁆ ∈ M := by
    rw [commutatorElement_def]
    exact M.mul_mem (M.mul_mem (M.mul_mem hm hm') (M.inv_mem hm)) (M.inv_mem hm')
  have := M.mul_mem h3 h2
  rwa [mul_inv_cancel_left] at this

theorem cIter_fixed (k : ℕ) (N : Subgroup G) (h : ⁅N, (⊤ : Subgroup G)⁆ = N) : cIter k N = N := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cIter_succ', ih, h]

/-- Three-subgroup lemma modulo a normal subgroup. -/
theorem three_sub (K : Subgroup G) [K.Normal] (A B C : Subgroup G)
    (h1 : ⁅⁅B, C⁆, A⁆ ≤ K) (h2 : ⁅⁅C, A⁆, B⁆ ≤ K) : ⁅⁅A, B⁆, C⁆ ≤ K := by
  let q := QuotientGroup.mk' K
  have key : ∀ X Y Z : Subgroup G,
      ⁅⁅X, Y⁆, Z⁆ ≤ K ↔ ⁅⁅X.map q, Y.map q⁆, Z.map q⁆ = ⊥ := by
    intro X Y Z
    rw [← Subgroup.map_commutator, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  rw [key] at h1 h2 ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2

theorem exists_isQMN [Finite G] (H : Subgroup G) [H.Normal] (hH : ⁅H, (⊤ : Subgroup G)⁆ = H)
    (hne : H ≠ ⊥) : ∃ N ≤ H, IsQMN N := by
  let S : Set (Subgroup G) :=
    {M | M.Normal ∧ M ≤ H ∧ ⁅M, (⊤ : Subgroup G)⁆ = M ∧ M ≠ ⊥}
  have hS : S.Nonempty := ⟨H, ‹_›, le_rfl, hH, hne⟩
  obtain ⟨N, hNS, hmin⟩ := wellFounded_lt.has_min S hS
  obtain ⟨hNn, hNH, hNc, hN0⟩ := hNS
  refine ⟨N, hNH, hNn, hNc, hN0, fun M hM hMN hMc hM0 => ?_⟩
  exact eq_of_le_of_not_lt hMN (hmin M ⟨hM, hMN.trans hNH, hMc, hM0⟩)

theorem IsQMN.exists_cIter_eq_bot [Finite G] {N : Subgroup G} (hN : IsQMN N) :
    ∀ M : Subgroup G, M.Normal → M < N → ∃ k, cIter k M = ⊥ := by
  intro M
  induction M using WellFoundedLT.induction with
  | _ M ih =>
    intro hM hlt
    by_cases h0 : M = ⊥
    · exact ⟨0, h0⟩
    · have hle : ⁅M, (⊤ : Subgroup G)⁆ ≤ M := Subgroup.commutator_le_left _ _
      have hne : ⁅M, (⊤ : Subgroup G)⁆ ≠ M := fun h => absurd (hN.2.2.2 M hM hlt.le h h0) hlt.ne
      have hlt' : ⁅M, (⊤ : Subgroup G)⁆ < M := lt_of_le_of_ne hle hne
      haveI := hM
      obtain ⟨k, hk⟩ := ih _ hlt' (Subgroup.commutator_normal _ _) (hlt'.trans hlt)
      exact ⟨k + 1, by rw [cIter_succ]; exact hk⟩

theorem IsQMN.sup_lt [Finite G] {N A B : Subgroup G} (hN : IsQMN N) (hA : A.Normal) (hB : B.Normal)
    (hAN : A < N) (hBN : B < N) : A ⊔ B < N := by
  refine lt_of_le_of_ne (sup_le hAN.le hBN.le) fun h => ?_
  obtain ⟨a, ha⟩ := hN.exists_cIter_eq_bot A hA hAN
  obtain ⟨b, hb⟩ := hN.exists_cIter_eq_bot B hB hBN
  haveI := hA
  haveI := hB
  have h1 : cIter (max a b) A = ⊥ := by
    have := cIter_antitone A (le_max_left a b)
    exact le_bot_iff.mp (ha ▸ this)
  have h2 : cIter (max a b) B = ⊥ := by
    have := cIter_antitone B (le_max_right a b)
    exact le_bot_iff.mp (hb ▸ this)
  have := cIter_sup (max a b) A B
  rw [h, cIter_fixed _ _ hN.2.1, h1, h2, sup_bot_eq] at this
  exact hN.2.2.1 this

theorem IsQMN.exists_isZOf [Finite G] {N : Subgroup G} (hN : IsQMN N) : ∃ Z, IsZOf N Z := by
  let P : Set (Subgroup G) := {M | M.Normal ∧ M < N}
  have hP : P.Nonempty := ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hN.2.2.1⟩
  obtain ⟨Z, ⟨hZn, hZN⟩, hmax⟩ := wellFounded_gt.has_min P hP
  refine ⟨Z, hZn, hZN, fun M hM hMN => ?_⟩
  have hlt := hN.sup_lt hZn hM hZN hMN
  have : Z ⊔ M = Z := by
    by_contra hne
    haveI := hZn
    haveI := hM
    exact hmax (Z ⊔ M) ⟨inferInstance, hlt⟩ (lt_of_le_of_ne le_sup_left (Ne.symm hne))
  exact this ▸ le_sup_right

theorem IsZOf.le_frattini [Finite G] {N Z : Subgroup G} (hN : IsQMN N) (hZ : IsZOf N Z) :
    Z ≤ frattini G := by
  haveI := hZ.1
  haveI := hN.1
  obtain ⟨k, hk⟩ := hN.exists_cIter_eq_bot Z hZ.1 hZ.2.1
  unfold frattini Order.radical
  refine le_sInf ?_
  rintro _ ⟨M, rfl⟩
  refine le_iInf fun hM' => ?_
  have hM : IsCoatom M := hM'
  by_contra hZM
  have hex : ∃ i, cIter i Z ≤ M := ⟨k, hk ▸ bot_le⟩
  classical
  have hi0 : Nat.find hex ≠ 0 := fun h => hZM (by have := Nat.find_spec hex; rwa [h] at this)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hle : cIter (i + 1) Z ≤ M := by simpa [hi] using Nat.find_spec hex
  have hnle : ¬ cIter i Z ≤ M := Nat.find_min hex (by omega)
  set Y := cIter i Z with hY
  haveI : Y.Normal := cIter_normal i Z
  haveI : (cIter (i + 1) Z).Normal := cIter_normal (i + 1) Z
  have hYZ : Y ≤ Z := cIter_le i Z
  have hYN : Y ≤ N := hYZ.trans hZ.2.1.le
  have htop : Y ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right fun h =>
    hnle (h ▸ le_sup_left))
  have hcen : ∀ y ∈ Y, ∀ t : G, ⁅y, t⁆ ∈ cIter (i + 1) Z := fun y hy t => by
    rw [cIter_succ']; exact Subgroup.commutator_mem_commutator hy trivial
  have hK : ⁅N, (⊤ : Subgroup G)⁆ ≤ M := by
    rw [Subgroup.commutator_le]
    intro h _ g _
    obtain ⟨y, hy, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      (htop ▸ (Subgroup.mem_top h) : h ∈ Y ⊔ M)
    obtain ⟨y', hy', m', hm', rfl⟩ := Subgroup.mem_sup_of_normal_left.mp
      (htop ▸ (Subgroup.mem_top g) : g ∈ Y ⊔ M)
    exact comm_mem_of_central_mod _ M hle (hcen y hy) (hcen y' hy') hm hm'
  rw [hN.2.1] at hK
  exact hnle (hYN.trans hK)

theorem IsZOf.commutator_H_eq_bot [Finite G] {N Z H : Subgroup G} [H.Normal] (hN : IsQMN N)
    (hZ : IsZOf N Z) (hNH : N ≤ H) (hH : ⁅H, (⊤ : Subgroup G)⁆ = H) : ⁅Z, H⁆ = ⊥ := by
  haveI := hZ.1
  obtain ⟨k, hk⟩ := hN.exists_cIter_eq_bot Z hZ.1 hZ.2.1
  have step : ∀ i, ⁅cIter (i + 1) Z, H⁆ = ⊥ → ⁅cIter i Z, H⁆ = ⊥ := by
    intro i h
    haveI : (cIter i Z).Normal := cIter_normal i Z
    set Y := cIter i Z with hY
    have h3 : ⁅⁅H, (⊤ : Subgroup G)⁆, Y⁆ ≤ ⁅⁅Y, H⁆, (⊤ : Subgroup G)⁆ := by
      refine three_sub _ H ⊤ Y ?_ le_rfl
      rw [Subgroup.commutator_comm (⊤ : Subgroup G) Y, ← cIter_succ', h]
      exact bot_le
    rw [hH, Subgroup.commutator_comm] at h3
    set W := ⁅Y, H⁆ with hW
    haveI : W.Normal := Subgroup.commutator_normal _ _
    have hWY : W ≤ Y := Subgroup.commutator_le_left _ _
    have hWN : W < N := lt_of_le_of_lt (hWY.trans (cIter_le i Z)) hZ.2.1
    have hc : ⁅W, (⊤ : Subgroup G)⁆ = W :=
      le_antisymm (Subgroup.commutator_le_left _ _) (h3.trans le_rfl)
    by_contra hne
    exact hWN.ne (hN.2.2.2 W inferInstance hWN.le hc hne)
  have : ∀ n i, k ≤ i + n → ⁅cIter i Z, H⁆ = ⊥ := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have : cIter i Z ≤ ⊥ := hk ▸ cIter_antitone Z (by omega)
      rw [le_bot_iff.mp this]; exact Subgroup.commutator_bot_left _
    | succ n ih => intro i hi; exact step i (ih (i + 1) (by omega))
  exact this k 0 (by omega)

/-- Case split: `N` is perfect or `[N,N] ≤ Z`. -/
theorem IsZOf.perfect_or_le {N Z : Subgroup G} (hN : IsQMN N) (hZ : IsZOf N Z) :
    ⁅N, N⁆ = N ∨ ⁅N, N⁆ ≤ Z := by
  haveI := hN.1
  rcases (Subgroup.commutator_le_self N).lt_or_eq with h | h
  · exact Or.inr (hZ.2.2 _ (Subgroup.commutator_normal _ _) h)
  · exact Or.inl h

end NikolovSegal.KeyThm
