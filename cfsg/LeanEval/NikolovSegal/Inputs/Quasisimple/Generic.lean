module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Defs
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Index.Merge

/-!
# Generic (CFSG-free) facts on twisted commutators (node `qs-gen`)

NS2 §3–4 and NS12 §4.1.1, pure group theory.
-/

public section

namespace NikolovSegal.Quasisimple

universe u v

variable {S : Type u} [Group S]

theorem prodFin_pad {G : Type*} [Monoid G] {D E : ℕ} (hDE : D ≤ E) (f : Fin E → G)
    (hf : ∀ i : Fin E, D ≤ i.val → f i = 1) :
    prodFin f = prodFin (fun i : Fin D => f (Fin.castLE hDE i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hDE
  unfold prodFin
  rw [List.ofFn_add, List.prod_append]
  have h1 : (List.ofFn fun j : Fin k => f (Fin.natAdd D j)).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact hf _ (by simp)
  rw [h1, mul_one]

/-- Pad a family with trivial entries. -/
def padFn {G : Type*} [One G] {D E : ℕ} (x : Fin D → G) : Fin E → G :=
  fun i => if h : i.val < D then x ⟨i.val, h⟩ else 1

theorem padFn_castLE {G : Type*} [One G] {D E : ℕ} (hDE : D ≤ E) (x : Fin D → G) (i : Fin D) :
    (padFn x : Fin E → G) (Fin.castLE hDE i) = x i := by
  simp [padFn]

theorem padFn_ge {G : Type*} [One G] {D E : ℕ} (x : Fin D → G) (i : Fin E) (h : D ≤ i.val) :
    (padFn x : Fin E → G) i = 1 := by
  simp [padFn, not_lt.2 h]

theorem map_prodFin {G H : Type*} [Monoid G] [Monoid H] {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] (f : F) {n : ℕ} (x : Fin n → G) :
    f (prodFin x) = prodFin (fun i => f (x i)) := by
  unfold prodFin
  rw [map_list_prod, List.map_ofFn]
  rfl

/-- Transport along `≃*`. -/
theorem TwistedCover.of_mulEquiv {T : Type v} [Group T] (e : S ≃* T) {D : ℕ}
    (h : TwistedCover S D) : TwistedCover T D := by
  unfold TwistedCover at h ⊢
  intro α β g
  obtain ⟨x, y, hxy⟩ := h (fun i => e.trans ((α i).trans e.symm))
    (fun i => e.trans ((β i).trans e.symm)) (e.symm g)
  refine ⟨fun i => e (x i), fun i => e (y i), ?_⟩
  have := congrArg e hxy
  simp only [MulEquiv.apply_symm_apply] at this
  rw [this, map_prodFin]
  simp [twistedComm]

theorem AutCover.of_mulEquiv {T : Type v} [Group T] (e : S ≃* T) {M : ℕ}
    (h : AutCover S M) : AutCover T M := by
  unfold AutCover at h ⊢
  intro β
  obtain ⟨a, ha⟩ := h (fun i => e.trans ((β i).trans e.symm))
  refine ⟨fun i => e (a i), fun g => ?_⟩
  obtain ⟨x, hx⟩ := ha (e.symm g)
  refine ⟨fun i => e (x i), ?_⟩
  have := congrArg e hx
  simp only [MulEquiv.apply_symm_apply] at this
  rw [this, map_prodFin]
  simp [twComm]

theorem CommWidthLE.of_mulEquiv {T : Type v} [Group T] (e : S ≃* T) {δ : ℕ}
    (h : CommWidthLE S δ) : CommWidthLE T δ := by
  unfold CommWidthLE at h ⊢
  intro g
  obtain ⟨a, b, hab⟩ := h (e.symm g)
  refine ⟨fun i => e (a i), fun i => e (b i), ?_⟩
  have := congrArg e hab
  simp only [MulEquiv.apply_symm_apply] at this
  rw [this, map_prodFin]
  simp

/-- Monotonicity (pad with trivial factors). -/
theorem TwistedCover.mono {D E : ℕ} (hDE : D ≤ E) (h : TwistedCover S D) : TwistedCover S E := by
  unfold TwistedCover at h ⊢
  intro α β g
  obtain ⟨x, y, hxy⟩ := h (fun i => α (Fin.castLE hDE i)) (fun i => β (Fin.castLE hDE i)) g
  refine ⟨padFn x, padFn y, ?_⟩
  rw [hxy, prodFin_pad hDE]
  · simp [padFn_castLE]
  · intro i hi
    simp [padFn_ge x i hi, padFn_ge y i hi, twistedComm]

theorem AutCover.mono {M N : ℕ} (hMN : M ≤ N) (h : AutCover S M) : AutCover S N := by
  unfold AutCover at h ⊢
  intro β
  obtain ⟨a, ha⟩ := h (fun i => β (Fin.castLE hMN i))
  refine ⟨padFn a, fun g => ?_⟩
  obtain ⟨x, hx⟩ := ha g
  refine ⟨padFn x, ?_⟩
  rw [hx, prodFin_pad hMN]
  · simp [padFn_castLE]
  · intro i hi
    simp [padFn_ge x i hi, twComm]

theorem CommWidthLE.mono {δ ε : ℕ} (h' : δ ≤ ε) (h : CommWidthLE S δ) : CommWidthLE S ε := by
  unfold CommWidthLE at h ⊢
  intro g
  obtain ⟨a, b, hab⟩ := h g
  refine ⟨padFn a, padFn b, ?_⟩
  rw [hab, prodFin_pad h']
  · simp [padFn_castLE]
  · intro i hi
    simp [padFn_ge a i hi, padFn_ge b i hi]

/-- Moving constants through twisted commutators (NS2 Lemma 4.1, `a[xa,β] = [x,β]a^β`). -/
theorem exists_const_shift (n : ℕ) : ∀ (c : Fin n → S) (γ : Fin n → MulAut S) (d : S),
    ∃ D : S, ∀ x : Fin n → S, ∃ z : Fin n → S,
      d * prodFin (fun i => c i * twComm (γ i) (z i)) =
                              prodFin (fun i => twComm (γ i) (x i)) * D := by
  induction n with
  | zero =>
    intro c γ d
    exact ⟨d, fun x => ⟨x, by simp [prodFin]⟩⟩
  | succ n ih =>
    intro c γ d
    obtain ⟨D, hD⟩ := ih (fun i => c i.succ) (fun i => γ i.succ) (γ 0 (d * c 0))
    refine ⟨D, fun x => ?_⟩
    obtain ⟨z, hz⟩ := hD (fun i => x i.succ)
    refine ⟨Fin.cons (x 0 * (d * c 0)) z, ?_⟩
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    have e1 : d * (c 0 * twComm (γ 0) (x 0 * (d * c 0)) *
      (List.ofFn fun i : Fin n => c i.succ * twComm (γ i.succ) (z i)).prod) =
        (d * c 0 * twComm (γ 0) (x 0 * (d * c 0))) *
          (List.ofFn fun i : Fin n => c i.succ * twComm (γ i.succ) (z i)).prod := by
      group
    have e2 : d * c 0 * twComm (γ 0) (x 0 * (d * c 0)) = twComm (γ 0) (x 0) * γ 0 (d * c 0) := by
      simp [twComm]; group
    rw [e1, e2, mul_assoc]
    have := hz
    simp only [prodFin] at this
    rw [this]
    group

/-- NS2 Lemma 4.1 (`untwisted`): an `AutCover` gives a `TwistedCover` with the same number of
factors. -/
theorem TwistedCover.of_autCover {M : ℕ} (h : AutCover S M) : TwistedCover S M := by
  unfold TwistedCover
  intro α β g
  obtain ⟨a, ha⟩ := h β
  obtain ⟨D, hD⟩ := exists_const_shift M (fun i => (α i)⁻¹ (a i)⁻¹ * a i)
    (fun i => β i * MulAut.conj (a i)) 1
  obtain ⟨x, hx⟩ := ha (g * D⁻¹)
  obtain ⟨z, hz⟩ := hD x
  refine ⟨fun i => ((α i)⁻¹ (a i)⁻¹)⁻¹, fun i => a i * z i * (a i)⁻¹, ?_⟩
  have key : ∀ i, twistedComm (α i) (β i) (((α i)⁻¹ (a i)⁻¹)⁻¹) (a i * z i * (a i)⁻¹) =
      (α i)⁻¹ (a i)⁻¹ * a i * twComm (β i * MulAut.conj (a i)) (z i) := by
    intro i
    simp [twistedComm, twComm]
    group
  simp only [key]
  rw [one_mul] at hz
  rw [hz, ← hx]
  group

/-- `AutCover` with all `βᵢ = 1` gives commutator width. -/
theorem CommWidthLE.of_autCover {M : ℕ} (h : AutCover S M) : CommWidthLE S M := by
  unfold CommWidthLE
  intro g
  obtain ⟨a, ha⟩ := h (fun _ => 1)
  obtain ⟨x, hx⟩ := ha g
  refine ⟨fun i => (x i)⁻¹, a, ?_⟩
  rw [hx]
  refine congrArg prodFin (funext fun i => ?_)
  simp [twComm]
  group

/-- Moving constants to the end through commutators (NS12 Lemma `inn`: the commutator set is
normal). -/
theorem exists_comm_shift (n : ℕ) : ∀ (t : Fin n → S) (d : S),
    ∃ D : S, ∀ a b : Fin n → S, ∃ a' b' : Fin n → S,
      d * prodFin (fun i => (a' i * b' i * (a' i)⁻¹ * (b' i)⁻¹) * t i) =
        prodFin (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) * D := by
  induction n with
  | zero =>
    intro t d
    exact ⟨d, fun a b => ⟨a, b, by simp [prodFin]⟩⟩
  | succ n ih =>
    intro t d
    obtain ⟨D, hD⟩ := ih (fun i => t i.succ) (d * t 0)
    refine ⟨D, fun a b => ?_⟩
    obtain ⟨a', b', h⟩ := hD (fun i => a i.succ) (fun i => b i.succ)
    refine ⟨Fin.cons (d⁻¹ * a 0 * d) a', Fin.cons (d⁻¹ * b 0 * d) b', ?_⟩
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    simp only [prodFin] at h
    have e1 : d * ((d⁻¹ * a 0 * d * (d⁻¹ * b 0 * d) * (d⁻¹ * a 0 * d)⁻¹ * (d⁻¹ * b 0 * d)⁻¹ * t 0) *
        (List.ofFn fun i : Fin n => (a' i * b' i * (a' i)⁻¹ * (b' i)⁻¹) * t i.succ).prod) =
        (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) * (d * t 0 *
          (List.ofFn fun i : Fin n => (a' i * b' i * (a' i)⁻¹ * (b' i)⁻¹) * t i.succ).prod) := by
      group
    rw [e1, h]
    group

/-- NS12 Lemma `inn` + commutator width: twisted commutators with inner automorphisms. -/
theorem twistedCoverIn_inner {δ : ℕ} (h : CommWidthLE S δ) :
    TwistedCoverIn S (MulAut.conj (G := S)).range δ := by
  unfold TwistedCoverIn
  intro α β hα hβ g
  choose p hp using hα
  choose q hq using hβ
  obtain ⟨D, hD⟩ := exists_comm_shift δ (fun i => (p i)⁻¹ * q i * p i * (q i)⁻¹) 1
  obtain ⟨a, b, hab⟩ := h (g * D⁻¹)
  obtain ⟨a', b', h'⟩ := hD a b
  refine ⟨fun i => (p i)⁻¹ * ((p i)⁻¹ * (q i))⁻¹ * (a' i)⁻¹ * ((p i)⁻¹ * (q i)) * (q i)⁻¹ * p i,
    fun i => ((p i)⁻¹ * (q i))⁻¹ * (b' i)⁻¹ * ((p i)⁻¹ * (q i)) * p i, ?_⟩
  have : g = prodFin (fun i => (a i * b i * (a i)⁻¹ * (b i)⁻¹)) * D := by rw [← hab]; group
  rw [this, ← h', one_mul]
  refine congrArg prodFin (funext fun i => ?_)
  rw [← hp i, ← hq i]
  simp only [twistedComm, MulAut.conj_apply]
  group

/-- NS12 Prop. `bigred`/`firstredn`, surjective form: passing to a normal subgroup of index `≤ n`
costs a factor `n ^ 2` (merge blocks with Lemma `T...T`, move constants with Lemma `T-conj`). -/
theorem TwistedCoverIn.of_normal_index [Finite S] {Γ Δ : Subgroup (MulAut S)} (hΔΓ : Δ ≤ Γ)
    (hN : (Δ.subgroupOf Γ).Normal) {n : ℕ} (hn : (Δ.subgroupOf Γ).index ≤ n) (hn0 : 0 < n) {D : ℕ}
    (h : TwistedCoverIn S Δ D) : TwistedCoverIn S Γ (n ^ 2 * D) :=
  Index.of_normal_index hn h

/-- Combining the two: commutator width `δ` and `|Out S| ≤ n` give `TwistedCover (n²δ)`. -/
theorem TwistedCover.of_commWidth_outer [Finite S] {δ n : ℕ}
    (h : CommWidthLE S δ) (hn : (MulAut.conj (G := S)).range.index ≤ n) (hn0 : 0 < n) :
    TwistedCover S (n ^ 2 * δ) := by
  haveI : (MulAut.conj (G := S)).range.Normal := ⟨by
    rintro _ ⟨a, rfl⟩ α
    exact ⟨α a, by ext x; simp [MulAut.conj_apply]⟩⟩
  have hn' : ((MulAut.conj (G := S)).range.subgroupOf ⊤).index ≤ n := by
    have : ((MulAut.conj (G := S)).range.subgroupOf ⊤).index = (MulAut.conj (G := S)).range.index :=
      (Subgroup.relIndex_top_right _ : Subgroup.relIndex _ ⊤ = _)
    omega
  have h1 := TwistedCoverIn.of_normal_index (Γ := ⊤) (Δ := (MulAut.conj (G := S)).range)
    le_top inferInstance (n := n) hn' hn0 (twistedCoverIn_inner h)
  intro α β g
  exact h1 α β (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _) g

/-- Products of exactly `k` commutators. -/
def commProd (S : Type u) [Group S] (k : ℕ) : Set S :=
  {g | ∃ a b : Fin k → S, g = prodFin fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹}

theorem one_mem_commProd (k : ℕ) : (1 : S) ∈ commProd S k :=
  ⟨fun _ => 1, fun _ => 1, by simp [prodFin]⟩

theorem commProd_mono_succ (k : ℕ) : commProd S k ⊆ commProd S (k + 1) := by
  intro g ⟨a, b, hg⟩
  refine ⟨Fin.snoc a 1, Fin.snoc b 1, ?_⟩
  simp only [prodFin, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hg]
  simp [prodFin]

theorem commProd_mul (k : ℕ) {w : S} (hw : w ∈ commProd S k) (x y : S) :
    w * (x * y * x⁻¹ * y⁻¹) ∈ commProd S (k + 1) := by
  obtain ⟨a, b, hg⟩ := hw
  refine ⟨Fin.snoc a x, Fin.snoc b y, ?_⟩
  simp only [prodFin, List.ofFn_succ', List.prod_concat, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hg]

theorem commProd_stable [Finite S] (h : commutator S = ⊤) {k : ℕ}
    (hk : commProd S k = commProd S (k + 1)) : commProd S k = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  have hg : g ∈ commutator S := by rw [h]; trivial
  have hc : ∀ x y : S, ∀ w ∈ commProd S k, w * (x * y * x⁻¹ * y⁻¹) ∈ commProd S k := by
    intro x y w hw
    rw [hk]; exact commProd_mul k hw x y
  have hP : ∀ x ∈ commutator S, ∀ w ∈ commProd S k, w * x ∈ commProd S k := by
    intro x hx
    rw [commutator_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨x, y, rfl⟩ := hx
      intro w hw
      simpa [commutatorElement_def] using hc x y w hw
    | one => intro w hw; simpa using hw
    | mul x y _ _ hx hy => intro w hw; rw [← mul_assoc]; exact hy _ (hx w hw)
    | inv x hxm hx =>
      intro w hw
      have hpow : ∀ n : ℕ, ∀ w ∈ commProd S k, w * x ^ n ∈ commProd S k := by
        intro n
        induction n with
        | zero => intro w hw; simpa using hw
        | succ n ihn => intro w hw; rw [pow_succ, ← mul_assoc]; exact hx _ (ihn w hw)
      have hord : 0 < orderOf x := orderOf_pos x
      have : x⁻¹ = x ^ (orderOf x - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [this]; exact hpow _ w hw
  simpa using hP g hg 1 (one_mem_commProd k)

/-- In a finite group, every element of the derived subgroup is a product of `Nat.card G`
commutators; so a finite perfect group has commutator width `≤ |S|`. -/
theorem CommWidthLE.of_perfect [Finite S] (h : commutator S = ⊤) : CommWidthLE S (Nat.card S) := by
  have mono : Monotone (commProd S) := monotone_nat_of_le_succ commProd_mono_succ
  have hex : ∃ k < Nat.card S, commProd S k = commProd S (k + 1) := by
    by_contra hne
    push Not at hne
    have hcard : ∀ k ≤ Nat.card S, k + 1 ≤ (commProd S k).ncard := by
      intro k
      induction k with
      | zero =>
        intro _
        exact (Set.ncard_pos (Set.toFinite _)).2 ⟨1, one_mem_commProd 0⟩
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have hss : commProd S k ⊂ commProd S (k + 1) :=
          lt_of_le_of_ne (commProd_mono_succ k) (hne k (by omega))
        have := Set.ncard_lt_ncard hss (Set.toFinite _)
        omega
    have h1 := hcard (Nat.card S) le_rfl
    have h2 : (commProd S (Nat.card S)).ncard ≤ Nat.card S := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  obtain ⟨k, hk, hkk⟩ := hex
  have hall := commProd_stable h hkk
  intro g
  have : g ∈ commProd S (Nat.card S) := mono hk.le (by rw [hall]; trivial)
  exact this

/-- Finitely many groups are free: for finite non-abelian simple `S` of order `≤ C`, a
`TwistedCover` with a bound depending only on `C`. -/
theorem exists_twistedCover_of_card_le (C : ℕ) : ∃ D : ℕ, ∀ (S : Type u) [Group S],
    IsNonabSimple S → Nat.card S ≤ C → TwistedCover S D := by
  refine ⟨(C.factorial) ^ 2 * C, fun S _ hS hC => ?_⟩
  obtain ⟨hfin, hsimple, hnc⟩ := hS
  have hperf : commutator S = ⊤ := by
    rcases (inferInstance : (commutator S).Normal).eq_bot_or_eq_top with h | h
    · exfalso
      apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have hm : a * b * a⁻¹ * b⁻¹ ∈ commutator S := by
        rw [commutator_eq_closure]
        exact Subgroup.subset_closure ⟨a, b, by simp [commutatorElement_def]⟩
      rw [h, Subgroup.mem_bot] at hm
      exact (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hm))
    · exact h
  set n := Nat.card (MulAut S) with hn
  have hn0 : 0 < n := Nat.card_pos
  have hidx : (MulAut.conj (G := S)).range.index ≤ n :=
    Nat.le_of_dvd hn0 (Subgroup.index_dvd_card _)
  have hnC : n ≤ C.factorial := by
    calc n ≤ Nat.card (Equiv.Perm S) :=
          Nat.card_le_card_of_injective _ (fun e₁ e₂ (h : e₁.toEquiv = e₂.toEquiv) =>
            MulEquiv.ext (fun x => congrArg (fun f => f x) h) :
              Function.Injective (fun e : MulAut S => e.toEquiv))
      _ = (Nat.card S).factorial := Nat.card_perm
      _ ≤ C.factorial := Nat.factorial_le hC
  have h1 := TwistedCover.of_commWidth_outer (CommWidthLE.of_perfect hperf) hidx hn0
  exact h1.mono (Nat.mul_le_mul (Nat.pow_le_pow_left hnC 2) hC)

end NikolovSegal.Quasisimple
