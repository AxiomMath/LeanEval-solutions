module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Merging twisted commutators (node `qs-idx`)

NS12 §4.1.1, Lemmas `T...T` and `T-conj`, in a constant-free form: with `x^α = α x`,

* `T_{α₂∘α₁, β₂}(a, d) = T_{α₁,β₁}(a, 1) · T_{α₂,β₂}(α₁ a, d)`,
* `T_{α₁, β₂∘β₁}(u, v) = T_{α₁,β₁}(u, v) · T_{α₂,β₂}(1, β₁ v)`.

So no conjugation of constants is needed, and `TwistedCoverIn.of_normal_index` follows by a
pigeonhole on prefix products of the automorphisms in `Γ ⧸ Δ`, done twice.
-/

public section

namespace NikolovSegal.Quasisimple.Index

universe u

variable {S : Type u} [Group S]

/-- Membership in the product set `T_{q₁}(S,S) ⋯ T_{q_k}(S,S)`. -/
def XL : List (MulAut S × MulAut S) → S → Prop
  | [], g => g = 1
  | q :: L, g => ∃ x y h, XL L h ∧ g = twistedComm q.1 q.2 x y * h

/-- The product set of `L` contains every `T_{γ,δ}(x,y)`. -/
def Cov (γ δ : MulAut S) (L : List (MulAut S × MulAut S)) : Prop :=
  ∀ x y, XL L (twistedComm γ δ x y)

theorem xl_one (L : List (MulAut S × MulAut S)) : XL L 1 := by
  induction L with
  | nil => rfl
  | cons q L ih => exact ⟨1, 1, 1, ih, by simp [twistedComm]⟩

theorem xl_append_intro {l1 l2 : List (MulAut S × MulAut S)} {a b : S} (ha : XL l1 a)
    (hb : XL l2 b) : XL (l1 ++ l2) (a * b) := by
  induction l1 generalizing a with
  | nil =>
    have : a = 1 := ha
    subst this
    simpa using hb
  | cons q l ih =>
    obtain ⟨x, y, h, hh, rfl⟩ := ha
    exact ⟨x, y, h * b, ih hh, by simp [mul_assoc]⟩

theorem cov_pad {γ δ : MulAut S} {L : List (MulAut S × MulAut S)} (h : Cov γ δ L)
    (l1 l3 : List (MulAut S × MulAut S)) : Cov γ δ (l1 ++ L ++ l3) := by
  intro x y
  have := xl_append_intro (xl_append_intro (xl_one l1) (h x y)) (xl_one l3)
  simpa using this

/-- Merging the `α`'s: keeps the last `β`. -/
@[expose] def mA : MulAut S × MulAut S → List (MulAut S × MulAut S) → MulAut S × MulAut S
  | p, [] => p
  | p, q :: L => mA (q.1 * p.1, q.2) L

/-- Merging the `β`'s: keeps the first `α`. -/
@[expose] def mB : MulAut S × MulAut S → List (MulAut S × MulAut S) → MulAut S × MulAut S
  | p, [] => p
  | p, q :: L => mB (p.1, q.2 * p.2) L

theorem cov_mA (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, Cov (mA p L).1 (mA p L).2 (p :: L) := by
  induction L with
  | nil =>
    intro p x y
    exact ⟨x, y, 1, rfl, by simp [mA]⟩
  | cons q L ih =>
    intro p x y
    obtain ⟨a, b, h, hh, e⟩ := ih (q.1 * p.1, q.2) x y
    refine ⟨a, 1, twistedComm q.1 q.2 (p.1 a) b * h, ⟨p.1 a, b, h, hh, rfl⟩, ?_⟩
    rw [mA, e]
    simp [twistedComm, mul_assoc]

theorem cov_mB (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, Cov (mB p L).1 (mB p L).2 (p :: L) := by
  induction L with
  | nil =>
    intro p x y
    exact ⟨x, y, 1, rfl, by simp [mB]⟩
  | cons q L ih =>
    intro p x y
    obtain ⟨a, b, h, hh, e⟩ := ih (p.1, q.2 * p.2) x y
    refine ⟨a, b, twistedComm q.1 q.2 1 (p.2 b) * h, ⟨1, p.2 b, h, hh, rfl⟩, ?_⟩
    rw [mB, e]
    simp [twistedComm, mul_assoc]

/-- Product of the `f`-components, later factors on the left. -/
def Gf (f : MulAut S × MulAut S → MulAut S) (acc : MulAut S) (L : List (MulAut S × MulAut S)) :
    MulAut S :=
  L.foldl (fun a q => f q * a) acc

theorem Gf_acc (f : MulAut S × MulAut S → MulAut S) (L : List (MulAut S × MulAut S)) :
    ∀ acc, Gf f acc L = Gf f 1 L * acc := by
  induction L with
  | nil => intro acc; simp [Gf]
  | cons q L ih =>
    intro acc
    simp only [Gf, List.foldl_cons] at ih ⊢
    rw [ih (f q * acc), ih (f q * 1)]
    simp [mul_assoc]

theorem mA_fst (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, (mA p L).1 = Gf Prod.fst p.1 L := by
  induction L with
  | nil => intro p; simp [mA, Gf]
  | cons q L ih => intro p; rw [mA, ih]; simp [Gf]

theorem mB_fst (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, (mB p L).1 = p.1 := by
  induction L with
  | nil => intro p; simp [mB]
  | cons q L ih => intro p; rw [mB, ih]

theorem mB_snd (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, (mB p L).2 = Gf Prod.snd p.2 L := by
  induction L with
  | nil => intro p; simp [mB, Gf]
  | cons q L ih => intro p; rw [mB, ih]; simp [Gf]

theorem mA_snd_mem (Γ : Subgroup (MulAut S)) (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, p.2 ∈ Γ → (∀ q ∈ L, q.2 ∈ Γ) → (mA p L).2 ∈ Γ := by
  induction L with
  | nil => intro p hp _; simpa [mA] using hp
  | cons q L ih =>
    intro p hp hL
    rw [mA]
    exact ih _ (hL q (by simp)) (fun r hr => hL r (by simp [hr]))

theorem mB_snd_mem (Γ : Subgroup (MulAut S)) (L : List (MulAut S × MulAut S)) :
    ∀ p : MulAut S × MulAut S, p.2 ∈ Γ → (∀ q ∈ L, q.2 ∈ Γ) → (mB p L).2 ∈ Γ := by
  induction L with
  | nil => intro p hp _; simpa [mB] using hp
  | cons q L ih =>
    intro p hp hL
    rw [mB]
    exact ih _ (Γ.mul_mem (hL q (by simp)) hp) (fun r hr => hL r (by simp [hr]))

theorem Gf_mem (Γ : Subgroup (MulAut S)) (f : MulAut S × MulAut S → MulAut S)
    (L : List (MulAut S × MulAut S)) :
    ∀ acc, acc ∈ Γ → (∀ q ∈ L, f q ∈ Γ) → Gf f acc L ∈ Γ := by
  induction L with
  | nil => intro acc h _; simpa [Gf] using h
  | cons q L ih =>
    intro acc h hL
    simp only [Gf, List.foldl_cons]
    exact ih _ (Γ.mul_mem (hL q (by simp)) h) (fun r hr => hL r (by simp [hr]))

/-- Pigeonhole on prefix products in `Γ ⧸ Δ`. -/
theorem pig {Γ Δ : Subgroup (MulAut S)} [Finite (Γ ⧸ Δ.subgroupOf Γ)] {n : ℕ}
    (hn : Nat.card (Γ ⧸ Δ.subgroupOf Γ) ≤ n) (f : MulAut S × MulAut S → MulAut S)
    (l : List (MulAut S × MulAut S)) (hl : ∀ q ∈ l, f q ∈ Γ) (hlen : n ≤ l.length) :
    ∃ l1 p L l3, l = l1 ++ p :: L ++ l3 ∧ Gf f (f p) L ∈ Δ := by
  classical
  let pre : ℕ → MulAut S := fun k => Gf f 1 (l.take k)
  have hpre : ∀ k, pre k ∈ Γ := fun k =>
    Gf_mem Γ f _ 1 Γ.one_mem (fun q hq => hl q (List.mem_of_mem_take hq))
  let F : Fin (n + 1) → Γ ⧸ Δ.subgroupOf Γ := fun k =>
    QuotientGroup.mk ⟨(pre k)⁻¹, Γ.inv_mem (hpre k)⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n → (∀ hi hj, F ⟨i, hi⟩ = F ⟨j, hj⟩) →
      ∃ l1 p L l3, l = l1 ++ p :: L ++ l3 ∧ Gf f (f p) L ∈ Δ := by
    intro i j hij hjn hF
    have hF' := hF (by omega) (by omega)
    have hmem : pre i * (pre j)⁻¹ ∈ Δ := by
      have := QuotientGroup.eq.1 hF'
      rw [Subgroup.mem_subgroupOf] at this
      simpa using this
    have hjl : j ≤ l.length := le_trans hjn hlen
    have hsplit : l.take j = l.take i ++ (l.drop i).take (j - i) := by
      conv_lhs => rw [show j = i + (j - i) by omega, List.take_add]
    obtain ⟨p, L, hI⟩ : ∃ p L, (l.drop i).take (j - i) = p :: L := by
      cases h : (l.drop i).take (j - i) with
      | nil =>
        exfalso
        have := congrArg List.length h
        simp at this
        omega
      | cons p L => exact ⟨p, L, rfl⟩
    refine ⟨l.take i, p, L, l.drop j, ?_, ?_⟩
    · have h1 : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
      rw [hsplit, hI] at h1
      simpa using h1
    · have hpj : pre j = Gf f (f p) L * pre i := by
        show Gf f 1 (l.take j) = _
        rw [hsplit, hI]
        have e : Gf f 1 (l.take i ++ p :: L) = Gf f (f p * pre i) L := by
          simp [Gf, pre, List.foldl_append]
        rw [e, Gf_acc f L (f p * pre i), Gf_acc f L (f p), mul_assoc]
      have : Gf f (f p) L = (pre i * (pre j)⁻¹)⁻¹ := by
        rw [hpj]; simp
      rw [this]
      exact Δ.inv_mem hmem
  haveI : Fintype (Γ ⧸ Δ.subgroupOf Γ) := Fintype.ofFinite _
  have hcard : Fintype.card (Γ ⧸ Δ.subgroupOf Γ) < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨i, j, hij, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h (by have := j.2; omega) (fun _ _ => hF)
  · exact key j i h (by have := i.2; omega) (fun _ _ => hF.symm)

theorem stage1 {Γ Δ : Subgroup (MulAut S)} [Finite (Γ ⧸ Δ.subgroupOf Γ)] {n : ℕ}
    (hn : Nat.card (Γ ⧸ Δ.subgroupOf Γ) ≤ n) (l : List (MulAut S × MulAut S))
    (hl : ∀ q ∈ l, q.1 ∈ Γ ∧ q.2 ∈ Γ) (hlen : n ≤ l.length) :
    ∃ q' : MulAut S × MulAut S, (q'.1 ∈ Δ ∧ q'.2 ∈ Γ) ∧ Cov q'.1 q'.2 l := by
  obtain ⟨l1, p, L, l3, rfl, hD⟩ := pig hn Prod.fst l (fun q hq => (hl q hq).1) hlen
  refine ⟨mA p L, ⟨by rw [mA_fst]; exact hD, ?_⟩, cov_pad (cov_mA L p) l1 l3⟩
  exact mA_snd_mem Γ L p (hl p (by simp)).2 (fun q hq => (hl q (by simp [hq])).2)

theorem stage2 {Γ Δ : Subgroup (MulAut S)} [Finite (Γ ⧸ Δ.subgroupOf Γ)] {n : ℕ}
    (hn : Nat.card (Γ ⧸ Δ.subgroupOf Γ) ≤ n) (l : List (MulAut S × MulAut S))
    (hl : ∀ q ∈ l, q.1 ∈ Δ ∧ q.2 ∈ Γ) (hlen : n ≤ l.length) :
    ∃ q' : MulAut S × MulAut S, (q'.1 ∈ Δ ∧ q'.2 ∈ Δ) ∧ Cov q'.1 q'.2 l := by
  obtain ⟨l1, p, L, l3, rfl, hD⟩ := pig hn Prod.snd l (fun q hq => (hl q hq).2) hlen
  refine ⟨mB p L, ⟨by rw [mB_fst]; exact (hl p (by simp)).1, by rw [mB_snd]; exact hD⟩,
    cov_pad (cov_mB L p) l1 l3⟩

theorem chunk (c : ℕ) (P Q : MulAut S × MulAut S → Prop)
    (hb : ∀ B : List (MulAut S × MulAut S), B.length = c → (∀ q ∈ B, P q) →
      ∃ q', Q q' ∧ Cov q'.1 q'.2 B) :
    ∀ (k : ℕ) (L : List (MulAut S × MulAut S)), L.length = c * k → (∀ q ∈ L, P q) →
      ∃ M : List (MulAut S × MulAut S), M.length = k ∧ (∀ q ∈ M, Q q) ∧ ∀ g, XL M g → XL L g := by
  intro k
  induction k with
  | zero =>
    intro L hL _
    have : L = [] := List.length_eq_zero_iff.1 (by simpa using hL)
    subst this
    exact ⟨[], rfl, by simp, fun g hg => hg⟩
  | succ k ih =>
    intro L hL hP
    have hc : c ≤ L.length := by rw [hL]; nlinarith
    obtain ⟨M2, hM2, hQ2, hX2⟩ := ih (L.drop c) (by simp [hL, Nat.mul_succ]) (fun q hq =>
      hP q (List.mem_of_mem_drop hq))
    obtain ⟨q', hq', hcov⟩ := hb (L.take c) (by simp [hc]) (fun q hq =>
      hP q (List.mem_of_mem_take hq))
    refine ⟨q' :: M2, by simp [hM2], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hq'
      · exact hQ2 q hq
    · rintro g ⟨x, y, h, hh, rfl⟩
      have := xl_append_intro (hcov x y) (hX2 h hh)
      rwa [List.take_append_drop] at this

theorem xl_ofFn : ∀ (m : ℕ) (α β : Fin m → MulAut S) (g : S),
    XL (List.ofFn fun i => (α i, β i)) g ↔
      ∃ x y : Fin m → S, g = prodFin fun i => twistedComm (α i) (β i) (x i) (y i) := by
  intro m
  induction m with
  | zero =>
    intro α β g
    simp [XL, prodFin]
  | succ m ih =>
    intro α β g
    rw [List.ofFn_succ]
    constructor
    · rintro ⟨x0, y0, h, hh, rfl⟩
      obtain ⟨x, y, rfl⟩ := (ih (fun i => α i.succ) (fun i => β i.succ) h).1 hh
      refine ⟨Fin.cons x0 x, Fin.cons y0 y, ?_⟩
      simp [prodFin, List.ofFn_succ]
    · rintro ⟨x, y, hg⟩
      refine ⟨x 0, y 0, prodFin fun i : Fin m => twistedComm (α i.succ) (β i.succ) (x i.succ)
        (y i.succ), (ih (fun i => α i.succ) (fun i => β i.succ) _).2
          ⟨fun i => x i.succ, fun i => y i.succ, rfl⟩, ?_⟩
      simpa [prodFin, List.ofFn_succ] using hg

/-- NS12 Prop. `bigred`, surjective form (for finite `S`; the quotient `Γ ⧸ Δ` must be finite). -/
theorem of_normal_index [Finite (MulAut S)] {Γ Δ : Subgroup (MulAut S)} {n : ℕ}
    (hn : (Δ.subgroupOf Γ).index ≤ n) {D : ℕ} (h : TwistedCoverIn S Δ D) :
    TwistedCoverIn S Γ (n ^ 2 * D) := by
  haveI : Finite (Γ ⧸ Δ.subgroupOf Γ) := Finite.of_surjective
    (QuotientGroup.mk : Γ → Γ ⧸ Δ.subgroupOf Γ) QuotientGroup.mk_surjective
  have hn' : Nat.card (Γ ⧸ Δ.subgroupOf Γ) ≤ n := hn
  unfold TwistedCoverIn at h ⊢
  intro α β hα hβ g
  set L : List (MulAut S × MulAut S) := List.ofFn fun i => (α i, β i) with hLdef
  have hL : L.length = n * (n * D) := by simp [hLdef]; ring
  obtain ⟨M1, hM1, hQ1, hX1⟩ := chunk n (fun q => q.1 ∈ Γ ∧ q.2 ∈ Γ)
    (fun q => q.1 ∈ Δ ∧ q.2 ∈ Γ)
    (fun B hB hP => stage1 hn' B hP (le_of_eq hB.symm)) (n * D) L hL (by
      intro q hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
      exact ⟨hα i, hβ i⟩)
  obtain ⟨M2, hM2, hQ2, hX2⟩ := chunk n (fun q => q.1 ∈ Δ ∧ q.2 ∈ Γ)
    (fun q => q.1 ∈ Δ ∧ q.2 ∈ Δ)
    (fun B hB hP => stage2 hn' B hP (le_of_eq hB.symm)) D M1 (by simpa using hM1) hQ1
  subst hM2
  obtain ⟨x, y, hg⟩ := h (fun i => (M2.get i).1) (fun i => (M2.get i).2)
    (fun i => (hQ2 _ (List.get_mem _ _)).1) (fun i => (hQ2 _ (List.get_mem _ _)).2) g
  have : XL M2 g := by
    have := (xl_ofFn M2.length (fun i => (M2.get i).1) (fun i => (M2.get i).2) g).2 ⟨x, y, hg⟩
    simpa using this
  exact (xl_ofFn _ α β g).1 (hX1 g (hX2 g this))

end NikolovSegal.Quasisimple.Index
