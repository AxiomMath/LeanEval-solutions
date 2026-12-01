module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DecompChain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.G0
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Structure
public import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Group

/-! # GENS: the subgroup `G₁` (centralizer of all bad chief factors) and two chain lemmas

* `IsBadFactor A B`: `A/B` is a bad chief factor of `G` (non-abelian, not `NonabBig`).
* `G1 G`: the intersection of the centralizers of all bad chief factors (NS12, proof of Thm `gens`).
* `exists_GCh`: if every chief factor over `B` inside `L` is good, then `GCh B L`.
* `goodChain_of_le_G1`: every normal subgroup of `G` inside `G₁` has a good chief series.
* `gch_of_derivedSeries`: a normal `K` with `K ∩ G^{(n)} ≤ D` has a good chief series over `D`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- `A/B` is a bad chief factor of `G`. -/
def IsBadFactor (A B : Subgroup G) [B.Normal] : Prop :=
  A.Normal ∧ B < A ∧ (∀ M : Subgroup G, M.Normal → B ≤ M → M ≤ A → M = B ∨ M = A) ∧
    ¬ ⁅A, A⁆ ≤ B ∧ ¬ NonabBig (A.map (QuotientGroup.mk' B))

/-- `G₁`: the elements centralizing every bad chief factor of `G`. -/
def G1 (G : Type u) [Group G] : Subgroup G where
  carrier := {g | ∀ (A B : Subgroup G) [B.Normal], IsBadFactor A B →
    ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B}
  mul_mem' := by
    intro g h hg hh A B _ hbad a ha
    have e : g * h * a * (g * h)⁻¹ * a⁻¹ =
        (g * (h * a * h⁻¹ * a⁻¹) * g⁻¹) * (g * a * g⁻¹ * a⁻¹) := by group
    rw [e]
    exact B.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (hh A B hbad a ha) g)
      (hg A B hbad a ha)
  one_mem' := by intro A B _ _ a ha; simp
  inv_mem' := by
    intro g hg A B _ hbad a ha
    have e : g⁻¹ * a * g⁻¹⁻¹ * a⁻¹ = g⁻¹ * (g * a * g⁻¹ * a⁻¹)⁻¹ * g⁻¹⁻¹ := by group
    rw [e]
    exact Subgroup.Normal.conj_mem inferInstance _ (B.inv_mem (hg A B hbad a ha)) g⁻¹

theorem mem_G1 {g : G} : g ∈ G1 G ↔ ∀ (A B : Subgroup G) [B.Normal], IsBadFactor A B →
    ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ B := Iff.rfl

instance G1_normal : (G1 G).Normal where
  conj_mem g hg x A B _ hbad a ha := by
    have hA : A.Normal := hbad.1
    have h1 := Subgroup.Normal.conj_mem inferInstance _ (hg A B hbad (x⁻¹ * a * x) (by
      simpa [mul_assoc] using hA.conj_mem a ha x⁻¹)) x
    have e : x * (g * (x⁻¹ * a * x) * g⁻¹ * (x⁻¹ * a * x)⁻¹) * x⁻¹ =
        (x * g * x⁻¹) * a * (x * g * x⁻¹)⁻¹ * a⁻¹ := by group
    rw [e] at h1
    exact h1

/-- If every chief factor over `B` inside `L` is good, then `GCh B L`. -/
theorem exists_GCh [Finite G] (L D₀ : Subgroup G) [L.Normal]
    (good : ∀ (B N : Subgroup G) [B.Normal], D₀ ≤ B → N.Normal → B < N → N ≤ L →
      (∀ M : Subgroup G, M.Normal → B ≤ M → M ≤ N → M = B ∨ M = N) →
      (IsMulCommutative (N.map (QuotientGroup.mk' B)) ∨
        NonabBig (N.map (QuotientGroup.mk' B)))) :
    ∀ B : Subgroup G, B.Normal → D₀ ≤ B → B ≤ L → GCh B L := by
  intro B
  induction B using WellFoundedGT.induction with
  | _ B ih =>
    intro hB hD hBL
    by_cases hEq : B = L
    · subst hEq; exact GCh.refl _
    · have hlt : B < L := lt_of_le_of_ne hBL hEq
      obtain ⟨N, ⟨hNn, hBN, hNL⟩, hmin⟩ := (wellFounded_lt (α := Subgroup G)).has_min
        {N | N.Normal ∧ B < N ∧ N ≤ L} ⟨L, inferInstance, hlt, le_rfl⟩
      have hmin' : ∀ M : Subgroup G, M.Normal → B ≤ M → M ≤ N → M = B ∨ M = N := by
        intro M hM hBM hMN
        by_cases hMB : M = B
        · exact Or.inl hMB
        · right
          by_contra hne
          exact hmin M ⟨hM, lt_of_le_of_ne hBM (Ne.symm hMB), hMN.trans hNL⟩
            (lt_of_le_of_ne hMN hne)
      haveI := hNn
      exact GCh.step B L N hBN hNL hmin' (good B N hD hNn hBN hNL hmin')
        (ih N hBN hNn (hD.trans hBN.le) hNL)

theorem isMulCommutative_map_mk_of_commutator_le {N B : Subgroup G} [B.Normal]
    (h : ⁅N, N⁆ ≤ B) : IsMulCommutative (N.map (QuotientGroup.mk' B)) := by
  refine isMulCommutative_iff.2 fun x y => Subtype.ext ?_
  obtain ⟨a, ha, hax⟩ := x.2
  obtain ⟨b, hb, hby⟩ := y.2
  show (x : G ⧸ B) * y = y * x
  rw [← hax, ← hby]
  show QuotientGroup.mk' B a * QuotientGroup.mk' B b = QuotientGroup.mk' B b * QuotientGroup.mk' B a
  rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  have : b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ ∈ ⁅N, N⁆ := Subgroup.commutator_mem_commutator (N.inv_mem hb) (N.inv_mem ha)
  have e : (a * b)⁻¹ * (b * a) = b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ := by group
  rw [e]; exact h this

/-- Every normal subgroup of `G` inside `G₁` has a good chief series. -/
theorem GCh_bot_of_le_G1 [Finite G] (L : Subgroup G) [L.Normal] (hL : L ≤ G1 G) : GCh ⊥ L := by
  refine exists_GCh L ⊥ ?_ ⊥ inferInstance bot_le bot_le
  intro B N _ _ hN hBN hNL hmin
  by_cases hc : IsMulCommutative (N.map (QuotientGroup.mk' B))
  · exact Or.inl hc
  · right
    by_contra hnb
    have hnab : ¬ ⁅N, N⁆ ≤ B := fun hle => hc (isMulCommutative_map_mk_of_commutator_le hle)
    have hbad : IsBadFactor N B := ⟨hN, hBN, hmin, hnab, hnb⟩
    apply hnab
    rw [Subgroup.commutator_le]
    intro g hg a ha
    exact hL (hNL hg) N B hbad a ha

theorem GCh.goodChain_bot [Finite G] {L : Subgroup G} (h : GCh ⊥ L) : GoodChain G L := by
  have h1 := (h.goodChain inferInstance).map_equiv G QuotientGroup.quotientBot
  rw [Subgroup.map_map] at h1
  have : (QuotientGroup.quotientBot (G := G)).toMonoidHom.comp (QuotientGroup.mk' ⊥) =
      MonoidHom.id G := by ext; rfl
  rwa [this, Subgroup.map_id] at h1

theorem goodChain_of_le_G1 [Finite G] (L : Subgroup G) [L.Normal] (hL : L ≤ G1 G) :
    GoodChain G L := (GCh_bot_of_le_G1 L hL).goodChain_bot

/-- Iterated commutator subgroup `H^{(n)}` computed inside `G`. -/
def commIter (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅commIter H n, commIter H n⁆

theorem commIter_le_derivedSeries (H : Subgroup G) (n : ℕ) : commIter H n ≤ derivedSeries G n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact Subgroup.commutator_mono ih ih

instance commIter_normal (H : Subgroup G) [H.Normal] (n : ℕ) : (commIter H n).Normal := by
  induction n with
  | zero => exact ‹H.Normal›
  | succ n ih => exact Subgroup.commutator_normal _ _

theorem commIter_le (H : Subgroup G) [H.Normal] (n : ℕ) : commIter H n ≤ H := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (Subgroup.commutator_le_left _ _).trans ih

theorem commutator_sup_le (X B : Subgroup G) [B.Normal] : ⁅X ⊔ B, X ⊔ B⁆ ≤ ⁅X, X⁆ ⊔ B := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg hh
  obtain ⟨x, hx, b, hb, rfl⟩ := hg
  obtain ⟨x', hx', b', hb', rfl⟩ := hh
  have hc : x * x' * x⁻¹ * x'⁻¹ ∈ ⁅X, X⁆ := Subgroup.commutator_mem_commutator hx hx'
  have key : (x * x' * x⁻¹ * x'⁻¹)⁻¹ * ((x * b) * (x' * b') * (x * b)⁻¹ * (x' * b')⁻¹) ∈ B := by
    have hb1 : (b : G ⧸ B) = 1 := (QuotientGroup.eq_one_iff b).2 hb
    have hb1' : (b' : G ⧸ B) = 1 := (QuotientGroup.eq_one_iff b').2 hb'
    rw [← QuotientGroup.eq]
    simp [QuotientGroup.mk_mul, hb1, hb1']
  have e : (x * b) * (x' * b') * (x * b)⁻¹ * (x' * b')⁻¹ =
      (x * x' * x⁻¹ * x'⁻¹) * ((x * x' * x⁻¹ * x'⁻¹)⁻¹ *
        ((x * b) * (x' * b') * (x * b)⁻¹ * (x' * b')⁻¹)) := by group
  show (x * b) * (x' * b') * (x * b)⁻¹ * (x' * b')⁻¹ ∈ _
  rw [e]
  exact mul_mem (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right key)

theorem commIter_sup_eq {N B : Subgroup G} [N.Normal] [B.Normal] (hBN : B ≤ N)
    (h : ⁅N, N⁆ ⊔ B = N) : ∀ i, commIter N i ⊔ B = N := by
  intro i
  induction i with
  | zero => exact sup_eq_left.2 hBN
  | succ i ih =>
    apply le_antisymm
    · refine sup_le ?_ hBN
      exact commIter_le N (i + 1)
    · have h2 := commutator_sup_le (commIter N i) B
      rw [ih] at h2
      calc N = ⁅N, N⁆ ⊔ B := h.symm
        _ ≤ _ := sup_le h2 le_sup_right

/-- A normal `K` with `K ⊓ G^{(n)} ≤ D` (`D ≤ K` normal) has a good chief series over `D`:
all chief factors are abelian since `K/D` is soluble. -/
theorem gch_of_derivedSeries [Finite G] (K D : Subgroup G) [K.Normal] [D.Normal] (hDK : D ≤ K)
    (n : ℕ) (h : K ⊓ derivedSeries G n ≤ D) : GCh D K := by
  refine exists_GCh K D ?_ D inferInstance le_rfl hDK
  intro B N _ hDB hN hBN hNK hmin
  left
  refine isMulCommutative_map_mk_of_commutator_le ?_
  by_contra hnot
  haveI := hN
  have hM : ⁅N, N⁆ ⊔ B = N := by
    rcases hmin (⁅N, N⁆ ⊔ B) inferInstance le_sup_right
      (sup_le (Subgroup.commutator_le_left _ _) hBN.le) with h' | h'
    · exact absurd (le_sup_left.trans h'.le) hnot
    · exact h'
  have h3 := commIter_sup_eq hBN.le hM n
  have h4 : commIter N n ≤ B := by
    have := le_inf ((commIter_le N n).trans hNK) (commIter_le_derivedSeries N n)
    exact (this.trans h).trans hDB
  rw [sup_eq_right.2 h4] at h3
  exact (ne_of_gt hBN) h3.symm

end NikolovSegal.RelComm
