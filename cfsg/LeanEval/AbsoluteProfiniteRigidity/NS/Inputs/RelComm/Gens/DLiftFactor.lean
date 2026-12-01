module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.DLiftAlg
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.FourFactors
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import Mathlib.GroupTheory.Subgroup.Simple
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
import Mathlib.Tactic.Group

/-! # GENS: D-lifting, one bad minimal normal subgroup

If `y` swaps two commuting non-abelian simple subgroups `T0, T1` of `Q`, every element of
`T0 ⊔ T1` is a product of boundedly many twists `tw m y`, `m ∈ T0 ⊔ T1` (NS12 Lemma `4 factors`
and the commutator width `δ` of the quasisimple groups `T0, T1`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem isQuasisimple_of_simple {S : Type u} [Group S] [IsSimpleGroup S]
    (h : ¬ IsMulCommutative S) : KeyThm.IsQuasisimple S := by
  have hnc : ∃ a b : S, a * b ≠ b * a := by
    by_contra hc
    push Not at hc
    exact h ⟨⟨hc⟩⟩
  obtain ⟨a, b, hab⟩ := hnc
  have hcomm : commutator S = ⊤ := by
    rcases (inferInstance : (commutator S).Normal).eq_bot_or_eq_top with h0 | h0
    · exfalso
      apply hab
      have := Subgroup.commutator_mem_commutator (H₁ := (⊤ : Subgroup S)) (H₂ := ⊤)
        (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [commutatorElement_def, ← commutator_def, h0, Subgroup.mem_bot] at this
      have h1 : a * b = b * a :=
        calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = b * a := by rw [this, one_mul]
      exact h1
    · exact h0
  refine ⟨hcomm, ?_⟩
  haveI : Nontrivial (S ⧸ Subgroup.center S) := by
    refine ⟨⟨QuotientGroup.mk a, 1, fun h1 => ?_⟩⟩
    have : a ∈ Subgroup.center S := (QuotientGroup.eq_one_iff a).1 h1
    exact hab ((Subgroup.mem_center_iff.1 this b).symm)
  exact IsSimpleGroup.isSimpleGroup_of_surjective (QuotientGroup.mk' (Subgroup.center S))
    (QuotientGroup.mk'_surjective _)

theorem prodFin_mul_split' {G : Type u} [Group G] {k m : ℕ} (f : Fin (k * m) → G) :
    prodFin f = prodFin fun p : Fin k => prodFin fun i : Fin m => f (finProdFinEquiv (p, i)) := by
  simp only [prodFin]
  rw [List.ofFn_mul, List.prod_flatten]
  simp [List.prod_ofFn, finProdFinEquiv, add_comm, mul_comm] <;> rfl

theorem prodFin_add_eq {G : Type u} [Group G] {n m : ℕ} (F : Fin (n + m) → G) :
    prodFin F = prodFin (fun i : Fin n => F (Fin.castAdd m i)) *
      prodFin (fun j : Fin m => F (Fin.natAdd n j)) := by
  simp only [prodFin]
  rw [List.ofFn_add, List.prod_append]
  rfl

theorem exists_mul_of_mem_sup {Q : Type u} [Group Q] {T0 T1 : Subgroup Q}
    (hc : ∀ a ∈ T0, ∀ b ∈ T1, a * b = b * a) {h : Q} (hh : h ∈ T0 ⊔ T1) :
    ∃ a ∈ T0, ∃ b ∈ T1, h = a * b := by
  let P : Subgroup Q :=
    { carrier := {x | ∃ a ∈ T0, ∃ b ∈ T1, x = a * b}
      one_mem' := ⟨1, T0.one_mem, 1, T1.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a', T0.mul_mem ha ha', b * b', T1.mul_mem hb hb', ?_⟩
        have := hc a' ha' b hb
        calc a * b * (a' * b') = a * (b * a') * b' := by group
          _ = a * (a' * b) * b' := by rw [← this]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, T0.inv_mem ha, b⁻¹, T1.inv_mem hb, ?_⟩
        have := hc a⁻¹ (T0.inv_mem ha) b⁻¹ (T1.inv_mem hb)
        rw [mul_inv_rev, ← this] }
  have : T0 ⊔ T1 ≤ P := sup_le (fun a ha => ⟨a, ha, 1, T1.one_mem, by simp⟩)
    (fun b hb => ⟨1, T0.one_mem, b, hb, by simp⟩)
  exact this hh

theorem twist_one_side {c : ℕ}
    (hc : ∀ (G : Type u) [Group G] [Finite G], KeyThm.IsQuasisimple G →
      ∀ g : G, ∃ a b : Fin c → G, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹)
    {Q : Type u} [Group Q] [Finite Q] (S1 S2 : Subgroup Q) (hS : IsSimpleGroup S1)
    (hn : ¬ IsMulCommutative S1) (hcm : ∀ s ∈ S1, ∀ t ∈ S2, s * t = t * s) (y : Q)
    (h1 : ∀ s ∈ S1, y * s * y⁻¹ ∈ S2) (h2 : ∀ t ∈ S2, y * t * y⁻¹ ∈ S1) :
    ∀ a ∈ S1, ∃ m : Fin (c * 4) → Q, (∀ k, m k ∈ S1 ⊔ S2) ∧
      a = prodFin fun k => tw (m k) y := by
  intro a ha
  obtain ⟨A, B, hAB⟩ := hc S1 (isQuasisimple_of_simple hn) ⟨a, ha⟩
  have hcoe : a = prodFin fun k => (A k : Q) * B k * (A k : Q)⁻¹ * (B k : Q)⁻¹ := by
    have e1 : ((⟨a, ha⟩ : S1) : Q) =
        ((prodFin fun k => A k * B k * (A k)⁻¹ * (B k)⁻¹ : S1) : Q) := by rw [← hAB]
    exact e1.trans (KeyThm.map_prodFin S1.subtype _)
  have hk : ∀ k, ∃ mm : Fin 4 → Q, (∀ j, mm j ∈ S1 ⊔ S2) ∧
      ((A k : Q) * B k * (A k : Q)⁻¹ * (B k : Q)⁻¹) = prodFin fun j => tw (mm j) y := by
    intro k
    obtain ⟨p, hp, hpe⟩ := comm_mem_twistSet_four S1 S2 hcm y⁻¹
      (by intro s hs; simpa using h1 s hs) (by intro t ht; simpa using h2 t ht)
      ((A k : Q)⁻¹) ((B k : Q)⁻¹) (S1.inv_mem (A k).2) (S1.inv_mem (B k).2)
    simp only [twistSet, Set.mem_setOf_eq] at hp
    choose mm hmm hpm using hp
    refine ⟨mm, hmm, ?_⟩
    simp only [inv_inv] at hpe
    rw [hpe]
    congr 1
    funext j
    rw [hpm j]
    simp [tw]
  choose mm hmm hmme using hk
  refine ⟨fun q => mm (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2, fun q => hmm _ _, ?_⟩
  rw [prodFin_mul_split', hcoe]
  simp only [Equiv.symm_apply_apply, hmme]

/-- **One bad minimal normal subgroup.** -/
theorem factor_twist (hδ : KeyThm.QuasisimpleCommWidth.{u}) :
    ∃ c0 : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q] (T0 T1 : Subgroup Q),
      IsSimpleGroup T0 → IsSimpleGroup T1 → ¬ IsMulCommutative T0 → ¬ IsMulCommutative T1 →
      (∀ a ∈ T0, ∀ b ∈ T1, a * b = b * a) → ∀ y : Q,
      (∀ s ∈ T0, y * s * y⁻¹ ∈ T1) → (∀ t ∈ T1, y * t * y⁻¹ ∈ T0) →
      ∀ h ∈ T0 ⊔ T1, ∃ m : Fin c0 → Q, (∀ k, m k ∈ T0 ⊔ T1) ∧
        h = prodFin fun k => tw (m k) y := by
  obtain ⟨c, hc⟩ := hδ
  refine ⟨c * 4 + c * 4, fun Q _ _ T0 T1 hs0 hs1 hn0 hn1 hcm y h01 h10 h hh => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup hcm hh
  obtain ⟨m1, hm1, e1⟩ := twist_one_side hc T0 T1 hs0 hn0 hcm y h01 h10 a ha
  obtain ⟨m2, hm2, e2⟩ := twist_one_side hc T1 T0 hs1 hn1 (fun s hs t ht => (hcm t ht s hs).symm)
    y h10 h01 b hb
  refine ⟨Fin.append m1 m2, fun k => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]; exact hm1 i
    · rw [Fin.append_right, sup_comm]; exact hm2 i
  · rw [prodFin_add_eq]
    simp only [Fin.append_left, Fin.append_right]
    rw [← e1, ← e2]

end NikolovSegal.RelComm
