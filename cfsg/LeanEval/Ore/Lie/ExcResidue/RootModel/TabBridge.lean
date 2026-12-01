module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.RootsCheck

/-!
# From the tuple claim to the three-layer table statement (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- `∏ pinnedX α (c α)` over a list. -/
@[expose] noncomputable def prodE' (τ : Tag) (K : Type) [Field K] (l : List (Fin τ.rank → ℤ))
    (c : (Fin τ.rank → ℤ) → K) : (Module.End K (RootModule τ K))ˣ :=
  (l.map fun α => pinnedX τ K α (c α)).prod

theorem prodE'_eq_Uprod {p : ℕ} [Fact p.Prime] (L : List (Fin τ.rank → ℤ)) (c : (Fin τ.rank → ℤ) → ZMod p) :
    prodE' τ (ZMod p) L c = Uprod L (L.map c) := by
  induction L with
  | nil => simp [prodE', Uprod]
  | cons a L ih =>
    have ih' : (L.map fun α => pinnedX τ (ZMod p) α (c α)).prod =
        (List.zipWith (fun γ c => pinnedX τ (ZMod p) γ c) L (L.map c)).prod := ih
    simp only [prodE', Uprod, List.map_cons, List.zipWith_cons_cons, List.prod_cons]
    rw [ih']

theorem Uprod_append {p : ℕ} [Fact p.Prime] (L L' : List (Fin τ.rank → ℤ)) (cs cs' : List (ZMod p))
    (h : cs.length = L.length) : Uprod (L ++ L') (cs ++ cs') = Uprod L cs * Uprod L' cs' := by
  induction L generalizing cs with
  | nil =>
    have : cs = [] := List.length_eq_zero_iff.1 (by simpa using h)
    subst this; simp [Uprod]
  | cons a L ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      have := ih cs (by simpa using h)
      simp only [Uprod, List.cons_append, List.zipWith_cons_cons, List.prod_cons] at this ⊢
      rw [this, mul_assoc]

/-- The conclusion of the claim for a product `U`. -/
@[expose] def Concl (τ : Tag) (m : ℕ) (U : (Module.End (ZMod 3) (RootModule τ (ZMod 3)))ˣ) : Prop :=
  ∃ i : Fin τ.rank, ∃ w : ZMod 3, w ≠ 0 ∧ ∃ a b : Label τ, a ≠ b ∧
    Label.weight a < Label.weight b + (m : ℤ) ∧
    ((yUnit τ (ZMod 3) i w * U * (yUnit τ (ZMod 3) i w)⁻¹ :
      (Module.End (ZMod 3) (RootModule τ (ZMod 3)))ˣ) : Module.End (ZMod 3) (RootModule τ (ZMod 3)))
      (Finsupp.single b 1) a ≠ 0

/-- Three-layer table statement, raw form (no `wl`/`ent`). -/
@[expose] def RawTab (τ : Tag) (m : ℕ) (L0 L1 L2 : List (Fin τ.rank → ℤ)) : Prop :=
  ∀ c0 c1 c2 : (Fin τ.rank → ℤ) → ZMod 3, (∃ α ∈ L0, c0 α ≠ 0) →
    ∃ i : Fin τ.rank, ∃ w : ZMod 3, ∃ a b : Label τ, a ≠ b ∧
      Label.weight a < Label.weight b + (m : ℤ) ∧
      ((yUnit τ (ZMod 3) i w * (prodE' τ (ZMod 3) L0 c0 * prodE' τ (ZMod 3) L1 c1 *
        prodE' τ (ZMod 3) L2 c2) * (yUnit τ (ZMod 3) i w)⁻¹ :
        (Module.End (ZMod 3) (RootModule τ (ZMod 3)))ˣ) : Module.End (ZMod 3) (RootModule τ (ZMod 3)))
        (Finsupp.single b 1) a ≠ 0

theorem rawTab_of_claim (m cm k : ℕ) (L0 L1 L2 : List (Fin τ.rank → ℤ))
    (hcm : L0.length = cm) (hk : (L0 ++ L1 ++ L2).length = k)
    (hclaim : ∀ cs : List (ZMod 3), cs.length = k → nzb cm cs = true →
      Concl τ m (Uprod (L0 ++ L1 ++ L2) cs)) : RawTab τ m L0 L1 L2 := by
  intro c0 c1 c2 hnz
  set cs := L0.map c0 ++ L1.map c1 ++ L2.map c2 with hcs
  have hlen : cs.length = k := by
    rw [← hk]; simp [hcs]
  have hnzb : nzb cm cs = true := by
    obtain ⟨α, hα, hc⟩ := hnz
    have : cs.take cm = L0.map c0 := by
      rw [hcs, List.append_assoc]
      exact List.take_left' (by simp [hcm])
    simp only [nzb, this, List.any_eq_true, decide_eq_true_eq]
    exact ⟨c0 α, List.mem_map_of_mem hα, hc⟩
  obtain ⟨i, w, hw, a, b, hab, hgap, hne⟩ := hclaim cs hlen hnzb
  refine ⟨i, w, a, b, hab, hgap, ?_⟩
  have e : Uprod (L0 ++ L1 ++ L2) cs = prodE' τ (ZMod 3) L0 c0 * prodE' τ (ZMod 3) L1 c1 *
      prodE' τ (ZMod 3) L2 c2 := by
    rw [hcs, Uprod_append _ _ _ _ (by simp), Uprod_append _ _ _ _ (by simp),
      prodE'_eq_Uprod, prodE'_eq_Uprod, prodE'_eq_Uprod, mul_assoc]
  rwa [e] at hne

theorem mem_layer {L : List (Fin τ.rank → ℤ)} {n : ℕ} (hn : 0 < n)
    (h : checkRoots τ L (n : ℤ) (n : ℤ) = true) (γ : Fin τ.rank → ℤ) :
    γ ∈ L ↔ IsRoot τ γ ∧ height γ = (n : ℤ) := by
  rw [mem_of_checkRoots h γ]
  constructor
  · rintro ⟨hr, -, h1, h2⟩; exact ⟨hr, le_antisymm h2 h1⟩
  · rintro ⟨hr, hh⟩
    refine ⟨hr, ?_, hh.ge, hh.le⟩
    rcases hr.nonneg_or_nonpos with h0 | h0
    · exact h0
    · exfalso
      have : height γ ≤ 0 := by
        unfold height
        exact Finset.sum_nonpos fun j _ => h0 j
      omega

end CFSG.LeanEval.Ore.ExcResidue.RM
