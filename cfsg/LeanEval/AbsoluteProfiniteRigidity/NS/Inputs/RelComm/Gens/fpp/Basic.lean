module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.LiftAbStep
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Fpp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab

/-! # `fppThm`, basic API (see `Plan.lean`)

* `FppHyp y`: `G = G'⟨Y⟩ = G₀⟨Y⟩`.
* `FppHyp.map`, `FppHyp.eq_top_of_le_normal`: the hypotheses pass to quotients, and a normal
  subgroup containing all of `Y` is everything (NS12 "Reductions": this is how the hypotheses of
  Prop `epsilon-prop` are verified for every chief factor).
* `FspC.mono`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G]

/-- The hypothesis `G = G'⟨Y⟩ = G₀⟨Y⟩` of NS12 Theorem `fppThm`. -/
def FppHyp {r : ℕ} (y : Fin r → G) : Prop :=
  commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ ∧
    finG0 G ⊔ Subgroup.closure (Set.range y) = ⊤

theorem FspC.mono [Finite G] {N : Subgroup G} {y : G} {R R' : ℕ} (h : FspC N y R)
    (hR : R ≤ R') (hR0 : 1 ≤ R) : FspC N y R' := by
  unfold FspC at *
  set c := Nat.card {n : N // (n : G) * y = y * (n : G)}
  set n := Nat.card N
  have hn : 1 ≤ n := Nat.card_pos
  have h2 : (c ^ (2 * R')) ^ (2 * R) ≤ (n ^ (2 * R' - 1)) ^ (2 * R) := by
    calc (c ^ (2 * R')) ^ (2 * R) = (c ^ (2 * R)) ^ (2 * R') := by ring
      _ ≤ (n ^ (2 * R - 1)) ^ (2 * R') := Nat.pow_le_pow_left h _
      _ = n ^ ((2 * R - 1) * (2 * R')) := by rw [← pow_mul]
      _ ≤ n ^ ((2 * R' - 1) * (2 * R)) := Nat.pow_le_pow_right hn (by
          rcases Nat.exists_eq_add_of_le hR with ⟨k, rfl⟩
          rcases Nat.exists_eq_add_of_le hR0 with ⟨j, rfl⟩
          zify [Nat.one_le_iff_ne_zero]
          push_cast [Nat.cast_sub, show 1 ≤ 2 * (1 + j) by omega, show 1 ≤ 2 * (1 + j + k) by omega]
          nlinarith)
      _ = (n ^ (2 * R' - 1)) ^ (2 * R) := by rw [← pow_mul]
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.zero_le _) h2

theorem FppHyp.map [Finite G] {Q : Type u} [Group Q] {r : ℕ} {y : Fin r → G} (h : FppHyp y)
    (f : G →* Q) (hf : Function.Surjective f) : FppHyp (fun i => f (y i)) := by
  have hcl : Subgroup.closure (Set.range fun i => f (y i)) =
      (Subgroup.closure (Set.range y)).map f := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; rfl
  have key : ∀ A : Subgroup G, A ⊔ Subgroup.closure (Set.range y) = ⊤ → ∀ B : Subgroup Q,
      A.map f ≤ B → B ⊔ Subgroup.closure (Set.range fun i => f (y i)) = ⊤ := by
    intro A hA B hAB
    rw [hcl]
    apply top_le_iff.1
    calc (⊤ : Subgroup Q) = (⊤ : Subgroup G).map f := (MonoidHom.range_eq_map f ▸ f.range_eq_top.2 hf).symm
      _ = (A ⊔ Subgroup.closure (Set.range y)).map f := by rw [hA]
      _ = A.map f ⊔ (Subgroup.closure (Set.range y)).map f := Subgroup.map_sup _ _ _
      _ ≤ _ := sup_le_sup_right hAB _
  refine ⟨key _ h.1 _ ?_, key _ h.2 _ (map_finG0_le f hf)⟩
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, f.range_eq_top.2 hf]
  exact (commutator_def Q).ge

theorem FppHyp.eq_top_of_le_normal [Finite G] {r : ℕ} {y : Fin r → G} (h : FppHyp y)
    (K : Subgroup G) [K.Normal] (hK : ∀ i, y i ∈ K) : K = ⊤ := by
  have h' := h.map (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  have hcl : Subgroup.closure (Set.range fun i => QuotientGroup.mk' K (y i)) = ⊥ := by
    rw [eq_bot_iff, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (QuotientGroup.eq_one_iff _).2 (hK i)
  obtain ⟨h1, h2⟩ := h'
  rw [hcl, sup_bot_eq] at h1 h2
  have hs := subsingleton_of_perfect_of_finG0_eq_top h1 h2
  rw [eq_top_iff]
  intro g _
  exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)

end NikolovSegal.RelComm
