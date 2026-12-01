module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Quot
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Telescope

/-! # One main tuple: the parabola `s ↦ γ (β s + E s²)` of attainable values -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section Tuple

variable (N Z : Subgroup G) [SolCtx N Z]

open Classical in
/-- The element of `[N,N]` (additively) represented by `g`, or `0` if `g ∉ [N,N]`. -/
@[expose] noncomputable def tN (g : G) : NC N Z :=
  if h : g ∈ ⁅N, N⁆ then Additive.ofMul ⟨g, h⟩ else 0

theorem tN_of_mem {g : G} (h : g ∈ ⁅N, N⁆) : tN N Z g = Additive.ofMul ⟨g, h⟩ := by
  unfold tN; exact dif_pos h

theorem tN_mul {g g' : G} (h : g ∈ ⁅N, N⁆) (h' : g' ∈ ⁅N, N⁆) :
    tN N Z (g * g') = tN N Z g + tN N Z g' := by
  rw [tN_of_mem N Z h, tN_of_mem N Z h', tN_of_mem N Z (Subgroup.mul_mem _ h h')]
  rfl

theorem tN_one : tN N Z 1 = 0 := by
  rw [tN_of_mem N Z (Subgroup.one_mem _)]; rfl

theorem tN_inv {g : G} (h : g ∈ ⁅N, N⁆) : tN N Z g⁻¹ = - tN N Z g := by
  rw [tN_of_mem N Z h, tN_of_mem N Z (Subgroup.inv_mem _ h)]
  rfl

theorem tN_zpow {g : G} (h : g ∈ ⁅N, N⁆) (e : ℤ) : tN N Z (g ^ e) = e • tN N Z g := by
  rw [tN_of_mem N Z h, tN_of_mem N Z (zpow_mem h e)]
  rfl

theorem tN_pcomm (a b : N) : tN N Z (pcomm a b) = commN N Z a b := by
  rw [tN_of_mem N Z (pcomm_mem_commutator N a.2 b.2)]
  rfl

end Tuple

end NikolovSegal.KeyThm.Prop71

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section Words

theorem exists_list_of_mem_closure [Finite G] {m : ℕ} (x : Fin m → G) {y : G}
    (hy : y ∈ Subgroup.closure (Set.range x)) : ∃ w : List (Fin m), (w.map x).prod = y := by
  let W : Subgroup G :=
    { carrier := {g | ∃ w : List (Fin m), (w.map x).prod = g}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
        exact ⟨w ++ w', by simp⟩
      inv_mem' := by
        rintro _ ⟨w, rfl⟩
        refine ⟨(List.replicate (orderOf (w.map x).prod - 1) w).flatten, ?_⟩
        have hpos : 0 < orderOf (w.map x).prod := orderOf_pos _
        have : ∀ n : ℕ, (((List.replicate n w).flatten).map x).prod = ((w.map x).prod) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => simp [List.replicate_succ, pow_succ', ih]
        rw [this]
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one] }
  have : Subgroup.closure (Set.range x) ≤ W := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨[j], by simp⟩
  exact this hy

end Words

end NikolovSegal.KeyThm.Prop71
