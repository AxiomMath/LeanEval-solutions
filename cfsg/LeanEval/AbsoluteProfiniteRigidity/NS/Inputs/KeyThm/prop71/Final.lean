module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.TupleMain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Solve

/-! # Assembly of `prop71` -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

section Odd

variable (N Z : Subgroup G) [SolCtx N Z]

theorem tN_inj {g g' : G} (h : g ∈ ⁅N, N⁆) (h' : g' ∈ ⁅N, N⁆) (e : tN N Z g = tN N Z g') :
    g = g' := by
  rw [tN_of_mem N Z h, tN_of_mem N Z h'] at e
  exact congrArg Subtype.val (Additive.ofMul.injective e)

theorem prodFin_three {M : Type*} [Monoid M] (f : Fin 3 → M) : prodFin f = f 0 * f 1 * f 2 := by
  simp [prodFin, List.ofFn_succ, mul_assoc]

/-- The odd case of `prop71`. -/
theorem prop71_odd [Finite G] {p : ℕ} (hpp : p.Prime) (hp : p ≠ 2)
    (K : KLine' p G (MQ N Z) (NC N Z) (omegaMQ N Z)) {m : ℕ} (x : Fin 3 → Fin m → G)
    (hx : ∀ i, Subgroup.closure (Set.range (x i)) ⊔ ⁅N, N⁆ = ⊤) (κ : G) (hκ : κ ∈ ⁅N, N⁆) :
    ∃ a : Fin 3 → Fin m → N, κ = prodFin fun i => prodFin fun j => pcomm (a i j : G) (x i j) := by
  classical
  haveI := Fact.mk hpp
  obtain ⟨u, v, huv⟩ := K.Θ_ne
  obtain ⟨c₀, rfl⟩ := qMQ_surj N Z u
  obtain ⟨n, rfl⟩ := qMQ_surj N Z v
  obtain ⟨E₀, hE₀⟩ := tuple_param N Z K (x 0) (hx 0) c₀ n
  obtain ⟨E₁, hE₁⟩ := tuple_param N Z K (x 1) (hx 1) c₀ n
  obtain ⟨κ', hκ'⟩ := K.γ_surj (tN N Z κ)
  have hodd : Fintype.card K.k % 2 = 1 := by
    obtain ⟨k, -, hk⟩ := FiniteField.card K.k p
    rw [hk]
    have : Odd p := hpp.odd_of_ne_two hp
    exact Nat.odd_iff.mp (this.pow)
  obtain ⟨s₀, s₁, hs⟩ := solve_odd hodd huv E₀ E₁ κ'
  obtain ⟨a₀, hm₀, ht₀⟩ := hE₀ s₀
  obtain ⟨a₁, hm₁, ht₁⟩ := hE₁ s₁
  refine ⟨![a₀, a₁, fun _ => 1], ?_⟩
  rw [prodFin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h2 : prodFin (fun j => pcomm ((1 : N) : G) (x 2 j)) = 1 := by
    simp [prodFin, pcomm_one_left]
  rw [h2, mul_one]
  apply tN_inj N Z hκ (Subgroup.mul_mem _ hm₀ hm₁)
  rw [tN_mul N Z hm₀ hm₁, ht₀, ht₁, ← map_add, hs, hκ']

end Odd

end NikolovSegal.KeyThm.Prop71
