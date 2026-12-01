module

public import LeanEval.Ore.Sporadic.M3B.UPure1

/-!
# u-pure 2-groups, part 2: nondegenerate pieces and 2-dimensional pieces

* `nondeg_inf_fixS`, `nondeg_inf_negS`: eigenspaces of a `B`-isometric involution inside a
  nondegenerate subspace are nondegenerate.
* `two_dim_inv`: an isometric involution of a 2-dimensional nondegenerate subspace is `±1`.
* `two_dim_card`: at most 8 maps on a 2-dimensional subspace that are `±1` or square to `-1`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- `B` is alternating. -/
def Alt (B : LinearMap.BilinForm K V) : Prop := ∀ v, B v v = 0

/-- `B` is nondegenerate on the subspace `W`. -/
def NondegOn (B : LinearMap.BilinForm K V) (W : Submodule K V) : Prop :=
  ∀ u ∈ W, (∀ v ∈ W, B u v = 0) → u = 0

theorem antisymm (hA : Alt B) (u v : V) : B u v = -B v u := by
  have h := hA (u + v)
  simp only [map_add, LinearMap.add_apply, hA u, hA v, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

variable {x y : V →ₗ[K] V}

theorem ortho_neg_fix (hA : Alt B) (hp : Pres B x) {u v : V} (hu : u ∈ negS x)
    (hv : v ∈ fixS x) : B u v = 0 := by
  rw [antisymm hA, ortho_fix_neg hp hv hu, neg_zero]

theorem two_smul_add_mem (W : Submodule K V) (hW : ∀ v ∈ W, x v ∈ W) {v : V} (hv : v ∈ W) :
    (2 : K) • (v + x v) ∈ W :=
  W.smul_mem _ (W.add_mem hv (hW v hv))

theorem two_smul_sub_mem (W : Submodule K V) (hW : ∀ v ∈ W, x v ∈ W) {v : V} (hv : v ∈ W) :
    (2 : K) • (v - x v) ∈ W :=
  W.smul_mem _ (W.sub_mem hv (hW v hv))

theorem two_smul_add_fix {W : Submodule K V} (hxW : ∀ v ∈ W, x (x v) = v) {v : V}
    (hv : v ∈ W) : (2 : K) • (v + x v) ∈ fixS x := by
  rw [mem_fixS, map_smul, map_add, hxW v hv, add_comm]

theorem two_smul_sub_neg {W : Submodule K V} (hxW : ∀ v ∈ W, x (x v) = v) {v : V}
    (hv : v ∈ W) : (2 : K) • (v - x v) ∈ negS x := by
  rw [mem_negS, map_smul, map_sub, hxW v hv, smul_sub, smul_sub, neg_sub]

theorem nondeg_inf_fixS (hA : Alt B) (hp : Pres B x) {W : Submodule K V} (hN : NondegOn B W)
    (hW : ∀ v ∈ W, x v ∈ W) (hxW : ∀ v ∈ W, x (x v) = v) :
    NondegOn B (W ⊓ fixS x) := by
  intro u hu h
  apply hN u hu.1
  intro v hv
  rw [decomp_vec x v, map_add]
  rw [h _ ⟨two_smul_add_mem W hW hv, two_smul_add_fix hxW hv⟩, zero_add]
  exact ortho_fix_neg hp hu.2 (two_smul_sub_neg hxW hv)

theorem nondeg_inf_negS (hA : Alt B) (hp : Pres B x) {W : Submodule K V} (hN : NondegOn B W)
    (hW : ∀ v ∈ W, x v ∈ W) (hxW : ∀ v ∈ W, x (x v) = v) :
    NondegOn B (W ⊓ negS x) := by
  intro u hu h
  apply hN u hu.1
  intro v hv
  rw [decomp_vec x v, map_add]
  rw [h _ ⟨two_smul_sub_mem W hW hv, two_smul_sub_neg hxW hv⟩, add_zero]
  exact ortho_neg_fix hA hp hu.2 (two_smul_add_fix hxW hv)

/-! ## Two-dimensional pieces -/

variable [FiniteDimensional K V]

theorem exists_ne_zero_of_finrank_pos {P : Submodule K V} (h : 0 < finrank K P) :
    ∃ w ∈ P, w ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (fun h0 => by rw [h0, finrank_bot] at h; exact lt_irrefl 0 h)

theorem eq_top_of_finrank_eq {P W : Submodule K V} (hWP : W ≤ P)
    (h : finrank K W = finrank K P) : W = P :=
  Submodule.eq_of_le_of_finrank_eq hWP h

/-- A nonzero vector in a 1-dimensional subspace spans it. -/
theorem exists_smul_of_finrank_one {F : Submodule K V} (h1 : finrank K F = 1) {u : V}
    (hu : u ∈ F) (hu0 : u ≠ 0) {p : V} (hp : p ∈ F) : ∃ c : K, p = c • u := by
  have hne : (⟨u, hu⟩ : F) ≠ 0 := fun h => hu0 (by simpa using congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u, hu⟩ : F) hne).mp h1 ⟨p, hp⟩
  exact ⟨c, by simpa using (congrArg Subtype.val hc).symm⟩

/-- **2-dimensional involutions are `±1`.** -/
theorem two_dim_inv (hA : Alt B) {P : Submodule K V} (hP2 : finrank K P = 2)
    (hN : NondegOn B P) {z : V →ₗ[K] V} (hp : Pres B z) (hzP : ∀ v ∈ P, z v ∈ P)
    (hzz : ∀ v ∈ P, z (z v) = v) :
    (∀ v ∈ P, z v = v) ∨ (∀ v ∈ P, z v = -v) := by
  have hs := finrank_split' P hzP hzz
  rw [hP2] at hs
  by_cases hF : finrank K (P ⊓ fixS z : Submodule K V) = 0
  · right
    have hNP : (P ⊓ negS z : Submodule K V) = P :=
      eq_top_of_finrank_eq inf_le_left (by rw [hP2]; omega)
    intro v hv
    have : v ∈ (P ⊓ negS z : Submodule K V) := by rw [hNP]; exact hv
    exact mem_negS.mp this.2
  by_cases hG : finrank K (P ⊓ negS z : Submodule K V) = 0
  · left
    have hFP : (P ⊓ fixS z : Submodule K V) = P :=
      eq_top_of_finrank_eq inf_le_left (by rw [hP2]; omega)
    intro v hv
    have : v ∈ (P ⊓ fixS z : Submodule K V) := by rw [hFP]; exact hv
    exact mem_fixS.mp this.2
  exfalso
  have hF1 : finrank K (P ⊓ fixS z : Submodule K V) = 1 := by omega
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_finrank_pos (P := P ⊓ fixS z) (by omega)
  apply hu0
  apply hN u hu.1
  intro v hv
  rw [decomp_vec z v, map_add]
  obtain ⟨c, hc⟩ := exists_smul_of_finrank_one hF1 hu hu0
    (⟨two_smul_add_mem P hzP hv, two_smul_add_fix hzz hv⟩ : (2 : K) • (v + z v) ∈ P ⊓ fixS z)
  rw [hc, map_smul, hA u, smul_zero, zero_add]
  exact ortho_fix_neg hp hu.2 (two_smul_sub_neg hzz hv)

theorem sq_add_one_ne : ∀ c : K, c * c + 1 ≠ 0 := by decide

theorem not_multiple_of_sq_neg {P : Submodule K V} {z : V →ₗ[K] V}
    (hsq : ∀ v ∈ P, z (z v) = -v) {w : V} (hw : w ∈ P) (hw0 : w ≠ 0) (c : K) :
    z w ≠ c • w := by
  intro h
  have h2 := hsq w hw
  rw [h, map_smul, h, smul_smul] at h2
  have : (c * c + 1) • w = 0 := by rw [add_smul, h2, one_smul, neg_add_cancel]
  rcases smul_eq_zero.mp this with h3 | h3
  · exact sq_add_one_ne c h3
  · exact hw0 h3

theorem pair_indep {w u : V} (hw0 : w ≠ 0) (hu : ∀ c : K, u ≠ c • w) :
    LinearIndependent K ![w, u] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hw0, rfl⟩
  · exfalso
    apply hu (-(t⁻¹ * s))
    have : t • u = -(s • w) := eq_neg_of_add_eq_zero_right hst
    calc u = t⁻¹ • (t • u) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = -(t⁻¹ * s) • w := by rw [this, smul_neg, smul_smul, neg_smul]

/-- Two independent vectors of a 2-dimensional subspace span it. -/
theorem span_pair_eq {P : Submodule K V} (hP2 : finrank K P = 2) {w u : V} (hw : w ∈ P)
    (hu : u ∈ P) (hi : LinearIndependent K ![w, u]) :
    Submodule.span K {w, u} = P := by
  apply eq_top_of_finrank_eq
  · rw [Submodule.span_le]
    intro v hv
    rcases hv with rfl | hv
    · exact hw
    · rw [Set.mem_singleton_iff.mp hv]; exact hu
  · have := finrank_span_eq_card hi
    have hr : Set.range ![w, u] = {w, u} := by
      ext a; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h) <;> simp [← h]
      · rintro (h | h) <;> simp [h]
    rw [hr] at this
    rw [hP2, this]; simp

/-- **Counting maps on a 2-dimensional subspace.** At most 8 maps (distinct on `P`) that are
`±1` or square to `-1` on `P`. -/
theorem two_dim_card {ι : Type*} [Finite ι] {P : Submodule K V} (hP2 : finrank K P = 2)
    (f : ι → V →ₗ[K] V) (hfP : ∀ i, ∀ v ∈ P, f i v ∈ P)
    (htype : ∀ i, (∀ v ∈ P, f i v = v) ∨ (∀ v ∈ P, f i v = -v) ∨ (∀ v ∈ P, f i (f i v) = -v))
    (hinj : ∀ i j, (∀ v ∈ P, f i v = f j v) → i = j) : Nat.card ι ≤ 8 := by
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_finrank_pos (P := P) (by omega)
  let φ : ι → {x : P // x ≠ 0} := fun i => ⟨⟨f i w, hfP i w hw⟩, by
    intro h
    have h' : f i w = 0 := by simpa using congrArg Subtype.val h
    rcases htype i with h1 | h1 | h1
    · exact hw0 ((h1 w hw).symm.trans h')
    · exact hw0 (neg_eq_zero.mp ((h1 w hw).symm.trans h'))
    · exact hw0 (neg_eq_zero.mp ((h1 w hw).symm.trans (by rw [h', map_zero])))⟩
  have hφ : Function.Injective φ := by
    intro i j hij
    have e : f i w = f j w := by simpa [φ] using congrArg (fun x => (x.1 : V)) hij
    apply hinj
    have hne : w ≠ -w := fun h => hw0 (eq_zero_of_add_self (by
      nth_rewrite 1 [h]; exact neg_add_cancel w))
    rcases htype i with hi | hi | hi <;> rcases htype j with hj | hj | hj
    · intro v hv; rw [hi v hv, hj v hv]
    · exact absurd (show w = -w from (hi w hw).symm.trans (e.trans (hj w hw))) hne
    · exact absurd (show f j w = (1 : K) • w by rw [← e, hi w hw, one_smul])
        (not_multiple_of_sq_neg hj hw hw0 1)
    · exact absurd (show w = -w from (hj w hw).symm.trans (e.symm.trans (hi w hw))) hne
    · intro v hv; rw [hi v hv, hj v hv]
    · exact absurd (show f j w = (-1 : K) • w by rw [← e, hi w hw, neg_one_smul])
        (not_multiple_of_sq_neg hj hw hw0 (-1))
    · exact absurd (show f i w = (1 : K) • w by rw [e, hj w hw, one_smul])
        (not_multiple_of_sq_neg hi hw hw0 1)
    · exact absurd (show f i w = (-1 : K) • w by rw [e, hj w hw, neg_one_smul])
        (not_multiple_of_sq_neg hi hw hw0 (-1))
    · -- both square to `-1`: agree on `w` and `f i w`, which span `P`
      have hind := pair_indep hw0 (not_multiple_of_sq_neg hi hw hw0)
      have hspan := span_pair_eq hP2 hw (hfP i w hw) hind
      intro v hv
      rw [← hspan] at hv
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
      have e2 : f i (f i w) = f j (f i w) := by rw [hi w hw, e, hj w hw]
      simp only [map_add, map_smul]
      rw [e2, e]
  haveI : Finite P := Module.finite_of_finite K
  let ψ : Option ι → P := fun o => match o with
    | none => 0
    | some i => (φ i).1
  have hψ : Function.Injective ψ := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd hab.symm (φ b).2
    · exact absurd hab (φ a).2
    · exact congrArg some (hφ (Subtype.ext hab))
  have h9 : Nat.card P = 9 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hP2]; simp
  have hle := Nat.card_le_card_of_injective ψ hψ
  haveI := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card (α := Option ι), Fintype.card_option,
    ← Nat.card_eq_fintype_card, h9] at hle
  omega

end CFSG.LeanEval.Ore.M3B.UPure
