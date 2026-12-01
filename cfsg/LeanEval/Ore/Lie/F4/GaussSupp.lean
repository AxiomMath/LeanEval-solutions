module

public import LeanEval.Ore.Lie.F4.GaussH2Bounds
public import LeanEval.Ore.Lie.F4.GaussH2Poly
public import LeanEval.Ore.Lie.F4.GaussH2LvlA

/-!
# Support and degree of the entries of `y_j(X)`, `x_j(X)`

Every entry of the universal matrices `Ay τ j`, `Ax τ j` is a monomial `c X^k` whose exponent is the
height difference of the two labels, and which vanishes unless the two lattice weights differ by
`k α_j`.  Consequently `F_j`, `E_j` are supported on pairs with lattice weights differing by `α_j`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag}

/-- Column `b` of `y_j(X)`: coordinate `ρ` is `c X^k`, `k = wt b - wt ρ`, and `c ≠ 0` forces
`lw b = lw ρ + k α_j`. -/
@[expose] def MSy (j : Fin τ.rank) (b : Label τ) (v : Label τ →₀ ℤ[X]) : Prop :=
  ∀ ρ : Label τ, ∃ c : ℤ, v ρ = C c * X ^ (b.weight - ρ.weight).toNat ∧
    (c ≠ 0 → ρ.weight ≤ b.weight ∧
      b.latticeWeight = ρ.latticeWeight + (b.weight - ρ.weight) • (Pi.single j 1 : Fin τ.rank → ℤ))

/-- Column `b` of `x_j(X)`. -/
@[expose] def MSx (j : Fin τ.rank) (b : Label τ) (v : Label τ →₀ ℤ[X]) : Prop :=
  ∀ ρ : Label τ, ∃ c : ℤ, v ρ = C c * X ^ (ρ.weight - b.weight).toNat ∧
    (c ≠ 0 → b.weight ≤ ρ.weight ∧
      ρ.latticeWeight = b.latticeWeight + (ρ.weight - b.weight) • (Pi.single j 1 : Fin τ.rank → ℤ))

section MS
variable {j : Fin τ.rank} {b : Label τ}

theorem MSy.add {v w : Label τ →₀ ℤ[X]} (hv : MSy j b v) (hw : MSy j b w) : MSy j b (v + w) := by
  intro ρ
  obtain ⟨c, hc, hc'⟩ := hv ρ
  obtain ⟨d, hd, hd'⟩ := hw ρ
  refine ⟨c + d, by rw [Finsupp.add_apply, hc, hd, C_add]; ring, fun h => ?_⟩
  by_cases h1 : c = 0
  · subst h1; exact hd' (by simpa using h)
  · exact hc' h1

theorem MSx.add {v w : Label τ →₀ ℤ[X]} (hv : MSx j b v) (hw : MSx j b w) : MSx j b (v + w) := by
  intro ρ
  obtain ⟨c, hc, hc'⟩ := hv ρ
  obtain ⟨d, hd, hd'⟩ := hw ρ
  refine ⟨c + d, by rw [Finsupp.add_apply, hc, hd, C_add]; ring, fun h => ?_⟩
  by_cases h1 : c = 0
  · subst h1; exact hd' (by simpa using h)
  · exact hc' h1

theorem MSy.sum {ι : Type*} (s : Finset ι) {f : ι → Label τ →₀ ℤ[X]}
    (h : ∀ i ∈ s, MSy j b (f i)) : MSy j b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ρ; exact ⟨0, by simp, fun h => absurd rfl h⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MSx.sum {ι : Type*} (s : Finset ι) {f : ι → Label τ →₀ ℤ[X]}
    (h : ∀ i ∈ s, MSx j b (f i)) : MSx j b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro ρ; exact ⟨0, by simp, fun h => absurd rfl h⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MSy.single_self (j : Fin τ.rank) (b : Label τ) : MSy j b (Finsupp.single b 1) := by
  intro ρ
  by_cases h : b = ρ
  · subst h; exact ⟨1, by simp, fun _ => ⟨le_rfl, by simp⟩⟩
  · exact ⟨0, by simp [Finsupp.single_apply, h], fun h0 => absurd rfl h0⟩

theorem MSx.single_self (j : Fin τ.rank) (b : Label τ) : MSx j b (Finsupp.single b 1) := by
  intro ρ
  by_cases h : b = ρ
  · subst h; exact ⟨1, by simp, fun _ => ⟨le_rfl, by simp⟩⟩
  · exact ⟨0, by simp [Finsupp.single_apply, h], fun h0 => absurd rfl h0⟩

/-- `N X^k • single x 1`. -/
theorem MSy.smul_single (N k : ℕ) (x : Label τ) {p : ℤ[X]} (hp : p = (N : ℤ[X]) * X ^ k)
    (h : N ≠ 0 → x.weight + k = b.weight ∧ b.latticeWeight = x.latticeWeight + (k : ℤ) • Pi.single j 1) :
    MSy j b (p • Finsupp.single x (1 : ℤ[X])) := by
  intro ρ
  by_cases hρ : x = ρ
  · subst hρ
    by_cases hN : N = 0
    · subst hN; exact ⟨0, by simp [hp], fun h0 => absurd rfl h0⟩
    · obtain ⟨hw, hl⟩ := h hN
      have e : (b.weight - x.weight).toNat = k := by omega
      refine ⟨N, ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rw [Finsupp.smul_apply, Finsupp.single_apply, if_pos rfl, smul_eq_mul, mul_one, hp, e]
        simp
      · have : b.weight - x.weight = k := by omega
        rw [this]; exact hl
  · exact ⟨0, by simp [Finsupp.single_apply, hρ], fun h0 => absurd rfl h0⟩

theorem MSx.smul_single (N k : ℕ) (x : Label τ) {p : ℤ[X]} (hp : p = (N : ℤ[X]) * X ^ k)
    (h : N ≠ 0 → b.weight + k = x.weight ∧ x.latticeWeight = b.latticeWeight + (k : ℤ) • Pi.single j 1) :
    MSx j b (p • Finsupp.single x (1 : ℤ[X])) := by
  intro ρ
  by_cases hρ : x = ρ
  · subst hρ
    by_cases hN : N = 0
    · subst hN; exact ⟨0, by simp [hp], fun h0 => absurd rfl h0⟩
    · obtain ⟨hw, hl⟩ := h hN
      have e : (x.weight - b.weight).toNat = k := by omega
      refine ⟨N, ?_, fun _ => ⟨by omega, ?_⟩⟩
      · rw [Finsupp.smul_apply, Finsupp.single_apply, if_pos rfl, smul_eq_mul, mul_one, hp, e]
        simp
      · have : x.weight - b.weight = k := by omega
        rw [this]; exact hl
  · exact ⟨0, by simp [Finsupp.single_apply, hρ], fun h0 => absurd rfl h0⟩

theorem MSy.smul_root (N k : ℕ) (β : Fin τ.rank → ℤ) {p : ℤ[X]} (hp : p = (N : ℤ[X]) * X ^ k)
    (h : ∀ hβ : IsRoot τ β, N ≠ 0 → Label.weight (Sum.inr ⟨β, hβ⟩ : Label τ) + k = b.weight ∧
      b.latticeWeight = β + (k : ℤ) • Pi.single j 1) :
    MSy j b (p • rootVec τ ℤ[X] β) := by
  by_cases hβ : IsRoot τ β
  · rw [rootVec_eq_single_of_isRoot hβ]
    exact MSy.smul_single N k _ hp (fun hN => h hβ hN)
  · have : rootVec τ ℤ[X] β = 0 := dif_neg hβ
    rw [this, smul_zero]
    intro ρ; exact ⟨0, by simp, fun h0 => absurd rfl h0⟩

theorem MSx.smul_root (N k : ℕ) (β : Fin τ.rank → ℤ) {p : ℤ[X]} (hp : p = (N : ℤ[X]) * X ^ k)
    (h : ∀ hβ : IsRoot τ β, N ≠ 0 → b.weight + k = Label.weight (Sum.inr ⟨β, hβ⟩ : Label τ) ∧
      β = b.latticeWeight + (k : ℤ) • Pi.single j 1) :
    MSx j b (p • rootVec τ ℤ[X] β) := by
  by_cases hβ : IsRoot τ β
  · rw [rootVec_eq_single_of_isRoot hβ]
    exact MSx.smul_single N k _ hp (fun hN => h hβ hN)
  · have : rootVec τ ℤ[X] β = 0 := dif_neg hβ
    rw [this, smul_zero]
    intro ρ; exact ⟨0, by simp, fun h0 => absurd rfl h0⟩

end MS

theorem MSy_yOp (i : Fin τ.rank) (b : Label τ) : MSy i b (yOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [yOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine MSy.add (MSy.single_self _ _) (MSy.smul_root (τ.cartan j i).natAbs 1 _ (by simp) ?_)
    intro hβ _
    refine ⟨by simp [Label.weight, height_neg_single], ?_⟩
    simp [Label.latticeWeight]
  · simp only
    split_ifs with h1 h2
    · exact MSy.single_self _ _
    · refine MSy.add (MSy.add (MSy.single_self _ _)
        (MSy.smul_single 1 1 (Sum.inl i) (by simp) ?_)) (MSy.smul_root 1 2 _ (by simp) ?_)
      · intro _
        refine ⟨by simp [Label.weight, h2, height_single], ?_⟩
        simp [Label.latticeWeight, h2]
      · intro hβ _
        refine ⟨by simp [Label.weight, h2, height_neg_single, height_single], ?_⟩
        simp [Label.latticeWeight, h2]
        ext t
        simp [Pi.single_apply]
        split_ifs <;> ring
    · refine MSy.sum _ fun k hk => MSy.smul_root ((stringUp τ i α.1 + k).choose k) k _ (by simp) ?_
      intro hβ _
      refine ⟨?_, ?_⟩
      · have := height_sub_single (τ := τ) i α.1 (k : ℤ)
        simp only [Label.weight, this]
        omega
      · simp [Label.latticeWeight]

theorem height_add_smul_single (i : Fin τ.rank) (α : Fin τ.rank → ℤ) (k : ℤ) :
    height (α + k • (Pi.single i 1 : Fin τ.rank → ℤ)) = height α + k := by
  simp [height, Finset.sum_add_distrib, Pi.single_apply]

theorem MSx_xOp (i : Fin τ.rank) (b : Label τ) : MSx i b (xOp τ ℤ[X] i X (Finsupp.single b 1)) := by
  classical
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    refine MSx.add (MSx.single_self _ _) (MSx.smul_root (τ.cartan j i).natAbs 1 _ (by simp) ?_)
    intro hβ _
    refine ⟨by simp [Label.weight, height_single], ?_⟩
    simp [Label.latticeWeight]
  · simp only
    split_ifs with h1 h2
    · exact MSx.single_self _ _
    · refine MSx.add (MSx.add (MSx.single_self _ _)
        (MSx.smul_single 1 1 (Sum.inl i) (by simp) ?_)) (MSx.smul_root 1 2 _ (by simp) ?_)
      · intro _
        refine ⟨by simp [Label.weight, h2, height_neg_single], ?_⟩
        simp [Label.latticeWeight, h2]
      · intro hβ _
        refine ⟨by simp [Label.weight, h2, height_neg_single, height_single], ?_⟩
        simp [Label.latticeWeight, h2]
        ext t
        simp [Pi.single_apply] <;> (split_ifs <;> ring)
    · refine MSx.sum _ fun k hk => MSx.smul_root ((stringDown τ i α.1 + k).choose k) k _ (by simp) ?_
      intro hβ _
      refine ⟨?_, ?_⟩
      · have := height_add_smul_single (τ := τ) i α.1 (k : ℤ)
        simp only [Label.weight, this]
      · simp [Label.latticeWeight]

end CFSG.LeanEval.Ore.Chev
