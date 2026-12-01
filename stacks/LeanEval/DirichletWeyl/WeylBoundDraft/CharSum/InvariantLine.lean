module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Invariant lines of a normal subgroup in a 2-dimensional representation
(BLUEPRINT-CS.md, node V3a)

Let `ρ : Representation K Γ V` with `finrank K V = 2` and `N ⊴ Γ` a normal subgroup stabilising a
line.

* `DirichletWeylBound.CharSum.exists_scalar_of_three_stable_lines`: an endomorphism of a
2-dimensional space stabilising three pairwise distinct lines is a scalar.
* `DirichletWeylBound.CharSum.exists_stable_line_of_normal`: either `N` acts by scalars, or some
  subgroup `Γ' ⊇ N` of index `≤ 2` stabilises a line.
* `DirichletWeylBound.CharSum.exists_characters_trace_of_stable_line`: if all of `ρ g` stabilise a
  line `L`, then `tr (ρ g) = a g + b g` for characters `a, b : G →* Kˣ` (action on `L` and `V/L`).
-/

@[expose] public section

open Module

namespace DirichletWeylBound.CharSum

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

section Lines

variable [FiniteDimensional K V]

lemma line_inf_eq_bot (hV : finrank K V = 2) {L₁ L₂ : Submodule K V} (h₁ : finrank K L₁ = 1)
    (h₂ : finrank K L₂ = 1) (h : L₁ ≠ L₂) : L₁ ⊓ L₂ = ⊥ := by
  have hle : finrank K ↥(L₁ ⊓ L₂) ≤ 1 := h₁ ▸ Submodule.finrank_mono inf_le_left
  have hne : finrank K ↥(L₁ ⊓ L₂) ≠ 1 := by
    intro h1
    apply h
    have e1 : L₁ ⊓ L₂ = L₁ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, h₁])
    have e2 : L₁ ⊓ L₂ = L₂ :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, h₂])
    rw [← e1, e2]
  exact Submodule.finrank_eq_zero.mp (by omega)

lemma line_sup_eq_top (hV : finrank K V = 2) {L₁ L₂ : Submodule K V} (h₁ : finrank K L₁ = 1)
    (h₂ : finrank K L₂ = 1) (h : L₁ ≠ L₂) : L₁ ⊔ L₂ = ⊤ := by
  have := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  rw [line_inf_eq_bot hV h₁ h₂ h] at this
  simp only [finrank_bot, h₁, h₂] at this
  exact Submodule.eq_top_of_finrank_eq (by omega)

lemma line_eq_of_mem (hV : finrank K V = 2) {L₁ L₂ : Submodule K V} (h₁ : finrank K L₁ = 1)
    (h₂ : finrank K L₂ = 1) {v : V} (hv₁ : v ∈ L₁) (hv₂ : v ∈ L₂) (hv : v ≠ 0) : L₁ = L₂ := by
  by_contra h
  have := line_inf_eq_bot hV h₁ h₂ h
  have hm : v ∈ L₁ ⊓ L₂ := ⟨hv₁, hv₂⟩
  rw [this] at hm
  exact hv (by simpa using hm)

/-- A stable line is an eigenline. -/
lemma exists_eigen_of_stable_line {L : Submodule K V} (h : finrank K L = 1) (f : V →ₗ[K] V)
    (hf : L.map f ≤ L) : ∃ c : K, ∀ x ∈ L, f x = c • x := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp h
  have hfv : f v ∈ L := hf ⟨v, v.2, rfl⟩
  obtain ⟨c, hc⟩ := hv ⟨f v, hfv⟩
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨d, hd⟩ := hv ⟨x, hx⟩
  have hx' : x = d • (v : V) := by simpa using (congrArg Subtype.val hd).symm
  have hc' : f v = c • (v : V) := by simpa using (congrArg Subtype.val hc).symm
  rw [hx', map_smul, hc', smul_comm]

/-- An endomorphism of a 2-dimensional space stabilising three pairwise distinct lines is a
scalar. -/
theorem exists_scalar_of_three_stable_lines (hV : finrank K V = 2) (f : V →ₗ[K] V)
    {L₁ L₂ L₃ : Submodule K V} (h₁ : finrank K L₁ = 1) (h₂ : finrank K L₂ = 1)
    (h₃ : finrank K L₃ = 1) (s₁ : L₁.map f ≤ L₁) (s₂ : L₂.map f ≤ L₂) (s₃ : L₃.map f ≤ L₃)
    (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃) : ∃ c : K, f = c • LinearMap.id := by
  obtain ⟨c₁, e₁⟩ := exists_eigen_of_stable_line h₁ f s₁
  obtain ⟨c₂, e₂⟩ := exists_eigen_of_stable_line h₂ f s₂
  obtain ⟨c₃, e₃⟩ := exists_eigen_of_stable_line h₃ f s₃
  have hbot := line_inf_eq_bot hV h₁ h₂ h12
  have htop := line_sup_eq_top hV h₁ h₂ h12
  obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.mp h₃
  have hv3 : (v : V) ∈ L₁ ⊔ L₂ := htop ▸ Submodule.mem_top
  obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hv3
  have hvne : (v : V) ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hx₁0 : x₁ ≠ 0 := by
    rintro rfl
    rw [zero_add] at hsum
    exact h23 (line_eq_of_mem hV h₂ h₃ (hsum ▸ hx₂) v.2 hvne)
  have hx₂0 : x₂ ≠ 0 := by
    rintro rfl
    rw [add_zero] at hsum
    exact h13 (line_eq_of_mem hV h₁ h₃ (hsum ▸ hx₁) v.2 hvne)
  have key : (c₃ - c₁) • x₁ = (c₂ - c₃) • x₂ := by
    have := e₃ _ v.2
    rw [← hsum, map_add, e₁ _ hx₁, e₂ _ hx₂, smul_add] at this
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (c₂ • x₂) (c₁ • x₁)]
    exact this.symm
  have hmem : (c₃ - c₁) • x₁ ∈ L₁ ⊓ L₂ :=
    ⟨L₁.smul_mem _ hx₁, key ▸ L₂.smul_mem _ hx₂⟩
  rw [hbot] at hmem
  have k1 : (c₃ - c₁) • x₁ = 0 := by simpa using hmem
  have k2 : (c₂ - c₃) • x₂ = 0 := key ▸ k1
  have a1 : c₁ = c₃ := by
    rcases smul_eq_zero.mp k1 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hx₁0
  have a2 : c₂ = c₃ := by
    rcases smul_eq_zero.mp k2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hx₂0
  refine ⟨c₃, LinearMap.ext fun x => ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ L₁ ⊔ L₂)
  simp [e₁ _ hy₁, e₂ _ hy₂, a1, a2, smul_add]

end Lines

section Normal

variable {Γ : Type*} [Group Γ]

lemma finrank_map_line (ρ : Representation K Γ V) (g : Γ) {L : Submodule K V} (h : finrank K L = 1)
    :
    finrank K (L.map (ρ g)) = 1 := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinear (ρ g) (ρ g⁻¹)
    (by ext; simp [← Module.End.mul_apply, ← map_mul])
    (by ext; simp [← Module.End.mul_apply, ← map_mul])
  have : L.map (ρ g) = L.map (e : V →ₗ[K] V) := rfl
  rw [this, LinearEquiv.finrank_map_eq]; exact h

/-- The action of `Γ` on the submodules of `V` through a representation. -/
@[instance_reducible]
def lineAction (ρ : Representation K Γ V) : MulAction Γ (Submodule K V) where
  smul g L := L.map (ρ g)
  one_smul L := by show L.map (ρ 1) = L; rw [map_one]; exact Submodule.map_id L
  mul_smul g h L := by
    show L.map (ρ (g * h)) = (L.map (ρ h)).map (ρ g)
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

/-- If a normal subgroup `N` of `Γ` stabilises a line in a 2-dimensional representation, then either
`N` acts by scalars, or a subgroup `Γ' ⊇ N` of index `1` or `2` stabilises a line. -/
theorem exists_stable_line_of_normal (hV : finrank K V = 2) (ρ : Representation K Γ V)
    (N : Subgroup Γ) [N.Normal]
    (hN : ∃ L : Submodule K V, finrank K L = 1 ∧ ∀ n ∈ N, L.map (ρ n) ≤ L) :
    (∀ n ∈ N, ∃ c : K, ρ n = c • LinearMap.id) ∨
    ∃ Γ' : Subgroup Γ, N ≤ Γ' ∧ (Γ'.index = 1 ∨ Γ'.index = 2) ∧
      ∃ L : Submodule K V, finrank K L = 1 ∧ (∀ g ∈ Γ', L.map (ρ g) ≤ L) ∧
        ∀ g, g ∉ Γ' → ¬ L.map (ρ g) ≤ L := by
  haveI : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  by_cases hs : ∀ n ∈ N, ∃ c : K, ρ n = c • LinearMap.id
  · exact Or.inl hs
  right
  push Not at hs
  obtain ⟨n₀, hn₀, hn₀'⟩ := hs
  obtain ⟨L₀, hL₀, hL₀N⟩ := hN
  letI := lineAction ρ
  have horb : ∀ L ∈ MulAction.orbit Γ L₀, finrank K L = 1 ∧ ∀ n ∈ N, L.map (ρ n) ≤ L := by
    rintro _ ⟨g, rfl⟩
    refine ⟨finrank_map_line ρ g hL₀, fun n hn => ?_⟩
    change (L₀.map (ρ g)).map (ρ n) ≤ L₀.map (ρ g)
    have hc : g⁻¹ * n * g ∈ N := by
      have := Subgroup.Normal.conj_mem ‹N.Normal› n hn g⁻¹
      simpa using this
    have e : ρ n * ρ g = ρ g * ρ (g⁻¹ * n * g) := by
      rw [← map_mul, ← map_mul]; congr 1; group
    calc (L₀.map (ρ g)).map (ρ n) = L₀.map (ρ n * ρ g) := by
          rw [Module.End.mul_eq_comp, Submodule.map_comp]
      _ = (L₀.map (ρ (g⁻¹ * n * g))).map (ρ g) := by
          rw [e, Module.End.mul_eq_comp, Submodule.map_comp]
      _ ≤ L₀.map (ρ g) := Submodule.map_mono (hL₀N _ hc)
  refine ⟨MulAction.stabilizer Γ L₀, ?_, ?_, L₀, hL₀, ?_, ?_⟩
  · intro n hn
    rw [MulAction.mem_stabilizer_iff]
    change L₀.map (ρ n) = L₀
    exact Submodule.eq_of_le_of_finrank_eq (hL₀N n hn) (by rw [finrank_map_line ρ n hL₀, hL₀])
  · rw [MulAction.index_stabilizer]
    have hno : ∀ a ∈ MulAction.orbit Γ L₀, ∀ b ∈ MulAction.orbit Γ L₀, ∀ c ∈ MulAction.orbit Γ L₀,
        a ≠ b → a ≠ c → b ≠ c → False := by
      intro a ha b hb c hc hab hac hbc
      obtain ⟨ca, ea⟩ := exists_scalar_of_three_stable_lines hV (ρ n₀) (horb a ha).1 (horb b hb).1
        (horb c hc).1 ((horb a ha).2 n₀ hn₀) ((horb b hb).2 n₀ hn₀) ((horb c hc).2 n₀ hn₀)
        hab hac hbc
      exact hn₀' ca ea
    have hfin : (MulAction.orbit Γ L₀).Finite := by
      by_contra hinf
      obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      exact hno a (ht (by simp)) b (ht (by simp)) c (ht (by simp)) hab hac hbc
    have hpos : 0 < (MulAction.orbit Γ L₀).ncard :=
      (Set.ncard_pos hfin).mpr ⟨L₀, MulAction.mem_orbit_self L₀⟩
    have hle : (MulAction.orbit Γ L₀).ncard ≤ 2 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hfin).mp hlt
      exact hno a ha b hb c hc hab hac hbc
    omega
  · intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg
    exact (show L₀.map (ρ g) = L₀ from hg).le
  · intro g hg hle
    apply hg
    rw [MulAction.mem_stabilizer_iff]
    exact Submodule.eq_of_le_of_finrank_eq hle ((finrank_map_line ρ g hL₀).trans hL₀.symm)

end Normal

section Characters

variable {G : Type*} [Group G]

/-- If every `ρ g` stabilises a line `L` in a 2-dimensional representation, then `tr (ρ g) = a g + b
g`
for characters `a, b : G →* Kˣ` (the actions on `L` and on `V / L`). -/
theorem exists_characters_trace_of_stable_line (hV : finrank K V = 2) (ρ : Representation K G V)
    {L : Submodule K V} (hL : finrank K L = 1) (hst : ∀ g, L.map (ρ g) ≤ L) :
    ∃ a b : G →* Kˣ, ∀ g, LinearMap.trace K V (ρ g) = (a g : K) + (b g : K) := by
  haveI : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.mp hL
  set v₁ : V := (v : V) with hv₁
  have hv₁0 : v₁ ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hv₁L : v₁ ∈ L := v.2
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : V, v₂ ∉ L := by
    by_contra hall
    push Not at hall
    have : L = ⊤ := eq_top_iff.mpr fun x _ => hall x
    rw [this, finrank_top] at hL
    omega
  have hli : LinearIndependent K ![v₁, v₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply hv₂
      have : v₂ = (-(s / t)) • v₁ := by
        have h2 : t • v₂ = -(s • v₁) := eq_neg_of_add_eq_zero_right hst
        calc v₂ = t⁻¹ • (t • v₂) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
      rw [this]; exact L.smul_mem _ hv₁L
    subst ht
    simp only [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hv₁0, rfl⟩
  let B : Basis (Fin 2) K V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hV])
  have hB0 : B 0 = v₁ := by simp [B]
  have hB1 : B 1 = v₂ := by simp [B]
  have h0 : B.repr v₁ 1 = 0 := by rw [← hB0]; simp [Basis.repr_self]
  have h0' : B.repr v₁ 0 = 1 := by rw [← hB0]; simp [Basis.repr_self]
  have h1 : B.repr v₂ 1 = 1 := by rw [← hB1]; simp [Basis.repr_self]
  have heig : ∀ g, ∃ c : K, ρ g v₁ = c • v₁ := fun g =>
    (exists_eigen_of_stable_line hL (ρ g) (hst g)).imp fun c hc => hc v₁ hv₁L
  choose a₀ ha₀ using heig
  have ainj : ∀ c d : K, c • v₁ = d • v₁ → c = d := fun c d h => by
    have := sub_eq_zero.mpr h
    rw [← sub_smul] at this
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv₁0)
  set b₀ : G → K := fun g => B.coord 1 (ρ g v₂) with hb₀
  have hP : ∀ g x, B.coord 1 (ρ g x) = b₀ g * B.coord 1 x := by
    intro g x
    have hx : x = B.repr x 0 • v₁ + B.repr x 1 • v₂ := by
      have := B.sum_repr x
      rw [Fin.sum_univ_two, hB0, hB1] at this
      exact this.symm
    conv_lhs => rw [hx, map_add, map_smul, map_smul, ha₀]
    simp [Basis.coord_apply, h0, h0', hb₀, mul_comm]
  have hmul_a : ∀ g h, a₀ (g * h) = a₀ g * a₀ h := fun g h => by
    apply ainj
    rw [← ha₀, map_mul, Module.End.mul_apply, ha₀ h, map_smul, ha₀ g, smul_smul, mul_comm]
  have hone_a : a₀ 1 = 1 := by
    apply ainj
    rw [← ha₀, one_smul, map_one]; rfl
  have hmul_b : ∀ g h, b₀ (g * h) = b₀ g * b₀ h := fun g h => by
    simp only [hb₀, map_mul, Module.End.mul_apply]
    rw [hP]
  have hone_b : b₀ 1 = 1 := by
    simp [hb₀, ← hB1]
  let A : G →* K := ⟨⟨a₀, hone_a⟩, hmul_a⟩
  let Bc : G →* K := ⟨⟨b₀, hone_b⟩, hmul_b⟩
  refine ⟨A.toHomUnits, Bc.toHomUnits, fun g => ?_⟩
  rw [LinearMap.trace_eq_matrix_trace K B, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, hB0, hB1, ha₀]
  simp [MonoidHom.coe_toHomUnits, A, Bc, hb₀, hB0, hB1, ha₀, h0', h1]

end Characters

end DirichletWeylBound.CharSum
