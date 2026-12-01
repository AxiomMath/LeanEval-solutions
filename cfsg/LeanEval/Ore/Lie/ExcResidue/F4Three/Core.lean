module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Assemble
public import LeanEval.Ore.Lie.ExcResidue.TorusPiDiagE8
public import LeanEval.Ore.Lie.ExcResidue.BitClose
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo

/-!
# F4(3): from the square bit to `hcore`

`f4_three_core`: every non-central `g` of `adjointGroup F4 𝔽₃` has a conjugate `x * π (incG1 A) * y`
with `x ∈ oppRadical`, `y ∈ parabolicRadical` for the `A₂ × A₁` Levi `a` (`α₃` removed).

Inputs: `exists_conj_cell_sq` (309b7409, black box) at node `α₃` with `e = (2,4,6,3)`, so `SqBit`
forces the `α₄` torus coordinate to be trivial; such torus elements are products of coroot elements
`h_{α_i}(-1)`, `i ∈ {1,2,4}`, which lie in `π (incG1 _)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.TauCetiBridge.BigCell CFSG.LeanEval.Ore.Chev
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- the `ϖ₃` row of the inverse Cartan matrix of `F4` (in this convention). -/
@[expose] def eF4 : Fin Tag.F4.rank → ℤ := ![2, 4, 6, 3]

theorem invCartanRow_F4 : InvCartanRow Tag.F4 ⟨2, by decide⟩ eF4 := by
  unfold InvCartanRow eF4
  decide +kernel

theorem a4_one : ∀ a : Fin Tag.F4.rank → (ZMod 3)ˣ, ∏ i, a i ^ eF4 i = 1 → a ⟨3, by decide⟩ = 1 := by
  unfold eF4
  decide +kernel

/-- the Levi nodes `α1, α2, α4` -/
@[expose] def nodeL : Fin 3 → Fin Tag.F4.rank := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]

theorem bit_cover_F4 : ∀ a : Fin Tag.F4.rank → (ZMod 3)ˣ, a ⟨3, by decide⟩ = 1 →
    ∃ c : Fin 3 → Bool, a = ∏ j, (if c j then
      (fun k => (-1 : (ZMod 3)ˣ) ^ Tag.F4.cartan (nodeL j) k) else 1) := by
  unfold nodeL
  decide +kernel

section torus

variable {τ : Tag} {K : Type} [Field K]

theorem pathRoot_succ_eq {m : ℕ} (node : Fin m → Fin τ.rank) (a : Fin m) :
    pathRoot node a.castSucc a.succ = Pi.single (node a) 1 := by
  classical
  have h : a.castSucc < a.succ := Fin.castSucc_lt_succ
  simp only [pathRoot, if_pos h]
  rw [Finset.sum_eq_single a]
  · simp
  · intro l _ hl
    have : ¬ ((a.castSucc : Fin (m + 1)).val ≤ l.val ∧ l.val < (a.succ : Fin (m + 1)).val) := by
      simp only [Fin.coe_castSucc, Fin.val_succ]
      intro ⟨h1, h2⟩
      exact hl (Fin.ext (by omega))
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sign_sq {ε : ℤ} (h : ε = 1 ∨ ε = -1) : (ε : K) * (ε : K) = 1 := by
  rcases h with rfl | rfl <;> simp

/-- The coroot element `h_{α}(-1)` of a path node lies in the image of the path hom. -/
theorem torus_node_mem_pi {m : ℕ} {node : Fin m → Fin τ.rank}
    {ε : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K} (h : PathHomSpec node ε π₁)
    (a : Fin m) :
    ∃ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K, π₁ A = torusElt τ K (node a) (-1) := by
  have hik : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
  have hki : a.succ ≠ a.castSucc := Fin.castSucc_lt_succ.ne'
  set X := Matrix.SpecialLinearGroup.transvection hik
    ((ε a.castSucc a.succ : K) * (((-1 : Kˣ) : K))) with hX
  set Y := Matrix.SpecialLinearGroup.transvection hki
    ((ε a.succ a.castSucc : K) * (-((((-1 : Kˣ)⁻¹ : Kˣ)) : K))) with hY
  have hx : π₁ X = xUnit τ K (node a) (-1) := by
    rw [hX, h.2 a.castSucc a.succ hik, pathRoot_succ_eq, pinnedX_single, ← mul_assoc,
      sign_sq (h.1 _ _), one_mul]
    simp
  have hy : π₁ Y = yUnit τ K (node a) (-((((-1 : Kˣ)⁻¹ : Kˣ)) : K)) := by
    rw [hY, h.2 a.succ a.castSucc hki, pathRoot_neg node hik, pathRoot_succ_eq,
      pinnedX_neg_single, ← mul_assoc, sign_sq (h.1 _ _), one_mul]
  have hW : π₁ (X * Y * X) = weylElt τ K (node a) (-1) := by
    rw [map_mul, map_mul, hx, hy, weylElt_eq_xyx']
    simp
  refine ⟨(X * Y * X) * (X * Y * X), ?_⟩
  rw [map_mul, hW]
  rfl

end torus

section assembly

variable {π : LGrp →* ModGL Tag.F4 F3}

theorem torus_mem_range (hπ : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp incG1))
    (a : Fin Tag.F4.rank → F3ˣ) (ha : a ⟨3, by decide⟩ = 1) :
    ∃ A : Matrix.SpecialLinearGroup (Fin 3) F3 × Matrix.SpecialLinearGroup (Fin 2) F3,
      π (incG1 A) = rootDiagUnit Tag.F4 a := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ'⟩ := hπ
  have hnode : ∀ j : Fin 3, ∃ A : Matrix.SpecialLinearGroup (Fin 3) F3 ×
      Matrix.SpecialLinearGroup (Fin 2) F3, π (incG1 A) = torusElt Tag.F4 F3 (nodeL j) (-1) := by
    intro j
    fin_cases j
    · obtain ⟨A, hA⟩ := torus_node_mem_pi h₁ (0 : Fin 2)
      refine ⟨(A, 1), ?_⟩
      have := hπ' A 1
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_one, mul_one]
      exact hA
    · obtain ⟨A, hA⟩ := torus_node_mem_pi h₁ (1 : Fin 2)
      refine ⟨(A, 1), ?_⟩
      have := hπ' A 1
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_one, mul_one]
      exact hA
    · obtain ⟨A, hA⟩ := torus_node_mem_pi h₂ (0 : Fin 1)
      refine ⟨(1, A), ?_⟩
      have := hπ' 1 A
      simp only [MonoidHom.comp_apply] at this
      rw [this, map_one, one_mul]
      exact hA
  obtain ⟨c, rfl⟩ := bit_cover_F4 a ha
  have key : ∀ (S : Finset (Fin 3)), ∃ A : Matrix.SpecialLinearGroup (Fin 3) F3 ×
      Matrix.SpecialLinearGroup (Fin 2) F3, π (incG1 A) = rootDiagUnit Tag.F4 (∏ j ∈ S,
        (if c j then (fun k => (-1 : F3ˣ) ^ Tag.F4.cartan (nodeL j) k) else 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by rw [Finset.prod_empty, rootDiagUnit_one, map_one, map_one]⟩
    | insert j S hj ih =>
      obtain ⟨D, e⟩ := ih
      rw [Finset.prod_insert hj]
      by_cases hc : c j
      · obtain ⟨D', e'⟩ := hnode j
        refine ⟨D' * D, ?_⟩
        rw [map_mul, map_mul, e, e', if_pos hc, ← rootDiagUnit_mul, ← torusElt_eq_rootDiagUnit]
      · refine ⟨D, ?_⟩
        rw [e, if_neg hc, one_mul]
  exact key Finset.univ

theorem f4_three_core (hπ : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp incG1)) :
    ∀ g : adjointGroup Tag.F4 F3, g ∉ Subgroup.center (adjointGroup Tag.F4 F3) →
      ∃ k : adjointGroup Tag.F4 F3, ∃ x ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      ∃ A, ∃ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
        ((k * g * k⁻¹ : adjointGroup Tag.F4 F3) : ModGL Tag.F4 F3) = x * π (incG1 A) * y := by
  intro g hg
  have hK : Nat.card F3 = 3 := by simp [F3]
  obtain ⟨k, cm, cp, a, hcell, hsq⟩ := exists_conj_cell_sq (τ := Tag.F4) (K := F3) (Or.inl rfl) hK
    ⟨2, by decide⟩ (fun _ => rfl) eF4 invCartanRow_F4 g hg
  have ha3 : a ⟨3, by decide⟩ = 1 := a4_one a (sq_unit_eq_one _ hsq)
  have hV : (nLong F3)⁻¹ * uProd F3 cm * nLong F3 ∈ negUnipotent Tag.F4 F3 :=
    conj_mem_negUnipotent (uProd_mem_posUnipotent cm)
  have hU : uProd F3 cp ∈ posUnipotent Tag.F4 F3 := uProd_mem_posUnipotent cp
  have hk : ((k * g * k⁻¹ : adjointGroup Tag.F4 F3) : ModGL Tag.F4 F3) =
      ((nLong F3)⁻¹ * uProd F3 cm * nLong F3) * rootDiagUnit Tag.F4 a * uProd F3 cp := by
    apply Units.ext
    apply (natMat Tag.F4 F3).injective
    rw [← hcell, bigCellMat_eq_natMat]
  obtain ⟨x, hx, vl, hvl, hVx⟩ := negUnipotent_split (pathSet nodeF4A2 ∪ pathSet nodeF4A1) hV
  obtain ⟨ul, hul, y, hy, hUu⟩ := posUnipotent_split (pathSet nodeF4A2 ∪ pathSet nodeF4A1) hU
  obtain ⟨L, -, -, hL⟩ := twoHom_cover_lower pathRoots2OK_F4A hπ hvl
  obtain ⟨U', -, -, hU'⟩ := twoHom_cover_upper pathRoots2OK_F4A hπ hul
  obtain ⟨AT, hAT⟩ := torus_mem_range hπ a ha3
  refine ⟨k, x, hx, L * AT * U', y, hy, ?_⟩
  rw [hk, hVx, hUu]
  simp only [map_mul, MonoidHom.comp_apply] at hL hU' ⊢
  rw [hL, hAT, hU']
  group

end assembly

/-- The F4(3) Ore theorem for the adjoint group, modulo the black boxes
(`fpf_srcF4a`, `cover_F4a`, `real_F4a`, `exists_conj_cell_sq`). -/
theorem f4_three_ore_adj : ∀ g : adjointGroup Tag.F4 F3,
    g ∉ Subgroup.center (adjointGroup Tag.F4 F3) → g ∈ commutatorSet (adjointGroup Tag.F4 F3) := by
  obtain ⟨π, hπ, hN, hz, hL⟩ := exists_leviHom_F4a
  exact f4_three_of_core hπ hN hz hL (f4_three_core hπ)

end CFSG.LeanEval.Ore.ExcResidue.F4Three
