module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.abelian.Perturb
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN

/-! # Assembling the abelian case of KT* -/

public section

namespace NikolovSegal.KeyThm.Abelian

universe u

open NikolovSegal.KeyThm
open scoped IsMulCommutative

variable {G : Type u} [Group G]

theorem case_abelian_core (d D L : ℕ) (hL : 2 * d + 1 ≤ L) [Finite G] (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (H N Z : Subgroup G) [H.Normal]
    (hNH : N ≤ H) (hN : IsQMN N) (hZ : IsZOf N Z)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hNN : ⁅N, N⁆ = ⊥)
    (h : G) (t : KTDatum G D L) (htH : t.InH H) (htg : t.GenMod N) (htv : t.val⁻¹ * h ∈ N) :
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod ⊥ ∧ s.val = h := by
  haveI : N.Normal := hN.1
  haveI : Z.Normal := hZ.1
  haveI : IsMulCommutative N := ⟨⟨fun a b => by
    have h1 := Subgroup.commutator_mem_commutator a.2 b.2
    rw [hNN, Subgroup.mem_bot] at h1
    exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1 h1)⟩⟩
  have hN1 : ⁅N, (⊤ : Subgroup G)⁆ = N := hN.2.1
  have hZΦ : Z ≤ frattini G := hZ.le_frattini hN
  have hZne : Z ≠ N := hZ.2.1.ne
  have hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N := by
    intro M hM hZM hMN
    by_cases hlt : M < N
    · exact Or.inl (le_antisymm (hZ.2.2 M hM hlt) hZM)
    · exact Or.inr (eq_of_le_of_not_lt hMN hlt)
  have hgen := exists_gen_of_le (show d ≤ L by omega) g hg
  -- step 1: lift all the `z`'s by Gaschütz
  have hb' : ∀ i : Fin 3, ∃ b : Fin L → N,
      Subgroup.closure (Set.range (dirElt (t.u i) (fun j => t.z i j * (b j : G)))) = ⊤ :=
    fun i => solve_z N hgen (t.u i) (t.z i) (htg i)
  choose b hb using hb'
  let z1 : Fin 3 → Fin L → G := fun i j => t.z i j * (b i j : G)
  let t1 : KTDatum G D L := ⟨t.x, t.x', t.u, z1⟩
  have ht1v : t1.val⁻¹ * h ∈ N := by
    have hmap : t1.map (QuotientGroup.mk' N) = t.map (QuotientGroup.mk' N) := by
      simp only [KTDatum.map, t1]
      congr 1
      funext i j
      simp [z1, (QuotientGroup.eq_one_iff (b i j : G)).2 (b i j).2]
    have h1 : QuotientGroup.mk' N t1.val = QuotientGroup.mk' N t.val := by
      rw [KTDatum.val_map, KTDatum.val_map, hmap]
    have h2 : t1.val⁻¹ * t.val ∈ N := QuotientGroup.eq.1 h1
    have := N.mul_mem h2 htv
    simpa [mul_assoc] using this
  -- step 2: solve the main tuple 0
  set E : G := prodFin fun i => pcomm (t.x i) (t.x' i) with hE
  set P0 : G := mainProd (t.u 0) (z1 0) with hP0
  set P12 : G := mainProd (t.u 1) (z1 1) * mainProd (t.u 2) (z1 2) with hP12
  have hmem : P0⁻¹ * (E⁻¹ * h * P12⁻¹) ∈ N := by
    have h1 := Subgroup.Normal.conj_mem inferInstance _ ht1v P12
    have e : t1.val = E * (P0 * P12) := by rw [val_eq]
    convert h1 using 1
    rw [e]
    group
  have hy0 : Subgroup.closure (Set.range (dirElt (t.u 0) (z1 0))) ⊔ N = ⊤ := by
    rw [show Subgroup.closure (Set.range (dirElt (t.u 0) (z1 0))) = ⊤ from hb 0, top_sup_eq]
  obtain ⟨ā, b0, hval, hclos⟩ := solve_tuple N (show 2 * d < L by omega) g hg Z hZ.2.1.le hZΦ hZne
    hmin hZc hN1 (t.u 0) (z1 0) hy0 ⟨_, hmem⟩
  let u0' : Fin L → G := fun j => aOf N (t.u 0) (fun j => z1 0 j * (b0 j : G)) ā j * t.u 0 j
  let z0' : Fin L → G := fun j => z1 0 j * (b0 j : G)
  let s : KTDatum G D L := ⟨t.x, t.x', Function.update t.u 0 u0', Function.update z1 0 z0'⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · refine ⟨htH.1, htH.2.1, fun i j => ?_⟩
    by_cases hi : i = 0
    · subst hi
      simp only [s, Function.update_self, u0']
      exact H.mul_mem (hNH (aOf_mem N _ _ _ _)) (htH.2.2 0 j)
    · simp only [s, Function.update_of_ne hi]
      exact htH.2.2 i j
  · intro i
    rw [sup_bot_eq]
    by_cases hi : i = 0
    · subst hi
      simpa [s, u0', z0'] using hclos
    · simp only [s, Function.update_of_ne hi]
      exact hb i
  · rw [val_eq]
    have e0 : mainProd (s.u 0) (s.z 0) = E⁻¹ * h * P12⁻¹ := by
      simp only [s, Function.update_self]
      have h2 : mainProd u0' z0' = P0 * (P0⁻¹ * (E⁻¹ * h * P12⁻¹)) := hval
      rw [h2]; group
    have e1 : mainProd (s.u 1) (s.z 1) = mainProd (t.u 1) (z1 1) := by
      simp [s, Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
    have e2 : mainProd (s.u 2) (s.z 2) = mainProd (t.u 2) (z1 2) := by
      simp [s, Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    rw [e0, e1, e2]
    simp only [s, ← hE]
    rw [← hP12] at *
    group

end NikolovSegal.KeyThm.Abelian
