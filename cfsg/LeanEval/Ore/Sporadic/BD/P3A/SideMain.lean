module

public import LeanEval.Ore.Sporadic.BD.P3A.Side
public import LeanEval.Ore.Sporadic.BD.P3A.Struct

/-!
# P3A: `P3AOuterR z` from `P3ABSide z`
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven CFSG.Monster.GMS

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

theorem wordProd_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x y : G)
    (u : List (ℕ × Bool)) : e (wordProd (img2 x y) u) = wordProd (img2 (e x) (e y)) u := by
  have h := map_wordProd e.toMonoidHom (img2 x y) u
  have h2 : (fun j => e.toMonoidHom (img2 x y j)) = img2 (e x) (e y) := img2_map e x y
  rw [h2] at h
  exact h

theorem conj_transport {G H : Type*} [Group G] [Group H] (e : G ≃* H) (C bB X Y : G)
    (u : List (ℕ × Bool)) (h : X * Y * X⁻¹ = wordProd (img2 C bB) u) :
    e X * e Y * (e X)⁻¹ = wordProd (img2 (e C) (e bB)) u := by
  rw [← wordProd_map, ← h]; simp

theorem comm_transport {G H : Type*} [Group G] [Group H] (e : G ≃* H) {x y : G}
    (h : x * y = y * x) : e x * e y = e y * e x := by
  rw [← map_mul, ← map_mul, h]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem P3AOuterR_of_side (z : NativeSporadic.B) (h : P3ABSide z) : P3AOuterR z := by
  obtain ⟨s0, τ, C, D, hs3, hs1, hτ2, hτconj, hinv, hcm, hrel, hC1, hCa, hCb, hDa, hDb, hwit,
    ⟨y, hy⟩⟩ := h
  have hs : orderOf s0 = 3 := orderOf_eq_prime hs3 hs1
  have hτ : BabyInv 0 τ := babyInv_zero_of_conj_alphaB hτconj
  obtain ⟨v, w, hw, hvw, hwτ⟩ := exists_pair_inv hs hτ hinv
  -- membership in Q
  have hQ : ∀ X : NativeSporadic.B, X * s0 = s0 * X → X * τ = τ * X →
      babyToShat X ∈ vStab v ⊓ vStab w := by
    intro X h1 h2
    have c1 : babyToShat X * babyToShat s0 = babyToShat s0 * babyToShat X := by
      with_reducible_and_instances exact comm_transport babyToShat h1
    have c2 : babyToShat X * babyToShat τ = babyToShat τ * babyToShat X := by
      with_reducible_and_instances exact comm_transport babyToShat h2
    rw [← hwτ] at c2
    refine mem_Q_of_commute ?_ c2
    -- `clabelS v = babyToShat s0 * (clabelS w)⁻¹`
    have hv : clabelS v = babyToShat s0 * (clabelS w)⁻¹ := by
      rw [hvw]; group
    rw [hv]
    have := (Commute.mul_right (show Commute (babyToShat X) (babyToShat s0) from c1)
      (Commute.inv_right (show Commute (babyToShat X) (clabelS w) from c2)))
    exact this.eq
  have hQC := hQ C (hcm C (by simp)).1 (hcm C (by simp)).2
  have hQD := hQ D (hcm D (by simp)).1 (hcm D (by simp)).2
  have hQB := hQ _ (hcm (wordProd (img2 C D) Bw) (by simp)).1 (hcm (wordProd (img2 C D) Bw) (by simp)).2
  have hrS : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters,
      wordProd (img2 (babyToShat C) (babyToShat (wordProd (img2 C D) Bw))) r = 1 := by
    intro r hr
    have := hrel r hr
    have e1 : babyToShat (wordProd (img2 C (wordProd (img2 C D) Bw)) r) =
        wordProd (img2 (babyToShat C) (babyToShat (wordProd (img2 C D) Bw))) r := by
      with_reducible_and_instances exact wordProd_map babyToShat C _ r
    rw [← e1, this]; simp
  have hA1 : babyToShat C ≠ 1 := by
    intro h1; apply hC1
    exact babyToShat.injective (by rw [h1]; simp)
  have hCa' : babyToShat C * babyToShat C * (babyToShat C)⁻¹ =
      wordProd (img2 (babyToShat C) (babyToShat (wordProd (img2 C D) Bw))) [(0, true)] := by
    with_reducible_and_instances exact conj_transport babyToShat C _ C C _ hCa
  have hCb' : babyToShat C * babyToShat (wordProd (img2 C D) Bw) * (babyToShat C)⁻¹ =
      wordProd (img2 (babyToShat C) (babyToShat (wordProd (img2 C D) Bw)))
        [(0, true), (1, true), (0, true)] := by
    with_reducible_and_instances exact conj_transport babyToShat C _ C _ _ hCb
  have hDa' : babyToShat D * babyToShat C * (babyToShat D)⁻¹ =
      wordProd (img2 (babyToShat C) (babyToShat (wordProd (img2 C D) Bw))) u3w := by
    with_reducible_and_instances exact conj_transport babyToShat C _ D C _ hDa
  have hDb' : babyToShat D * babyToShat (wordProd (img2 C D) Bw) * (babyToShat D)⁻¹ =
      wordProd (img2 (babyToShat C) (babyToShat (wordProd (img2 C D) Bw))) u4w := by
    with_reducible_and_instances exact conj_transport babyToShat C _ D _ _ hDb
  have hcomm' : ∀ i : Fin 18, clabelS v * clabelS w *
      wordProd (img2 (babyToShat C) (babyToShat D)) (treeWs.getD (i.castSucc : Fin 19) []) ∈
      commutatorSet Shat := by
    intro i
    obtain ⟨a, w', haw⟩ := hwit i
    have hq : treeQ C D (treeSpecs.getD (i.castSucc : Fin 19) dTree) =
        wordProd (img2 C D) (treeWs.getD (i.castSucc : Fin 19) []) := by
      rw [treeWs_expand, wordProd_expandTree]
    rw [hq] at haw
    have e1 : babyToShat (wordProd (img2 C D) (treeWs.getD (i.castSucc : Fin 19) [])) =
        wordProd (img2 (babyToShat C) (babyToShat D)) (treeWs.getD (i.castSucc : Fin 19) []) := by
      with_reducible_and_instances exact wordProd_map babyToShat C D _
    have e2 : babyToShat s0 *
        babyToShat (wordProd (img2 C D) (treeWs.getD (i.castSucc : Fin 19) [])) =
        babyToShat (s0 * wordProd (img2 C D) (treeWs.getD (i.castSucc : Fin 19) [])) := by
      with_reducible_and_instances exact (map_mul babyToShat _ _).symm
    rw [← e1, ← hvw, e2, ← haw]
    refine mem_commutatorSet_iff.2 ⟨babyToShat a, babyToShat w', ?_⟩
    with_reducible_and_instances exact (map_commutatorElement babyToShat a w').symm
  have h16' : IsConj (babyToShat.symm
      (wordProd (img2 (babyToShat C) (babyToShat D)) (treeWs.getD (Fin.last 18 : Fin 19) []) ^ 8)) z := by
    have e1 : babyToShat (wordProd (img2 C D) (treeWs.getD (Fin.last 18 : Fin 19) [])) =
        wordProd (img2 (babyToShat C) (babyToShat D)) (treeWs.getD (Fin.last 18 : Fin 19) []) := by
      with_reducible_and_instances exact wordProd_map babyToShat C D _
    rw [← e1]
    have e2 : babyToShat.symm (babyToShat (wordProd (img2 C D) (treeWs.getD (Fin.last 18 : Fin 19) [])) ^ 8) =
        wordProd (img2 C D) (treeWs.getD (Fin.last 18 : Fin 19) []) ^ 8 := by
      with_reducible_and_instances rw [← map_pow]; exact MulEquiv.symm_apply_apply _ _
    rw [e2]
    have hq : treeQ C D (treeSpecs.getD (Fin.last 18 : Fin 19) dTree) =
        wordProd (img2 C D) (treeWs.getD (Fin.last 18 : Fin 19) []) := by
      rw [treeWs_expand, wordProd_expandTree]
    rw [hq] at hy
    exact isConj_iff.2 ⟨y, hy⟩
  have hB := hB_of_data hw z (babyToShat C) (babyToShat (wordProd (img2 C D) Bw)) hQC hQB hrS hA1
    aP bP aP_mem bP_mem rels_perm aP_ne_one (babyToShat C) (babyToShat D) hQC hQD aP dP aP_mem dP_mem
    [(0, true)] [(0, true), (1, true), (0, true)] u3w u4w (by simp) (by simp)
    letters_lt.1 letters_lt.2.1 hCa' hCb' hDa' hDb' conj_Ca conj_Cb conj_Da conj_Db
    (fun i => treeWs.getD i []) witR (fun i => wit_perm i) hcomm' h16'
  exact P3AOuterR_of_exists z hw hB

end CFSG.HardMathSupport.Dickson.I271
