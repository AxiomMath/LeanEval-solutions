module

public import CFSG.LieType.Chevalley.ParabolicRadicalLevi
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalOpposite
public import CFSG.LieType.Chevalley.ParabolicRadicalsOpposite
public import CFSG.LieType.Chevalley.RankOneCentralImage
public import LeanEval.Ore.Lie.F4.GaussRank1

/-!
# Rank-one Levi and radical facts for the Gauss step
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open scoped Pointwise

variable {τ : Tag} {K : Type} [Field K]

variable (τ K) in
/-- Radical of the minimal parabolic `P_j`: all positive roots except `α_j`. -/
abbrev Rad (j : Fin τ.rank) : Subgroup (ModGL τ K) := parabolicRadical τ K {j}

theorem xUnit_mem_Rad {j k : Fin τ.rank} (h : k ≠ j) (c : K) : xUnit τ K k c ∈ Rad τ K j := by
  rw [← pinnedX_single]
  exact pinnedX_mem_rootSpan (mem_parabolicRadicalRoots_iff.2
    ⟨isRoot_single τ k, by rw [height_single]; exact one_pos, k, by simpa using h, by simp⟩) c

theorem Rad_le_pos (j : Fin τ.rank) : Rad τ K j ≤ posUnipotent τ K :=
  parabolicRadical_le_posUnipotent _

theorem mem_normalizer_Rad_of_levi {j : Fin τ.rank} {x : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K {j}) : x ∈ Subgroup.normalizer (Rad τ K j : Set (ModGL τ K)) :=
  (parabolicLevi_le_parabolicSubgroup _ |>.trans
    (parabolicSubgroup_le_normalizer_parabolicRadical _)) hx

theorem conj_mem_Rad {j : Fin τ.rank} {x q : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K {j}) (hq : q ∈ Rad τ K j) : x * q * x⁻¹ ∈ Rad τ K j :=
  (Subgroup.mem_normalizer_iff.1 (mem_normalizer_Rad_of_levi hx) q).1 hq

theorem conj_inv_mem_Rad {j : Fin τ.rank} {x q : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K {j}) (hq : q ∈ Rad τ K j) : x⁻¹ * q * x ∈ Rad τ K j := by
  have := conj_mem_Rad (inv_mem hx) hq
  simpa using this

theorem xUnit_mem_levi (j : Fin τ.rank) (c : K) : xUnit τ K j c ∈ parabolicLevi τ K {j} :=
  xUnit_mem_parabolicLevi (Set.mem_singleton j) c

theorem yUnit_mem_levi (j : Fin τ.rank) (c : K) : yUnit τ K j c ∈ parabolicLevi τ K {j} :=
  yUnit_mem_parabolicLevi (Set.mem_singleton j) c

theorem torus_mem_levi {j : Fin τ.rank} {t : ModGL τ K} (ht : t ∈ torusGroup τ K) :
    t ∈ parabolicLevi τ K {j} :=
  torusGroup_le_parabolicLevi _ ht

theorem parabolicPosRoots_sub_single (j : Fin τ.rank) :
    parabolicPosRoots τ {j} ⊆ {Pi.single j 1} := by
  rintro α ⟨⟨hα, hz⟩, -, hpos⟩
  have hα' : α = α j • (Pi.single j 1 : Fin τ.rank → ℤ) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_apply, hi, hz i (by simpa using hi)]
  have hr : IsRoot τ (α j • (Pi.single j 1 : Fin τ.rank → ℤ)) := hα' ▸ hα
  rcases (isRoot_smul_single_iff j (α j)).1 hr with h1 | h1
  · rw [hα', h1]; simp
  · exfalso
    rw [hα', h1] at hpos
    simp [height_single] at hpos

theorem posUnipotent_decomp (j : Fin τ.rank) {U : ModGL τ K} (hU : U ∈ posUnipotent τ K) :
    ∃ q ∈ Rad τ K j, ∃ b : K, U = q * xUnit τ K j b := by
  have h : U ∈ (parabolicRadical τ K {j} : Set (ModGL τ K)) *
      (parabolicLeviUnipotent τ K {j} : Set (ModGL τ K)) := by
    rw [← posUnipotent_eq_mul_parabolic]; exact hU
  obtain ⟨q, hq, v, hv, rfl⟩ := h
  have hsub := parabolicPosRoots_sub_single (τ := τ) j
  have hv' : v ∈ rootSubgroup τ K (Pi.single j 1) := by
    have : parabolicLeviUnipotent τ K {j} ≤ rootSpan τ K {Pi.single j 1} :=
      iSup₂_le fun α hα => le_iSup₂_of_le α (hsub hα) le_rfl
    have h2 : rootSpan τ K {(Pi.single j 1 : Fin τ.rank → ℤ)} = rootSubgroup τ K (Pi.single j 1) := by
      simp [rootSpan]
    exact h2 ▸ this hv
  obtain ⟨b, rfl⟩ := mem_rootSubgroup.1 hv'
  exact ⟨q, hq, b, by rw [pinnedX_single]⟩


section Opp

open CFSG.LieType.Chevalley.EvenOddRadical

variable (τ) in
/-- Chosen longest element. -/
def w0 : WeylGroup τ := (exists_longest τ).choose

variable (τ) in
def dlt : Fin τ.rank → Fin τ.rank := (exists_longest τ).choose_spec.choose

theorem dlt_inj : Function.Injective (dlt τ) :=
  (exists_longest τ).choose_spec.choose_spec.1

theorem w0_smul_single (i : Fin τ.rank) :
    w0 τ • (Pi.single i 1 : Fin τ.rank → ℤ) = -Pi.single (dlt τ i) 1 :=
  (exists_longest τ).choose_spec.choose_spec.2.1 i

theorem w0_mul_self : w0 τ * w0 τ = 1 :=
  (exists_longest τ).choose_spec.choose_spec.2.2.1

theorem w0_rev : ReversesSigns (w0 τ) :=
  (exists_longest τ).choose_spec.choose_spec.2.2.2

theorem w0_smul_single_dlt (i : Fin τ.rank) :
    w0 τ • (Pi.single (dlt τ i) 1 : Fin τ.rank → ℤ) = -Pi.single i 1 := by
  have h1 := w0_smul_single (τ := τ) i
  have h2 : w0 τ • (w0 τ • (Pi.single i 1 : Fin τ.rank → ℤ)) = Pi.single i 1 := by
    rw [smul_smul, w0_mul_self, one_smul]
  rw [h1, smul_neg] at h2
  have := congrArg Neg.neg h2
  simpa using this

variable (τ K) in
@[expose] def n0 : ModGL τ K := canonicalRep (coxeterSystem τ) K (w0 τ)

variable (τ K) in
theorem n0_eq : n0 τ K = canonicalRep (coxeterSystem τ) K (w0 τ) := by unfold n0; rfl

variable (τ K) in
/-- Radical of the opposite minimal parabolic `P_j^-`: negative roots except `-α_j`. -/
@[expose] def NegRad (j : Fin τ.rank) : Subgroup (ModGL τ K) :=
  (Rad τ K (dlt τ j)).map (MulAut.conj (n0 τ K)⁻¹).toMonoidHom

theorem NegRad_le_opp (j : Fin τ.rank) : NegRad τ K j ≤ oppRadical τ K {j} := by
  have h := map_conj_longest_parabolicRadical_le (K := K) (dlt_inj (τ := τ))
    (fun i => w0_smul_single i) w0_mul_self w0_rev {j}
  rw [Set.image_singleton] at h
  exact h

theorem NegRad_le_neg (j : Fin τ.rank) : NegRad τ K j ≤ negUnipotent τ K := by
  have h := map_conj_longest_parabolicRadical_le (K := K) (dlt_inj (τ := τ))
    (fun i => w0_smul_single i) w0_mul_self w0_rev {j}
  rw [Set.image_singleton] at h
  exact h.trans (oppRadical_le_negUnipotent _)

theorem mem_normalizer_NegRad_of_levi {j : Fin τ.rank} {x : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K {j}) : x ∈ Subgroup.normalizer (NegRad τ K j : Set (ModGL τ K)) := by
  have h := parabolicLevi_le_normalizer_opposite (k := K) (w₀ := w0 τ) (δ := dlt τ)
    (fun i => w0_smul_single i) {j} hx
  rw [Set.image_singleton] at h
  exact h

theorem conj_mem_NegRad {j : Fin τ.rank} {x q : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K {j}) (hq : q ∈ NegRad τ K j) : x * q * x⁻¹ ∈ NegRad τ K j :=
  (Subgroup.mem_normalizer_iff.1 (mem_normalizer_NegRad_of_levi hx) q).1 hq

theorem conj_inv_mem_NegRad {j : Fin τ.rank} {x q : ModGL τ K}
    (hx : x ∈ parabolicLevi τ K {j}) (hq : q ∈ NegRad τ K j) : x⁻¹ * q * x ∈ NegRad τ K j := by
  have := conj_mem_NegRad (inv_mem hx) hq
  simpa using this

theorem n0_conj_neg_mem_pos {W : ModGL τ K} (hW : W ∈ negUnipotent τ K) :
    n0 τ K * W * (n0 τ K)⁻¹ ∈ posUnipotent τ K := by
  have h := (canonical_weyl_root_transport τ K).1 (w0 τ) {α | IsRoot τ α ∧ height α < 0}
    fun α hα => hα.1
  have hmem : (MulAut.conj (n0 τ K)).toMonoidHom W ∈
      (rootSpan τ K {α | IsRoot τ α ∧ height α < 0}).map (MulAut.conj (n0 τ K)).toMonoidHom :=
    Subgroup.mem_map_of_mem _ hW
  rw [n0, h] at hmem
  refine rootSpan_le_posUnipotent ?_ hmem
  rintro _ ⟨α, ⟨hα, hneg⟩, rfl⟩
  exact ⟨IsRoot.smul hα _, w0_rev.height_smul_pos hα hneg⟩

theorem n0_inv_conj_xUnit (j : Fin τ.rank) (b : K) :
    ∃ c : K, (n0 τ K)⁻¹ * xUnit τ K (dlt τ j) b * n0 τ K = yUnit τ K j c := by
  have h := (canonical_weyl_root_transport τ K).2.1 (w0 τ) (-Pi.single j 1) (isRoot_neg_single τ j)
  rw [smul_neg, w0_smul_single] at h
  rw [neg_neg] at h
  have hx : xUnit τ K (dlt τ j) b ∈ (rootSubgroup τ K (-Pi.single j 1)).map
      (MulAut.conj (canonicalRep (coxeterSystem τ) K (w0 τ))).toMonoidHom := by
    rw [h, ← pinnedX_single]
    exact Subgroup.subset_closure ⟨b, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨c, rfl⟩ := mem_rootSubgroup.1 hy
  refine ⟨c, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, pinnedX_neg_single] at hyx
  rw [← hyx, n0]
  group

theorem negUnipotent_decomp (j : Fin τ.rank) {V : ModGL τ K} (hV : V ∈ negUnipotent τ K) :
    ∃ c : K, ∃ n ∈ NegRad τ K j, V = yUnit τ K j c * n := by
  obtain ⟨q, hq, b, hP⟩ := posUnipotent_decomp (dlt τ j) (n0_conj_neg_mem_pos (inv_mem hV))
  obtain ⟨c, hc⟩ := n0_inv_conj_xUnit (K := K) j b
  have hV' : V⁻¹ = ((n0 τ K)⁻¹ * q * n0 τ K) * yUnit τ K j c := by
    rw [← hc]
    have : V⁻¹ = (n0 τ K)⁻¹ * (n0 τ K * V⁻¹ * (n0 τ K)⁻¹) * n0 τ K := by group
    rw [this, hP]
    group
  have hn : (n0 τ K)⁻¹ * q * n0 τ K ∈ NegRad τ K j :=
    ⟨q, hq, by simp [n0, MulAut.conj_apply]⟩
  refine ⟨-c, ((n0 τ K)⁻¹ * q * n0 τ K)⁻¹, inv_mem hn, ?_⟩
  rw [yUnit_neg]
  have := congrArg (·⁻¹) hV'
  simpa using this

end Opp

end CFSG.LeanEval.Ore.Chev
