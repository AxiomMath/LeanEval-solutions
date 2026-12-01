module

public import LeanEval.Ore.Lie.ExcResidue.AdMatrix
public import LeanEval.Ore.Lie.ExcResidue.PinnedELin
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfEquiv
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGen

/-!
# Matrix of conjugation by a product of `pinnedX` on a graded layer (exceptional residue, T-act)

Over a field of characteristic 2, simply-laced `τ`: for a layer `lay` of roots (all of positive
`J`-level) and Levi roots `δ₁, …, δ_r`, conjugation by `∏ pinnedX δ_i 1` acts on the basis
`pinnedE α` (`α ∈ lay`) by the product of the matrices `1 + shift δ_i` over `𝔽_2`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag}

/-- `1 + shift_δ` on the layer `L`, over `𝔽_2`. -/
@[expose] def layMat (τ : Tag) (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) :
    Matrix (Fin L.length) (Fin L.length) (ZMod 2) :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if L.get i = δ + L.get j then 1 else 0)

/-- Product matrix of a word of Levi roots. -/
@[expose] def layProd (τ : Tag) (L : List (Fin τ.rank → ℤ)) (ds : List (Fin τ.rank → ℤ)) :
    Matrix (Fin L.length) (Fin L.length) (ZMod 2) := (ds.map (layMat τ L)).prod

/-- The group element `∏ pinnedX δ 1`. -/
@[expose] def pinnedWord (τ : Tag) (K : Type) [Field K] (ds : List (Fin τ.rank → ℤ)) : ModGL τ K :=
  (ds.map fun δ => pinnedX τ K δ 1).prod

variable {K : Type} [Field K]

section

variable [CharP K 2]

/-- Conjugation by a unit as a linear map on `End`. -/
@[expose] def conjLin (c : ModGL τ K) : Module.End K (RootModule τ K) →ₗ[K] Module.End K (RootModule τ K) :=
  (LinearMap.mulLeft K (c : Module.End K (RootModule τ K))).comp
    (LinearMap.mulRight K (((c⁻¹ : ModGL τ K)) : Module.End K (RootModule τ K)))

theorem conjLin_apply (c : ModGL τ K) (A : Module.End K (RootModule τ K)) :
    conjLin c A = (c : Module.End K (RootModule τ K)) * A *
      (((c⁻¹ : ModGL τ K)) : Module.End K (RootModule τ K)) := rfl

theorem conjLin_mul (c d : ModGL τ K) (A : Module.End K (RootModule τ K)) :
    conjLin (c * d) A = conjLin c (conjLin d A) := by
  simp only [conjLin_apply, mul_inv_rev, Units.val_mul, mul_assoc]

/-- cast of a matrix over `𝔽_2` into a field of characteristic 2. -/
@[expose] def castM {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) K :=
  M.map (ZMod.castHom (dvd_refl 2) K)

theorem castM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    castM (K := K) (A * B) = castM (K := K) A * castM (K := K) B := by
  simp only [castM]
  exact Matrix.map_mul (f := ZMod.castHom (dvd_refl 2) K)


theorem castM_one {n : ℕ} : castM (K := K) (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
  simp only [castM]
  exact Matrix.map_one (ZMod.castHom (dvd_refl 2) K) (map_zero _) (map_one _)

theorem castM_sub_one {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    castM (K := K) (M - 1) = castM (K := K) M - 1 := by
  have h1 := castM_one (K := K) (n := n)
  simp only [castM] at h1 ⊢
  rw [Matrix.map_sub (ZMod.castHom (dvd_refl 2) K) (map_sub _) M 1, h1]

/-- Selecting the layer element equal to `t`. -/
theorem sum_layer_ite (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (t : Fin τ.rank → ℤ) :
    ∑ i : Fin L.length, (if L.get i = t then (1 : K) else 0) • pinnedE τ K (L.get i) =
      if t ∈ L then pinnedE τ K t else 0 := by
  classical
  by_cases ht : t ∈ L
  · obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.1 ht
    rw [if_pos ht, Finset.sum_eq_single i₀]
    · rw [if_pos hi₀, one_smul, hi₀]
    · intro i _ hi
      have : L.get i ≠ t := fun e => hi (hnd.get_inj_iff.1 (e.trans hi₀.symm))
      rw [if_neg this, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg ht]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : L.get i ≠ t := fun e => ht (e ▸ List.get_mem _ _)
    rw [if_neg this, zero_smul]

/-- One factor. -/
theorem conj_pinned_one (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (J : Set (Fin τ.rank))
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hroot : ∀ α ∈ L, IsRoot τ α)
    (hdeg : ∀ α ∈ L, 1 ≤ parabolicDegree τ J α ∨ parabolicDegree τ J α ≤ -1) {δ : Fin τ.rank → ℤ} (hδ : IsRoot τ δ)
    (hδ0 : parabolicDegree τ J δ = 0) (hcl : ∀ α ∈ L, (IsRoot τ (δ + α) ↔ δ + α ∈ L))
    (Mk : Matrix (Fin L.length) (Fin L.length) K) (hMk : Mk = castM (layMat τ L δ))
    (j : Fin L.length) :
    conjLin (pinnedX τ K δ 1) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, Mk i j • pinnedE τ K (L.get i) := by
  classical
  have hj := List.get_mem L j
  rw [conjLin_apply]
  have hdα : parabolicDegree τ J (L.get j) ≠ 0 := by
    rcases hdeg _ hj with h | h <;> omega
  have h1 : (pinnedX τ K δ 1 : Module.End K (RootModule τ K)) * pinnedE τ K (L.get j) *
        (((pinnedX τ K δ 1)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K (L.get j) + (if IsRoot τ (δ + L.get j) then
        (((commConst τ δ (L.get j) (1, 1) : ℤ) : K) * 1) • pinnedE τ K (δ + L.get j) else 0) := by
    rcases hdeg _ hj with h | h
    · exact ad_pinnedX_pinnedE (K := K) hτ J hδ (hroot _ hj) hδ0 h 1
    · exact ad_pinnedX_pinnedE_neg (K := K) hτ J hδ (hroot _ hj) hδ0 h 1
  rw [h1]
  have hent : ∀ i, Mk i j = (if i = j then (1 : K) else 0) +
      (if L.get i = δ + L.get j then (1 : K) else 0) := by
    intro i
    rw [hMk]
    simp only [castM, layMat, Matrix.map_apply, Matrix.of_apply, map_add]
    by_cases h : i = j <;> by_cases h' : L.get i = δ + L.get j <;> simp [h, h']
  simp only [hent, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ j (fun i => pinnedE τ K (L.get i)), if_pos (Finset.mem_univ _)]
  have h2 := sum_layer_ite (K := K) (τ := τ) L hnd (δ + L.get j)
  simp only [ite_smul, one_smul, zero_smul] at h2
  rw [h2]
  by_cases hr : IsRoot τ (δ + L.get j)
  · have hm : δ + L.get j ∈ L := (hcl _ hj).1 hr
    have hcc : (((commConst τ δ (L.get j) (1, 1) : ℤ) : K)) = 1 := by
      have hne : δ ≠ L.get j := by
        intro e
        rw [← e, hδ0] at hdα
        exact hdα rfl
      have hne' : δ ≠ -L.get j := by
        intro e
        have h3 := parabolicDegree_add J δ (L.get j)
        rw [e, neg_add_cancel] at h3
        have h0 : parabolicDegree τ J (0 : Fin τ.rank → ℤ) = 0 := by
          simp [parabolicDegree]
        have hδ0' := hδ0
        rw [e] at hδ0'
        rw [h0, hδ0'] at h3
        omega
      have hu := (simply_laced_root_commutator_unit.{0} τ hτ hδ (hroot _ hj) hne hne').1
      rcases (hu hr).1 with h | h <;> rw [h]
      · simp
      · simp [CharTwo.neg_eq]
    rw [if_pos hr, if_pos hm, hcc, one_mul, one_smul]
  · have hm : δ + L.get j ∉ L := fun h => hr ((hcl _ hj).2 h)
    rw [if_neg hr, if_neg hm]

theorem conj_word (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (J : Set (Fin τ.rank))
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hroot : ∀ α ∈ L, IsRoot τ α)
    (hdeg : ∀ α ∈ L, 1 ≤ parabolicDegree τ J α ∨ parabolicDegree τ J α ≤ -1) (ds : List (Fin τ.rank → ℤ))
    (hds : ∀ δ ∈ ds, IsRoot τ δ ∧ parabolicDegree τ J δ = 0 ∧
      ∀ α ∈ L, (IsRoot τ (δ + α) ↔ δ + α ∈ L))
    (Mk : Matrix (Fin L.length) (Fin L.length) K) (hMk : Mk = castM (layProd τ L ds))
    (j : Fin L.length) :
    conjLin (pinnedWord τ K ds) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, Mk i j • pinnedE τ K (L.get i) := by
  classical
  induction ds generalizing Mk with
  | nil =>
    have h1 : pinnedWord τ K [] = 1 := by simp [pinnedWord]
    have h2 : Mk = 1 := by rw [hMk]; simp only [layProd, List.map_nil, List.prod_nil]; exact castM_one
    rw [h1, h2, conjLin_apply]
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  | cons δ ds ih =>
    have hδ := hds δ (List.mem_cons_self ..)
    have hrest : ∀ δ' ∈ ds, IsRoot τ δ' ∧ parabolicDegree τ J δ' = 0 ∧
        ∀ α ∈ L, (IsRoot τ (δ' + α) ↔ δ' + α ∈ L) := fun δ' h => hds δ' (List.mem_cons_of_mem _ h)
    have hw : pinnedWord τ K (δ :: ds) = pinnedX τ K δ 1 * pinnedWord τ K ds := by
      simp [pinnedWord]
    set Md : Matrix (Fin L.length) (Fin L.length) K := castM (layMat τ L δ) with hMd
    set Mr : Matrix (Fin L.length) (Fin L.length) K := castM (layProd τ L ds) with hMr
    have hMk' : Mk = Md * Mr := by
      rw [hMk, hMd, hMr, ← castM_mul]
      simp [layProd, List.map_cons, List.prod_cons]
    rw [hw, conjLin_mul, ih hrest Mr hMr, map_sum]
    have hstep : ∀ i : Fin L.length, conjLin (pinnedX τ K δ 1) (Mr i j • pinnedE τ K (L.get i)) =
        ∑ k : Fin L.length, (Md k i * Mr i j) • pinnedE τ K (L.get k) := by
      intro i
      rw [map_smul, conj_pinned_one hτ J L hnd hroot hdeg hδ.1 hδ.2.1 hδ.2.2 Md hMd i,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm, hMk']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]

/-- **Criterion.** If the layer `L` is exactly the set of roots of level `d`, and `P - 1` has a
left inverse over `𝔽_2`, then no non-zero element of `adGraded d` commutes with the word. -/
theorem hgrW_of_layer (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (J : Set (Fin τ.rank))
    (d : ℤ) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ α, (IsRoot τ α ∧ parabolicDegree τ J α = d) ↔ α ∈ L) (hd : 1 ≤ d ∨ d ≤ -1)
    (ds : List (Fin τ.rank → ℤ))
    (hds : ∀ δ ∈ ds, IsRoot τ δ ∧ parabolicDegree τ J δ = 0 ∧
      ∀ α ∈ L, (IsRoot τ (δ + α) ↔ δ + α ∈ L))
    (Lft : Matrix (Fin L.length) (Fin L.length) (ZMod 2))
    (hLft : Lft * (layProd τ L ds - 1) = 1) :
    ∀ A ∈ adGraded τ K J d,
      (pinnedWord τ K ds : Module.End K (RootModule τ K)) * A =
        A * (pinnedWord τ K ds : Module.End K (RootModule τ K)) → A = 0 := by
  classical
  have hroot : ∀ α ∈ L, IsRoot τ α := fun α h => ((hLay α).2 h).1
  have hdeg : ∀ α ∈ L, 1 ≤ parabolicDegree τ J α ∨ parabolicDegree τ J α ≤ -1 := fun α h => by
    rw [((hLay α).2 h).2]; exact hd
  have hinj : Function.Injective L.get := fun a b h => hnd.get_inj_iff.1 h
  have hE := pinnedE_linearIndependent (τ := τ) (K := K) L.get hinj (fun i => hroot _ (List.get_mem _ _))
  have hspan : adGraded τ K J d = Submodule.span K (Set.range fun i : Fin L.length =>
      pinnedE τ K (L.get i)) := by
    unfold adGraded
    congr 1
    ext A
    constructor
    · rintro ⟨α, hα, hdα, rfl⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((hLay α).1 ⟨hα, hdα⟩)
      exact ⟨i, by show pinnedE τ K (L.get i) = _; rw [hi]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨L.get i, ((hLay _).2 (List.get_mem _ _)).1, ((hLay _).2 (List.get_mem _ _)).2, rfl⟩
  intro A hA hcomm
  rw [hspan] at hA
  have hfix : conjLin (pinnedWord τ K ds) A = A := by
    rw [conjLin_apply, hcomm, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hM : castM (K := K) (layProd τ L ds) = castM (layProd τ L ds) := rfl
  refine fixed_eq_zero_of_leftInverse (fun i : Fin L.length => pinnedE τ K (L.get i)) hE
    (conjLin (pinnedWord τ K ds)) (castM (layProd τ L ds)) (castM Lft) ?_ ?_ A hA hfix
  · intro j
    exact conj_word hτ J L hnd hroot hdeg ds hds _ rfl j
  · have := congrArg (castM (K := K)) hLft
    rw [castM_mul, castM_one] at this
    rw [castM_sub_one] at this
    exact this

end

end CFSG.LeanEval.Ore.ExcResidue
