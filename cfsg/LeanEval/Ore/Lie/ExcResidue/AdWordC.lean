module

public import LeanEval.Ore.Lie.ExcResidue.AdWord

/-!
# `AdWord` with scalar coefficients and a twisted eigenvalue (E8(4), T-act over `𝔽₄`)

For `K` of characteristic 2 and simply-laced `τ`, conjugation by `∏ pinnedX δ_i c_i` acts on the
layer basis `pinnedE α` by `∏ (1 + c_i shift_{δ_i})`; if `P - μ` has a left inverse then no non-zero
`A ∈ adGraded d` has `w A = μ A w`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcSmall.Fpf

variable {τ : Tag}

/-- `1 + c · shift_δ` on the layer `L`. -/
@[expose] def layMatK (τ : Tag) (K : Type) [Field K] (L : List (Fin τ.rank → ℤ))
    (δ : Fin τ.rank → ℤ) (c : K) : Matrix (Fin L.length) (Fin L.length) K :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (if L.get i = δ + L.get j then c else 0)

/-- Product matrix of a word of Levi roots with coefficients. -/
@[expose] def layProdK (τ : Tag) (K : Type) [Field K] (L : List (Fin τ.rank → ℤ))
    (ds : List ((Fin τ.rank → ℤ) × K)) : Matrix (Fin L.length) (Fin L.length) K :=
  (ds.map fun p => layMatK τ K L p.1 p.2).prod

/-- The group element `∏ pinnedX δ c`. -/
@[expose] def pinnedWordC (τ : Tag) (K : Type) [Field K] (ds : List ((Fin τ.rank → ℤ) × K)) :
    ModGL τ K := (ds.map fun p => pinnedX τ K p.1 p.2).prod

variable {K : Type} [Field K] [CharP K 2]

/-- One factor. -/
theorem conj_pinned_oneC (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hroot : ∀ α ∈ L, IsRoot τ α)
    (hdeg : ∀ α ∈ L, 1 ≤ ρ α) {δ : Fin τ.rank → ℤ} (hδ : IsRoot τ δ)
    (hδ0 : ρ δ = 0) (hcl : ∀ α ∈ L, (IsRoot τ (δ + α) ↔ δ + α ∈ L))
    (c : K) (j : Fin L.length) :
    conjLin (pinnedX τ K δ c) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, layMatK τ K L δ c i j • pinnedE τ K (L.get i) := by
  classical
  have hj := List.get_mem L j
  rw [conjLin_apply]
  have h1 := ad_pinnedX_pinnedE_rho (K := K) hτ ρ hρ hδ (hroot _ hj) hδ0 (hdeg _ hj) c
  rw [h1]
  have hent : ∀ i, layMatK τ K L δ c i j = (if i = j then (1 : K) else 0) +
      c * (if L.get i = δ + L.get j then (1 : K) else 0) := by
    intro i
    simp only [layMatK, Matrix.of_apply]
    by_cases h : L.get i = δ + L.get j <;> simp [h]
  simp only [hent, add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, mul_smul]
  rw [Finset.sum_ite_eq' Finset.univ j (fun i => pinnedE τ K (L.get i)), if_pos (Finset.mem_univ _)]
  rw [← Finset.smul_sum]
  have h2 := sum_layer_ite (K := K) (τ := τ) L hnd (δ + L.get j)
  simp only [ite_smul, one_smul, zero_smul] at h2
  rw [h2]
  by_cases hr : IsRoot τ (δ + L.get j)
  · have hm : δ + L.get j ∈ L := (hcl _ hj).1 hr
    have hcc : (((commConst τ δ (L.get j) (1, 1) : ℤ) : K)) = 1 := by
      have hne : δ ≠ L.get j := by
        intro e
        have := hdeg _ hj
        rw [← e, hδ0] at this
        omega
      have hne' : δ ≠ -L.get j := by
        intro e
        have := hdeg _ hj
        have h3 := hρ δ (L.get j)
        rw [e, neg_add_cancel] at h3
        have h0 : ρ (0 : Fin τ.rank → ℤ) = 0 := by
          have := hρ 0 0
          simp only [add_zero] at this
          omega
        have hδ0' := hδ0
        rw [e] at hδ0'
        rw [h0, hδ0'] at h3
        omega
      have hu := (simply_laced_root_commutator_unit.{0} τ hτ hδ (hroot _ hj) hne hne').1
      rcases (hu hr).1 with h | h <;> rw [h]
      · simp
      · simp [CharTwo.neg_eq]
    rw [if_pos hr, if_pos hm, hcc, one_smul]
  · have hm : δ + L.get j ∉ L := fun h => hr ((hcl _ hj).2 h)
    rw [if_neg hr, if_neg hm]; simp

theorem conj_wordC (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8)
    (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hroot : ∀ α ∈ L, IsRoot τ α)
    (hdeg : ∀ α ∈ L, 1 ≤ ρ α) (ds : List ((Fin τ.rank → ℤ) × K))
    (hds : ∀ p ∈ ds, IsRoot τ p.1 ∧ ρ p.1 = 0 ∧
      ∀ α ∈ L, (IsRoot τ (p.1 + α) ↔ p.1 + α ∈ L))
    (j : Fin L.length) :
    conjLin (pinnedWordC τ K ds) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, layProdK τ K L ds i j • pinnedE τ K (L.get i) := by
  classical
  induction ds with
  | nil =>
    have h1 : pinnedWordC τ K [] = 1 := by simp [pinnedWordC]
    have h2 : layProdK τ K L [] = 1 := by simp [layProdK]
    rw [h1, h2, conjLin_apply]
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  | cons p ds ih =>
    have hδ := hds p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ ds, IsRoot τ q.1 ∧ ρ q.1 = 0 ∧
        ∀ α ∈ L, (IsRoot τ (q.1 + α) ↔ q.1 + α ∈ L) := fun q h => hds q (List.mem_cons_of_mem _ h)
    have hw : pinnedWordC τ K (p :: ds) = pinnedX τ K p.1 p.2 * pinnedWordC τ K ds := by
      simp [pinnedWordC]
    have hMk' : layProdK τ K L (p :: ds) = layMatK τ K L p.1 p.2 * layProdK τ K L ds := by
      simp [layProdK, List.map_cons, List.prod_cons]
    rw [hw, conjLin_mul, ih hrest, map_sum]
    have hstep : ∀ i : Fin L.length, conjLin (pinnedX τ K p.1 p.2)
        (layProdK τ K L ds i j • pinnedE τ K (L.get i)) =
        ∑ k : Fin L.length, (layMatK τ K L p.1 p.2 k i * layProdK τ K L ds i j) •
          pinnedE τ K (L.get k) := by
      intro i
      rw [map_smul, conj_pinned_oneC hτ ρ hρ L hnd hroot hdeg hδ.1 hδ.2.1 hδ.2.2 p.2 i,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm, hMk']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]

/-- **Twisted layer criterion.** If the layer `L` is exactly the set of roots of level `d` and
`P - μ` has a left inverse, then no non-zero `A ∈ adGraded d` has `w A = μ A w`. -/
theorem hgrW_of_layerC (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (J : Set (Fin τ.rank))
    (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    (d : ℤ) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ α, (IsRoot τ α ∧ parabolicDegree τ J α = d) ↔ α ∈ L)
    (hdegL : ∀ α ∈ L, 1 ≤ ρ α)
    (ds : List ((Fin τ.rank → ℤ) × K))
    (hds : ∀ p ∈ ds, IsRoot τ p.1 ∧ ρ p.1 = 0 ∧
      ∀ α ∈ L, (IsRoot τ (p.1 + α) ↔ p.1 + α ∈ L))
    (μ : K) (hμ : μ ≠ 0) (Lft : Matrix (Fin L.length) (Fin L.length) K)
    (hLft : Lft * (layProdK τ K L ds - μ • 1) = 1) :
    ∀ A ∈ adGraded τ K J d,
      (pinnedWordC τ K ds : Module.End K (RootModule τ K)) * A =
        μ • (A * (pinnedWordC τ K ds : Module.End K (RootModule τ K))) → A = 0 := by
  classical
  have hroot : ∀ α ∈ L, IsRoot τ α := fun α h => ((hLay α).2 h).1
  have hdeg := hdegL
  have hinj : Function.Injective L.get := fun a b h => hnd.get_inj_iff.1 h
  have hE := pinnedE_linearIndependent (τ := τ) (K := K) L.get hinj
    (fun i => hroot _ (List.get_mem _ _))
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
  -- `f = μ⁻¹ • conj w` fixes `A`
  have hfix : (μ⁻¹ • conjLin (pinnedWordC τ K ds)) A = A := by
    show μ⁻¹ • conjLin (pinnedWordC τ K ds) A = A
    rw [conjLin_apply, hcomm, smul_mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  refine fixed_eq_zero_of_leftInverse (fun i : Fin L.length => pinnedE τ K (L.get i)) hE
    (μ⁻¹ • conjLin (pinnedWordC τ K ds)) (μ⁻¹ • layProdK τ K L ds) (μ • Lft) ?_ ?_ A hA hfix
  · intro j
    show μ⁻¹ • conjLin (pinnedWordC τ K ds) (pinnedE τ K (L.get j)) = _
    rw [conj_wordC hτ ρ hρ L hnd hroot hdeg ds hds j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, Matrix.smul_apply, smul_eq_mul]
  · have : μ • Lft * (μ⁻¹ • layProdK τ K L ds - 1) = Lft * (layProdK τ K L ds - μ • 1) := by
      rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    rw [this, hLft]

end CFSG.LeanEval.Ore.ExcResidue
