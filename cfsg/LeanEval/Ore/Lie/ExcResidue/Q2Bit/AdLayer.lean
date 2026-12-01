module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.AdStep
public import LeanEval.Ore.Lie.ExcResidue.AdWord

/-!
# Matrix of conjugation by a word of Levi root elements on a graded layer (any type, char 2)

`stepMat τ L δ` is the matrix over `𝔽₂` of `Ad(x_δ(1))` on the layer `L`, computed from the pair
table (`commRow`).  `prodMat` is the product over a word.  Criterion: if `Lft * (prodMat - 1) = 1`
then no non-zero element of the graded piece commutes with the word.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcSmall.Fpf CFSG.LeanEval.Ore.ExcResidue

variable {τ : Tag}

/-- the `𝔽₂` step matrix of `Ad(x_δ(1))` on the layer `L`. -/
@[expose] def stepMat (τ : Tag) (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) :
    Matrix (Fin L.length) (Fin L.length) (ZMod 2) :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    ((commRow τ δ (L.get j)).map fun f =>
      if f.2.1 = 1 ∧ f.1 • δ + L.get j = L.get i then ((f.2.2.2 : ℤ) : ZMod 2) else 0).sum

@[expose] def prodMat (τ : Tag) (L : List (Fin τ.rank → ℤ)) (ds : List (Fin τ.rank → ℤ)) :
    Matrix (Fin L.length) (Fin L.length) (ZMod 2) := (ds.map (stepMat τ L)).prod

section
variable {K : Type} [Field K] [CharP K 2]

theorem sum_T (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (δ a : Fin τ.rank → ℤ) :
    ∀ Fc : List (ℕ × ℕ × ℕ × ℤ), (∀ f ∈ Fc, f.2.1 = 1 → f.1 • δ + a ∈ L) →
    ∑ i : Fin L.length, ((Fc.map fun f => if f.2.1 = 1 ∧ f.1 • δ + a = L.get i then
        ((f.2.2.2 : ℤ) : K) else 0).sum) • pinnedE τ K (L.get i) =
      (Fc.map fun f => if f.2.1 = 1 then ((f.2.2.2 : ℤ) : K) • pinnedE τ K (f.1 • δ + a)
        else 0).sum := by
  classical
  intro Fc
  induction Fc with
  | nil => intro _; simp
  | cons f Fc ih =>
    intro hmem
    have ih' := ih (fun g hg => hmem g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib]
    rw [ih']
    congr 1
    by_cases hq : f.2.1 = 1
    · simp only [hq, true_and, if_true]
      have h1 : ∀ i : Fin L.length, (if f.1 • δ + a = L.get i then ((f.2.2.2 : ℤ) : K) else 0) •
          pinnedE τ K (L.get i) = ((f.2.2.2 : ℤ) : K) •
          ((if L.get i = f.1 • δ + a then (1 : K) else 0) • pinnedE τ K (L.get i)) := by
        intro i
        by_cases h : L.get i = f.1 • δ + a
        · rw [if_pos h.symm, if_pos h, one_smul]
        · rw [if_neg (fun e => h e.symm), if_neg h]; simp
      simp_rw [h1]
      rw [← Finset.smul_sum, sum_layer_ite L hnd, if_pos (hmem f (List.mem_cons_self ..) hq)]
    · simp [hq]

theorem ne_of_levi (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    {γ α : Fin τ.rank → ℤ} (hγ0 : ρ γ = 0) (hα1 : 1 ≤ ρ α) : γ ≠ α ∧ γ ≠ -α := by
  have h0 : ρ (0 : Fin τ.rank → ℤ) = 0 := by
    have := hρ 0 0
    simp only [add_zero] at this
    omega
  refine ⟨fun h => by rw [h] at hγ0; omega, fun h => ?_⟩
  have h2 := hρ α (-α)
  rw [add_neg_cancel, h0] at h2
  rw [h] at hγ0
  omega

theorem conj_step (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    (e : ℤ) (he : 1 ≤ e) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ β, (IsRoot τ β ∧ ρ β = e) ↔ β ∈ L) {δ : Fin τ.rank → ℤ} (hδ : IsRoot τ δ)
    (hδ0 : ρ δ = 0) (j : Fin L.length) :
    conjLin (pinnedX τ K δ 1) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, castM (K := K) (stepMat τ L δ) i j • pinnedE τ K (L.get i) := by
  classical
  have hαL := List.get_mem L j
  obtain ⟨hα, hρα⟩ := (hLay _).2 hαL
  obtain ⟨hne, hne'⟩ := ne_of_levi ρ hρ hδ0 (hρα ▸ he : 1 ≤ ρ (L.get j))
  obtain ⟨hspec, -⟩ := comm_by_label hδ hα hne hne'
  have hnsmul : ∀ (n : ℕ) (v : Fin τ.rank → ℤ), ρ (n • v) = n * ρ v := fun n v => rho_nsmul ρ hρ n v
  rw [conjLin_apply, ad_step ρ hρ hδ hα hδ0 (hρα ▸ he) (1 : K)]
  -- expand the right-hand side
  have hentry : ∀ i : Fin L.length, castM (K := K) (stepMat τ L δ) i j =
      (if i = j then 1 else 0) + ((commRow τ δ (L.get j)).map fun f =>
        if f.2.1 = 1 ∧ f.1 • δ + L.get j = L.get i then ((f.2.2.2 : ℤ) : K) else 0).sum := by
    intro i
    simp only [castM, Matrix.map_apply, stepMat, Matrix.of_apply, map_add, map_list_sum,
      List.map_map]
    congr 1
    · split_ifs <;> simp
    · congr 1
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply]
      split_ifs <;> simp
  simp_rw [hentry, add_smul, Finset.sum_add_distrib]
  rw [sum_T L hnd δ (L.get j) (commRow τ δ (L.get j)) ?_]
  · congr 1
    · simp [Finset.sum_ite_eq']
    · unfold facLead adFac
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply]
      by_cases hq : f.2.1 = 1
      · simp [hq]
      · simp [hq]
  · intro f hf hq
    obtain ⟨hr, hp, hq1⟩ := hspec f hf
    rw [hq, one_smul] at hr
    exact (hLay _).1 ⟨hr, by rw [hρ, hnsmul, hδ0, mul_zero, zero_add]; exact hρα⟩

theorem conj_word_gen (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (e : ℤ) (he : 1 ≤ e)
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hLay : ∀ β, (IsRoot τ β ∧ ρ β = e) ↔ β ∈ L)
    (ds : List (Fin τ.rank → ℤ)) (hds : ∀ δ ∈ ds, IsRoot τ δ ∧ ρ δ = 0) (j : Fin L.length) :
    conjLin (pinnedWord τ K ds) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, castM (K := K) (prodMat τ L ds) i j • pinnedE τ K (L.get i) := by
  classical
  induction ds with
  | nil =>
    have h1 : pinnedWord τ K [] = 1 := by simp [pinnedWord]
    have h2 : prodMat τ L [] = 1 := by simp [prodMat]
    rw [h1, h2, conjLin_apply, castM_one]
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  | cons δ ds ih =>
    have hδ := hds δ (List.mem_cons_self ..)
    have hrest : ∀ δ' ∈ ds, IsRoot τ δ' ∧ ρ δ' = 0 := fun δ' h => hds δ' (List.mem_cons_of_mem _ h)
    have hw : pinnedWord τ K (δ :: ds) = pinnedX τ K δ 1 * pinnedWord τ K ds := by
      simp [pinnedWord]
    set Md : Matrix (Fin L.length) (Fin L.length) K := castM (stepMat τ L δ) with hMd
    set Mr : Matrix (Fin L.length) (Fin L.length) K := castM (prodMat τ L ds) with hMr
    have hMk' : castM (K := K) (prodMat τ L (δ :: ds)) = Md * Mr := by
      rw [hMd, hMr, ← castM_mul]
      simp [prodMat, List.map_cons, List.prod_cons]
    rw [hw, conjLin_mul, ih hrest, map_sum]
    have hstep : ∀ i : Fin L.length, conjLin (pinnedX τ K δ 1) (Mr i j • pinnedE τ K (L.get i)) =
        ∑ k : Fin L.length, (Md k i * Mr i j) • pinnedE τ K (L.get k) := by
      intro i
      rw [map_smul, conj_step ρ hρ e he L hnd hLay hδ.1 hδ.2 i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm, hMk']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]

/-- **Criterion.** `Lft * (prodMat - 1) = 1` ⇒ nothing in the graded piece commutes with the word. -/
theorem hgrW_gen (J : Set (Fin τ.rank)) (d : ℤ) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ α, (IsRoot τ α ∧ parabolicDegree τ J α = d) ↔ α ∈ L) (hd : 1 ≤ d ∨ d ≤ -1)
    (ds : List (Fin τ.rank → ℤ))
    (hds : ∀ δ ∈ ds, IsRoot τ δ ∧ parabolicDegree τ J δ = 0)
    (Lft : Matrix (Fin L.length) (Fin L.length) (ZMod 2))
    (hLft : Lft * (prodMat τ L ds - 1) = 1) :
    ∀ A ∈ adGraded τ K J d,
      (pinnedWord τ K ds : Module.End K (RootModule τ K)) * A =
        A * (pinnedWord τ K ds : Module.End K (RootModule τ K)) → A = 0 := by
  classical
  have hroot : ∀ α ∈ L, IsRoot τ α := fun α h => ((hLay α).2 h).1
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
  have hconj : ∀ j : Fin L.length, conjLin (pinnedWord τ K ds) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, castM (K := K) (prodMat τ L ds) i j • pinnedE τ K (L.get i) := by
    intro j
    rcases hd with hd | hd
    · exact conj_word_gen (fun w => parabolicDegree τ J w) (fun u v => parabolicDegree_add J u v) d hd
        L hnd (fun β => by rw [hLay]) ds hds j
    · refine conj_word_gen (fun w => -parabolicDegree τ J w)
        (fun u v => by simp only [parabolicDegree_add J u v]; ring) (-d) (by omega) L hnd
        (fun β => by rw [← hLay]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩) ds
        (fun δ hδ => ⟨(hds δ hδ).1, by simp [(hds δ hδ).2]⟩) j
  intro A hA hcomm
  rw [hspan] at hA
  have hfix : conjLin (pinnedWord τ K ds) A = A := by
    rw [conjLin_apply, hcomm, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  refine fixed_eq_zero_of_leftInverse (fun i : Fin L.length => pinnedE τ K (L.get i)) hE
    (conjLin (pinnedWord τ K ds)) (castM (prodMat τ L ds)) (castM Lft) ?_ ?_ A hA hfix
  · exact hconj
  · have := congrArg (castM (K := K)) hLft
    rw [castM_mul, castM_one] at this
    rw [castM_sub_one] at this
    exact this

end

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
