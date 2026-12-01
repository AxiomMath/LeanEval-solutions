module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.AdLayer
public import LeanEval.Ore.Lie.ExcResidue.AdWordC
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfTorus

/-!
# Conjugation matrices with scalar coefficients, any type, characteristic 2 (F4(4), piece (c))

`stepMatK τ K L δ c` is the matrix of `Ad(x_δ(c))` on the layer `L` (from the pair table, as
`Q2Bit.stepMat`, but with an arbitrary coefficient `c ∈ K`).  `conj_elt_matrix` handles an element
`pinnedWordC ds * torusElt i v`: its matrix on the layer is `prodMatK * diag (v ^ ⟨α, αᵢ^∨⟩)`.
`hgr_of_conj` is the left-inverse criterion.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcSmall.Fpf CFSG.LeanEval.Ore.ExcResidue
  CFSG.LeanEval.Ore.ExcResidue.Q2Bit

variable {τ : Tag}

/-- the step matrix of `Ad(x_δ(c))` on the layer `L` -/
@[expose] def stepMatK (τ : Tag) (K : Type) [Field K] (L : List (Fin τ.rank → ℤ))
    (δ : Fin τ.rank → ℤ) (c : K) : Matrix (Fin L.length) (Fin L.length) K :=
  Matrix.of fun i j => (if i = j then 1 else 0) +
    ((commRow τ δ (L.get j)).map fun f =>
      if f.2.1 = 1 ∧ f.1 • δ + L.get j = L.get i then ((f.2.2.2 : ℤ) : K) * c ^ f.1 else 0).sum

@[expose] def prodMatK (τ : Tag) (K : Type) [Field K] (L : List (Fin τ.rank → ℤ))
    (ds : List ((Fin τ.rank → ℤ) × K)) : Matrix (Fin L.length) (Fin L.length) K :=
  (ds.map fun p => stepMatK τ K L p.1 p.2).prod

section
variable {K : Type} [Field K] [CharP K 2]

theorem sum_TK (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (δ a : Fin τ.rank → ℤ)
    (co : ℕ × ℕ × ℕ × ℤ → K) :
    ∀ Fc : List (ℕ × ℕ × ℕ × ℤ), (∀ f ∈ Fc, f.2.1 = 1 → f.1 • δ + a ∈ L) →
    ∑ i : Fin L.length, ((Fc.map fun f => if f.2.1 = 1 ∧ f.1 • δ + a = L.get i then
        co f else 0).sum) • pinnedE τ K (L.get i) =
      (Fc.map fun f => if f.2.1 = 1 then co f • pinnedE τ K (f.1 • δ + a)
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
      have h1 : ∀ i : Fin L.length, (if f.1 • δ + a = L.get i then co f else 0) •
          pinnedE τ K (L.get i) = co f •
          ((if L.get i = f.1 • δ + a then (1 : K) else 0) • pinnedE τ K (L.get i)) := by
        intro i
        by_cases h : L.get i = f.1 • δ + a
        · rw [if_pos h.symm, if_pos h, one_smul]
        · rw [if_neg (fun e => h e.symm), if_neg h]; simp
      simp_rw [h1]
      rw [← Finset.smul_sum, sum_layer_ite L hnd, if_pos (hmem f (List.mem_cons_self ..) hq)]
    · simp [hq]

theorem conj_stepK (ρ : (Fin τ.rank → ℤ) → ℤ) (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    (e : ℤ) (he : 1 ≤ e) (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup)
    (hLay : ∀ β, (IsRoot τ β ∧ ρ β = e) ↔ β ∈ L) {δ : Fin τ.rank → ℤ} (hδ : IsRoot τ δ)
    (hδ0 : ρ δ = 0) (c : K) (j : Fin L.length) :
    conjLin (pinnedX τ K δ c) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, stepMatK τ K L δ c i j • pinnedE τ K (L.get i) := by
  classical
  have hαL := List.get_mem L j
  obtain ⟨hα, hρα⟩ := (hLay _).2 hαL
  obtain ⟨hne, hne'⟩ := ne_of_levi ρ hρ hδ0 (hρα ▸ he : 1 ≤ ρ (L.get j))
  obtain ⟨hspec, -⟩ := comm_by_label hδ hα hne hne'
  have hnsmul : ∀ (n : ℕ) (v : Fin τ.rank → ℤ), ρ (n • v) = n * ρ v := fun n v => rho_nsmul ρ hρ n v
  rw [conjLin_apply, ad_step ρ hρ hδ hα hδ0 (hρα ▸ he) c]
  simp only [stepMatK, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
  rw [sum_TK L hnd δ (L.get j) (fun f => ((f.2.2.2 : ℤ) : K) * c ^ f.1) (commRow τ δ (L.get j)) ?_]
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

theorem conj_wordK (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v) (e : ℤ) (he : 1 ≤ e)
    (L : List (Fin τ.rank → ℤ)) (hnd : L.Nodup) (hLay : ∀ β, (IsRoot τ β ∧ ρ β = e) ↔ β ∈ L)
    (ds : List ((Fin τ.rank → ℤ) × K)) (hds : ∀ p ∈ ds, IsRoot τ p.1 ∧ ρ p.1 = 0)
    (j : Fin L.length) :
    conjLin (pinnedWordC τ K ds) (pinnedE τ K (L.get j)) =
      ∑ i : Fin L.length, prodMatK τ K L ds i j • pinnedE τ K (L.get i) := by
  classical
  induction ds with
  | nil =>
    have h1 : pinnedWordC τ K [] = 1 := by simp [pinnedWordC]
    have h2 : prodMatK τ K L [] = 1 := by simp [prodMatK]
    rw [h1, h2, conjLin_apply]
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  | cons p ds ih =>
    have hδ := hds p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ ds, IsRoot τ q.1 ∧ ρ q.1 = 0 := fun q h => hds q (List.mem_cons_of_mem _ h)
    have hw : pinnedWordC τ K (p :: ds) = pinnedX τ K p.1 p.2 * pinnedWordC τ K ds := by
      simp [pinnedWordC]
    have hMk : prodMatK τ K L (p :: ds) = stepMatK τ K L p.1 p.2 * prodMatK τ K L ds := by
      simp [prodMatK, List.map_cons, List.prod_cons]
    rw [hw, conjLin_mul, ih hrest, map_sum]
    have hstep : ∀ i : Fin L.length, conjLin (pinnedX τ K p.1 p.2)
        (prodMatK τ K L ds i j • pinnedE τ K (L.get i)) =
        ∑ k : Fin L.length, (stepMatK τ K L p.1 p.2 k i * prodMatK τ K L ds i j) •
          pinnedE τ K (L.get k) := by
      intro i
      rw [map_smul, conj_stepK ρ hρ e he L hnd hLay hδ.1 hδ.2 p.2 i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, mul_comm]
    simp_rw [hstep]
    rw [Finset.sum_comm, hMk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]

end

end CFSG.LeanEval.Ore.ExcResidue.F4Four
