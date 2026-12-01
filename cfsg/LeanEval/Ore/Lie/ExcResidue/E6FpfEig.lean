module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfSL

/-!
# E6(4): `Ad(π S)` has no eigenvalue `μ ∈ K \ {0,1}` on the four graded layers
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

section

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem e6hτ : Tag.E6 = .D4 ∨ Tag.E6 = .E6 ∨ Tag.E6 = .E7 ∨ Tag.E6 = .E8 := Or.inr (Or.inl rfl)

theorem hLay_E6 (L : List (Fin Tag.E6.rank → ℤ)) (d : ℤ)
    (hfin : ∀ α ∈ rootFinset Tag.E6, (α ⟨1, by decide⟩ = d ↔ α ∈ L))
    (hsub : ∀ α ∈ L, α ∈ rootFinset Tag.E6) (α : Fin Tag.E6.rank → ℤ) :
    (IsRoot Tag.E6 α ∧ parabolicDegree Tag.E6 (pathSet nodeE6A5) α = d) ↔ α ∈ L := by
  rw [parabolicDegree_E6A5]
  constructor
  · rintro ⟨h1, h2⟩
    exact (hfin α (mem_rootFinset.2 h1)).1 h2
  · intro h
    have hr := hsub α h
    exact ⟨mem_rootFinset.1 hr, (hfin α hr).2 h⟩

theorem hds_E6 {R : Type*} [CommRing R] (c : R) (L : List (Fin Tag.E6.rank → ℤ))
    (ρ : (Fin Tag.E6.rank → ℤ) → ℤ) (hρ0 : ∀ δ, δ ⟨1, by decide⟩ = 0 → ρ δ = 0)
    (hcl : ∀ i k : Fin 6, i ≠ k → ∀ α ∈ L,
      (pathRoot nodeE6A5 i k + α ∈ rootFinset Tag.E6 ↔ pathRoot nodeE6A5 i k + α ∈ L)) :
    ∀ p ∈ e6ds R c, IsRoot Tag.E6 p.1 ∧ ρ p.1 = 0 ∧
      ∀ α ∈ L, (IsRoot Tag.E6 (p.1 + α) ↔ p.1 + α ∈ L) := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  have hne := e6idx_mem c ht
  refine ⟨mem_rootFinset.1 (pr_root _ _ hne), hρ0 _ (pr_lev _ _ hne), fun α hα => ?_⟩
  rw [← mem_rootFinset]
  exact hcl _ _ hne α hα


variable {ε₀ : Fin 6 → Fin 6 → ℤ} {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}

theorem piS_eq (ι : GF4 →+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) (a : GF4)
    (S : Matrix.SpecialLinearGroup (Fin 6) K)
    (hS : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat (ι a)) :
    π S = pinnedWordC Tag.E6 K (e6ds K (ι (a * a))) := by
  have : S = e6tw K (ι (a * a)) := by
    apply Subtype.ext
    rw [hS, e6tw_val, ← e6mat_map, ← E6Smat_map, e6mat_gf4]
  rw [this]
  exact pi_e6tw hπ _

/-- one layer -/
theorem e6_eig_layer (ι : GF4 →+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) (a m : GF4)
    (S : Matrix.SpecialLinearGroup (Fin 6) K)
    (hS : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat (ι a))
    (L : List (Fin Tag.E6.rank → ℤ)) (d : ℤ)
    (ρ : (Fin Tag.E6.rank → ℤ) → ℤ) (hρ : ∀ u v, ρ (u + v) = ρ u + ρ v)
    (hρ0 : ∀ δ : Fin Tag.E6.rank → ℤ, δ ⟨1, by decide⟩ = 0 → ρ δ = 0)
    (hfin : ∀ α ∈ rootFinset Tag.E6, (α ⟨1, by decide⟩ = d ↔ α ∈ L))
    (hsub : ∀ α ∈ L, α ∈ rootFinset Tag.E6) (hnd : L.Nodup) (hdeg : ∀ α ∈ L, 1 ≤ ρ α)
    (hcl : ∀ i k : Fin 6, i ≠ k → ∀ α ∈ L,
      (pathRoot nodeE6A5 i k + α ∈ rootFinset Tag.E6 ↔ pathRoot nodeE6A5 i k + α ∈ L))
    (hm : ι m ≠ 0) (Lft : Matrix (Fin L.length) (Fin L.length) GF4)
    (hcert : Lft * (layProdK Tag.E6 GF4 L (e6ds GF4 (a * a)) - m • 1) = 1) :
    ∀ A ∈ adGraded Tag.E6 K (pathSet nodeE6A5) d,
      (π S : Module.End K (RootModule Tag.E6 K)) * A =
        ι m • (A * (π S : Module.End K (RootModule Tag.E6 K))) → A = 0 := by
  rw [piS_eq ι hπ a S hS]
  refine hgrW_of_layerC e6hτ (pathSet nodeE6A5) ρ hρ d L hnd (hLay_E6 L d hfin hsub) hdeg
    (e6ds K (ι (a * a))) (hds_E6 _ L ρ hρ0 hcl) (ι m) hm (Lft.map ι) ?_
  have := cert_map ι L (e6ds GF4 (a * a)) m Lft hcert
  rwa [e6ds_map] at this

end

end CFSG.LeanEval.Ore.ExcResidue
