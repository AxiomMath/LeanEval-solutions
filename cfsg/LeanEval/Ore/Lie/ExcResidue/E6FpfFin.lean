module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfEig

/-!
# E6(4): the four eigenvalue statements for `Ad(π S)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {K : Type} [Field K] [Finite K] [CharP K 2]
  {ε₀ : Fin 6 → Fin 6 → ℤ} {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}

theorem e6_eig (hK : Nat.card K = 4) (hπ : PathHomSpec nodeE6A5 ε₀ π) (α : K)
    (hα : α ^ 2 + α + 1 = 0) (S : Matrix.SpecialLinearGroup (Fin 6) K)
    (hS : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat α) (μ : K) (hμ : μ ^ 2 + μ + 1 = 0) :
    (∀ A ∈ adGraded Tag.E6 K (pathSet nodeE6A5) 1,
      (π S : Module.End K (RootModule Tag.E6 K)) * A =
        μ • (A * (π S : Module.End K (RootModule Tag.E6 K))) → A = 0) ∧
    (∀ A ∈ adGraded Tag.E6 K (pathSet nodeE6A5) (-1),
      (π S : Module.End K (RootModule Tag.E6 K)) * A =
        μ • (A * (π S : Module.End K (RootModule Tag.E6 K))) → A = 0) ∧
    (∀ A ∈ adGraded Tag.E6 K (pathSet nodeE6A5) 2,
      (π S : Module.End K (RootModule Tag.E6 K)) * A =
        μ • (A * (π S : Module.End K (RootModule Tag.E6 K))) → A = 0) ∧
    (∀ A ∈ adGraded Tag.E6 K (pathSet nodeE6A5) (-2),
      (π S : Module.End K (RootModule Tag.E6 K)) * A =
        μ • (A * (π S : Module.End K (RootModule Tag.E6 K))) → A = 0) := by
  obtain ⟨ι'⟩ := GF4.ringcard K hK
  let ι : GF4 →+* K := (ι' : GF4 →+* K)
  obtain ⟨a, rfl⟩ := ι'.surjective α
  obtain ⟨m, rfl⟩ := ι'.surjective μ
  have ha : a * a + a + 1 = 0 := by
    apply ι'.injective
    simp only [map_add, map_mul, map_one, map_zero]
    simpa [sq] using hα
  have hm : m * m + m + 1 = 0 := by
    apply ι'.injective
    simp only [map_add, map_mul, map_one, map_zero]
    simpa [sq] using hμ
  have hm0 : ι m ≠ 0 := by
    intro h
    have h' : m = 0 := ι'.injective (by simpa [ι] using h)
    rw [h'] at hm
    simp at hm
  have hS' : (S : Matrix (Fin 6) (Fin 6) K) = E6Smat (ι a) := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact e6_eig_layer ι hπ a m S hS' L1E6 1 (fun α => α ⟨1, by decide⟩) (fun u v => rfl)
      (fun δ h => h) layer_pos_fin layer_pos_sub nodup_L1 deg_pos pr_cl_pos hm0 _ (cert_pos a m ha hm)
  · exact e6_eig_layer ι hπ a m S hS' L1negE6 (-1) (fun α => -α ⟨1, by decide⟩)
      (fun u v => by simp only [Pi.add_apply]; ring) (fun δ h => by simp [h]) layer_neg_fin layer_neg_sub
      nodup_L1neg deg_neg pr_cl_neg hm0 _ (cert_neg a m ha hm)
  · exact e6_eig_layer ι hπ a m S hS' L2E6 2 (fun α => α ⟨1, by decide⟩) (fun u v => rfl)
      (fun δ h => h) layer_pos2_fin layer_pos2_sub nodup_L2 deg_pos2 pr_cl_pos2 hm0 _
      (cert_pos2 a m ha hm)
  · exact e6_eig_layer ι hπ a m S hS' L2negE6 (-2) (fun α => -α ⟨1, by decide⟩)
      (fun u v => by simp only [Pi.add_apply]; ring) (fun δ h => by simp [h]) layer_neg2_fin layer_neg2_sub
      nodup_L2neg deg_neg2 pr_cl_neg2 hm0 _ (cert_neg2 a m ha hm)

end CFSG.LeanEval.Ore.ExcResidue
