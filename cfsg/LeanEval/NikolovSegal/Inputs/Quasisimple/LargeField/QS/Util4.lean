module

public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Products of four commuting subgroups
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QS

theorem mem_iSup_four_prod {G N : Type*} [Group G] [CommGroup N] (t : Fin 4 → N →* G)
    (hc : ∀ i j x y, Commute (t i x) (t j y)) {z : G} (hz : z ∈ ⨆ k, (t k).range) :
    ∃ u : Fin 4 → N, z = t 0 (u 0) * t 1 (u 1) * t 2 (u 2) * t 3 (u 3) := by
  have hcomm : Pairwise fun i j => ∀ (x : N) (y : N), Commute (t i x) (t j y) :=
    fun i j _ => hc i j
  have hr : (MonoidHom.noncommPiCoprod t hcomm).range = ⨆ k, (t k).range :=
    MonoidHom.noncommPiCoprod_range t
  rw [← hr] at hz
  obtain ⟨u, rfl⟩ := hz
  refine ⟨u, ?_⟩
  have hu : u = Pi.mulSingle 0 (u 0) * Pi.mulSingle 1 (u 1) * Pi.mulSingle 2 (u 2) *
      Pi.mulSingle 3 (u 3) := by
    funext b
    fin_cases b <;> simp [Pi.mulSingle_apply]
  conv_lhs => rw [hu]
  rw [map_mul, map_mul, map_mul]
  simp only [MonoidHom.noncommPiCoprod_mulSingle]

theorem ofFn4_prod {G : Type*} [Group G] (g : Fin 4 → G) :
    (List.ofFn g).prod = g ⟨0, by decide⟩ * g ⟨1, by decide⟩ * g ⟨2, by decide⟩ *
      g ⟨3, by decide⟩ := by
  simp [List.ofFn_succ, mul_assoc]

end NikolovSegal.Quasisimple.LargeField.QS
