module

public import LeanEval.Ore.Lie.ExcSmall.RoutePNMData
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst

/-!
# Levi-transport torus elements for the non-maximal Levi `nmJ` (E6, E7)

Analogue of `routeP_torus_surj`: for `k ∈ nmJ τ` an integer vector `e` with
`∑ i, e i * C i j = δ_{jk}` for `j ∈ nmJ τ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- Table of the vectors (rows indexed by `k`; zero rows for removed nodes). -/
@[expose] def routeNMSurjVec : (τ : Tag) → Fin τ.rank → Fin τ.rank → ℤ
  | .E6 => ![![0, -1, -1, -2, -2, 0], ![-1, -1, -2, -3, -3, 0], ![1, 1, 2, 2, 1, 0],
      ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]
  | .E7 => ![![1, 0, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, -1, -1, -1, -1],
      ![0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, -2], ![0, 0, 0, 0, 0, 0, -1],
      ![0, 0, 0, 0, 0, 0, 0]]
  | _ => fun _ _ => 0

theorem routeNMSurjVec_key (τ : Tag) (h : τ = .E6 ∨ τ = .E7) : ∀ k j : Fin τ.rank,
    nmRem τ k = false → nmRem τ j = false →
      ∑ i, routeNMSurjVec τ k i * τ.cartan i j = if j = k then 1 else 0 := by
  rcases h with rfl | rfl <;> decide

theorem routeNM_torus_surj_aux (τ : Tag) (h : τ = .E6 ∨ τ = .E7) {K : Type} [Field K]
    (k : Fin τ.rank) (hk : k ∈ nmJ τ) (d : Kˣ) :
    ∃ t ∈ torusGroup τ K, ∀ i ∈ nmJ τ,
      (t : Module.End K (RootModule τ K)) (rootVec τ K (Pi.single i 1)) =
        ((d ^ (if i = k then (1 : ℤ) else 0) : Kˣ) : K) • rootVec τ K (Pi.single i 1) := by
  classical
  obtain ⟨z, hz, -, hr⟩ := torus_exp_act (τ := τ) (K := K) (routeNMSurjVec τ k) d
  refine ⟨z, hz, fun i hi => ?_⟩
  rw [hr (isRoot_single τ i)]
  have h1 : ∀ a, ∑ l, τ.cartan a l * (Pi.single i 1 : Fin τ.rank → ℤ) l = τ.cartan a i := by
    intro a
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  simp only [h1]
  rw [routeNMSurjVec_key τ h k i hk hi]

end CFSG.LeanEval.Ore.ExcSmall
