module

public import LeanEval.Ore.Lie.ExcSmall.RoutePNMData
public import LeanEval.Ore.Lie.ExcSmall.RoutePNMTorus
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpf
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfNM
public import CFSG.LieType.Chevalley.GraphFixedOrbitCollection
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-!
# Route P, non-maximal Levi: sorried pieces (3), (4), (5)

(3) `radical_fpf_nm` / `oppRadical_fpf_nm`: `radical_fpf` with the grading `parabolicDegree` replaced
by an additive `ρ : (Fin rank → ℤ) →+ ℤ` vanishing on `J` (here `nmDeg τ`), with `z` acting on
`rootVec α` by `lam ^ ρ α`.  Owner: x-P-fpf.
(4) `routeNM_torus_surj`: Levi-transport torus elements (analogue of `routeP_torus_surj` for `nmJ`).
Owner: x-P-torus.
(5) `routeNM_adjointQuotient`: assembly (copy of `routeP_adjointQuotient` using `nmJ`, `nmM`,
`nm_levelTorus`, (3), (4), `nmJ_typeA`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem nm_hz_label (ρ : (Fin τ.rank → ℤ) →+ ℤ) (z : ModGL τ K) (lam : Kˣ)
    (hz : ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α →
      (z : Module.End K (RootModule τ K)) (rootVec τ K α) = ((lam ^ ρ α : Kˣ) : K) • rootVec τ K α)
    (hzh : ∀ j, (z : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j) (i : Label τ) :
    (z : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      ((lam ^ ρ (labelWt τ i) : Kˣ) : K) • Finsupp.single i 1 := by
  rcases i with j | ⟨α, hα⟩
  · have := hzh j
    rw [hVec_eq_single] at this
    simp [labelWt, this]
  · have := hz hα
    rw [rootVec_eq_single_of_isRoot hα] at this
    simpa [labelWt] using this

theorem nm_rep (J : Set (Fin τ.rank)) (y : ModGL τ K) (hy : y ∈ parabolicRadical τ K J) :
    ∃ L : List ((Fin τ.rank → ℤ) × K), (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, p.1 ∈ parabolicRadicalRoots τ J) ∧
      y = (L.map fun p => pinnedX τ K p.1 p.2).prod := by
  have hfin : (parabolicRadicalRoots τ J).Finite :=
    (finite_setOf_isRoot τ).subset (by intro _ hα; exact hα.1.1)
  obtain ⟨l, hl, hlm⟩ := exists_list_of_finite hfin
  obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq K (by intro _ hα; exact hα.1)
    (by intro α hα β hβ a b ha hb hr; exact add_mem_parabolicRadicalRoots hα.1 hβ ha hb hr)
    hl (fun α => hlm α) hy
  refine ⟨l.map fun α => (α, c α), ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using hl
  · intro p hp
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hp
    exact (hlm α).1 hα
  · rw [← hc, List.map_map]; rfl

/-- **Piece 3.** -/
theorem radical_fpf_nm (J : Set (Fin τ.rank)) (ρ : (Fin τ.rank → ℤ) →+ ℤ)
    (hρJ : ∀ i ∈ J, ρ (Pi.single i 1) = 0) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, 1 ≤ ρ α ∧ ρ α ≤ m)
    (z b : ModGL τ K) (lam : Kˣ)
    (hz : ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α →
      (z : Module.End K (RootModule τ K)) (rootVec τ K α) = ((lam ^ ρ α : Kˣ) : K) • rootVec τ K α)
    (hzh : ∀ j, (z : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j)
    (hb : b ∈ parabolicLevi τ K J)
    (hbu : ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0)
    (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1) :
    ∀ y ∈ parabolicRadical τ K J, (z * b) * y = y * (z * b) → y = 1 := by
  refine Fpf.fpf_of_rep_gen (fun v => ρ v) (fun u v => map_add ρ u v) m
    (parabolicRadicalRoots τ J) (fun α hα => ⟨hα.1.1, (hm α hα).1, (hm α hα).2⟩)
    _ (nm_rep J) z b lam (nm_hz_label ρ z lam hz hzh) (fun i => ?_) hbu hlam
  exact Fpf.levi_preserves_rho J ρ hρJ hb _
    (Finsupp.single_mem_supported K 1 (show _ = _ from rfl))

/-- **Piece 3'.** The opposite radical. -/
theorem oppRadical_fpf_nm (J : Set (Fin τ.rank)) (ρ : (Fin τ.rank → ℤ) →+ ℤ)
    (hρJ : ∀ i ∈ J, ρ (Pi.single i 1) = 0) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, 1 ≤ ρ α ∧ ρ α ≤ m)
    (z b : ModGL τ K) (lam : Kˣ)
    (hz : ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α →
      (z : Module.End K (RootModule τ K)) (rootVec τ K α) = ((lam ^ ρ α : Kˣ) : K) • rootVec τ K α)
    (hzh : ∀ j, (z : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j)
    (hb : b ∈ parabolicLevi τ K J)
    (hbu : ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0)
    (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1) :
    ∀ y ∈ oppRadical τ K J, (z * b) * y = y * (z * b) → y = 1 := by
  refine Fpf.fpf_of_rep_gen (fun v => -ρ v) (fun u v => by simp [map_add, add_comm]) m
    (Fpf.oppRoots τ J) (fun α hα => ?_) (oppRadical τ K J) (fun y hy => Fpf.opp_rep J y hy)
    z b lam⁻¹ (fun i => ?_) (fun i => ?_) hbu (fun k hk hkm h => hlam k hk hkm ?_)
  · have h := hm _ hα.2
    rw [map_neg] at h
    exact ⟨hα.1, by omega, by omega⟩
  · have := nm_hz_label ρ z lam hz hzh i
    rw [this, inv_zpow', neg_neg]
  · have := Fpf.levi_preserves_rho J ρ hρJ hb (ρ (labelWt τ i))
      (Finsupp.single_mem_supported K 1 (show _ = _ from rfl))
    refine Finsupp.supported_mono (fun a ha => ?_) this
    simp only [Set.mem_setOf_eq] at ha ⊢
    omega
  · rwa [inv_pow, inv_eq_one] at h

/-- **Piece 4.** -/
theorem routeNM_torus_surj (τ : Tag) (h : τ = .E6 ∨ τ = .E7) {K : Type} [Field K]
    (k : Fin τ.rank) (hk : k ∈ nmJ τ) (d : Kˣ) :
    ∃ t ∈ torusGroup τ K, ∀ i ∈ nmJ τ,
      (t : Module.End K (RootModule τ K)) (rootVec τ K (Pi.single i 1)) =
        ((d ^ (if i = k then (1 : ℤ) else 0) : Kˣ) : K) • rootVec τ K (Pi.single i 1) := by
  exact routeNM_torus_surj_aux τ h k hk d

end CFSG.LeanEval.Ore.ExcSmall
