module

public import LeanEval.Ore.Lie.ExcResidue.AdWordC
public import LeanEval.Ore.Lie.ExcResidue.WeylFlipC
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfTorus
public import LeanEval.Ore.Lie.ExcSmall.LeviPath

/-!
# Fixed-point-freeness of `a * π S` on both radicals from layer certificates (E8(4))

`S = twProdC lS`; the Ad-matrix of `π S` on each layer is `layProdK` of the root word; a left
inverse of `P - μ` on each layer (`μ = ζ^{∓d}`) gives the fixed-point-freeness of `lev ζ * π S`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] [CharP K 2] {m : ℕ} {node : Fin m → Fin τ.rank}
  {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
  {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

/-- the root word of a transvection word -/
@[expose] def rootWord (node : Fin m → Fin τ.rank) (l : List (Fin (m + 1) × Fin (m + 1) × K)) :
    List ((Fin τ.rank → ℤ) × K) :=
  l.map fun p => (pathRoot node p.1 p.2.1, p.2.2)

theorem pi_twProdC (hπ : PathHomSpec node ε₀ π) (l : List (Fin (m + 1) × Fin (m + 1) × K))
    (hl : ∀ p ∈ l, p.1 ≠ p.2.1) :
    π (twProdC K m l) = pinnedWordC τ K (rootWord node l) := by
  induction l with
  | nil => simp [twProdC, pinnedWordC, rootWord]
  | cons a l ih =>
    have e1 : twProdC K m (a :: l) = tvc K m a.1 a.2.1 a.2.2 * twProdC K m l := by
      simp [twProdC]
    have ha := hl a (List.mem_cons_self ..)
    rw [e1, map_mul, ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))]
    have : π (tvc K m a.1 a.2.1 a.2.2) = pinnedX τ K (pathRoot node a.1 a.2.1) a.2.2 := by
      simp only [tvc, dif_neg ha]
      rw [hπ.2 _ _ ha, cast_eq_one_of_sign (hπ.1 _ _), one_mul]
    simp [pinnedWordC, rootWord, this]

theorem parabolicDegree_pathRoot (hp : IsPath τ m node) {i k : Fin (m + 1)} (hik : i ≠ k) :
    parabolicDegree τ (pathSet node) (pathRoot node i k) = 0 := by
  have h := (pathRoot_mem_parabolicRoots hp hik).2
  unfold parabolicDegree
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ pathSet node
  · simp [hj]
  · simp [hj, h j hj]

theorem hds_rootWord (hp : IsPath τ m node) (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    (hρ0 : ∀ i k : Fin (m + 1), i ≠ k → ρ (pathRoot node i k) = 0)
    (e : ℤ) (L : List (Fin τ.rank → ℤ)) (hLay : ∀ α, (IsRoot τ α ∧ ρ α = e) ↔ α ∈ L)
    (l : List (Fin (m + 1) × Fin (m + 1) × K)) (hl : ∀ p ∈ l, p.1 ≠ p.2.1) :
    ∀ p ∈ rootWord node l, IsRoot τ p.1 ∧ ρ p.1 = 0 ∧
      ∀ α ∈ L, (IsRoot τ (p.1 + α) ↔ p.1 + α ∈ L) := by
  intro p hp'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
  have hne := hl q hq
  refine ⟨pathRoot_isRoot hp hne, hρ0 _ _ hne, fun α hα => ?_⟩
  have hαe := ((hLay α).2 hα).2
  constructor
  · intro hr
    exact (hLay _).1 ⟨hr, by rw [hρ, hρ0 _ _ hne, hαe, zero_add]⟩
  · intro hmem
    exact ((hLay _).2 hmem).1

/-- **Fixed-point-freeness of `a * π S` from layer certificates.** -/
theorem fpf_of_layers (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (hp : IsPath τ m node)
    (hπ : PathHomSpec node ε₀ π) (mm : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ (pathSet node), parabolicDegree τ (pathSet node) α ≤ mm)
    (lS : List (Fin (m + 1) × Fin (m + 1) × K)) (hlS : ∀ p ∈ lS, p.1 ≠ p.2.1)
    (a : ModGL τ K) (ζ : Kˣ) (ha : a ∈ parabolicLevi τ K (pathSet node))
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (pathSet node) d →
      (a : Module.End K (RootModule τ K)) x = ((ζ ^ d : Kˣ) : K) • x)
    (certR : ∀ d : ℤ, 1 ≤ d → d ≤ mm → ∃ L : List (Fin τ.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot τ α ∧ parabolicDegree τ (pathSet node) α = d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) K,
        Lft * (layProdK τ K L (rootWord node lS) - (((ζ ^ (-d) : Kˣ) : K)) • 1) = 1)
    (certO : ∀ d : ℤ, 1 ≤ d → d ≤ mm → ∃ L : List (Fin τ.rank → ℤ), L.Nodup ∧
      (∀ α, (IsRoot τ α ∧ parabolicDegree τ (pathSet node) α = -d) ↔ α ∈ L) ∧
      ∃ Lft : Matrix (Fin L.length) (Fin L.length) K,
        Lft * (layProdK τ K L (rootWord node lS) - (((ζ ^ d : Kˣ) : K)) • 1) = 1) :
    (∀ y ∈ parabolicRadical τ K (pathSet node),
      (a * π (twProdC K m lS)) * y = y * (a * π (twProdC K m lS)) → y = 1) ∧
    (∀ y ∈ oppRadical τ K (pathSet node),
      (a * π (twProdC K m lS)) * y = y * (a * π (twProdC K m lS)) → y = 1) := by
  have hw : π (twProdC K m lS) ∈ parabolicLevi τ K (pathSet node) := path_hom_mem_levi hp hπ _
  have hpi := pi_twProdC hπ lS hlS
  have hρ1 : ∀ u v : Fin τ.rank → ℤ, parabolicDegree τ (pathSet node) (u + v) =
      parabolicDegree τ (pathSet node) u + parabolicDegree τ (pathSet node) v :=
    fun u v => parabolicDegree_add _ u v
  have hρ2 : ∀ u v : Fin τ.rank → ℤ, -parabolicDegree τ (pathSet node) (u + v) =
      -parabolicDegree τ (pathSet node) u + -parabolicDegree τ (pathSet node) v := by
    intro u v; rw [hρ1]; ring
  constructor
  · refine radical_fpf_of_graded_twisted (pathSet node) a (π (twProdC K m lS)) ζ mm hm ha hw hz ?_
    intro d hd1 hdm A hA hcomm
    obtain ⟨L, hnd, hLay, Lft, hLft⟩ := certR d hd1 hdm
    have hds := hds_rootWord hp (parabolicDegree τ (pathSet node)) hρ1
      (fun i k hik => parabolicDegree_pathRoot hp hik) d L hLay lS hlS
    refine hgrW_of_layerC hτ (pathSet node) (parabolicDegree τ (pathSet node)) hρ1 d L hnd hLay
      (fun α h => by have := ((hLay α).2 h).2; omega) (rootWord node lS) hds _ (Units.ne_zero _)
      Lft hLft A hA ?_
    rw [hpi] at hcomm
    exact hcomm
  · refine oppRadical_fpf_of_graded_twisted (pathSet node) a (π (twProdC K m lS)) ζ mm hm ha hw hz ?_
    intro d hd1 hdm A hA hcomm
    obtain ⟨L, hnd, hLay, Lft, hLft⟩ := certO d hd1 hdm
    have hds := hds_rootWord hp (fun w => -parabolicDegree τ (pathSet node) w) hρ2
      (fun i k hik => by simp [parabolicDegree_pathRoot hp hik]) d L
      (fun α => by
        rw [← hLay α]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> omega) lS hlS
    refine hgrW_of_layerC hτ (pathSet node) (fun w => -parabolicDegree τ (pathSet node) w) hρ2 (-d) L
      hnd hLay (fun α h => by have := ((hLay α).2 h).2; show 1 ≤ -parabolicDegree τ (pathSet node) α; omega)
      (rootWord node lS) hds _ (Units.ne_zero _) Lft hLft A hA ?_
    rw [hpi] at hcomm
    exact hcomm

end CFSG.LeanEval.Ore.ExcResidue
