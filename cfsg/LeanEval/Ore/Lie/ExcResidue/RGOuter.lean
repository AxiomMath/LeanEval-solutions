module

public import LeanEval.Ore.Lie.ExcResidue.RGAssembly

/-!
# Route RG with outer sources `c e ∈ L` (E6(3))

Generalises `rg_mem_commutatorSet` from `g ~ v * u` to `g ~ v * t * u` (`t ∈ torusGroup`).
A *coset datum* for `t` consists of `a b` central in the Levi `L = parabolicLevi (pathSet node)`,
`S D ∈ SL_{m+1}(K)`, `ε = ±1`, `ω ∈ adjointGroup` with
* `t = a * b * π D`,
* `c := a * π S` fixed-point-free on the opposite radical,
* `e := b * (π S)^ε` fixed-point-free on the radical, and `ω c⁻¹ ω⁻¹ = e`,
* covering: every `A ∈ SL_{m+1}(K)` is `P S P⁻¹ · Q S^ε Q⁻¹`.
(Case `a = b`, `ε = 1`, `ω c⁻¹ ω⁻¹ = c`: the "same class twice" route; case `b = a⁻¹`, `ε = -1`,
`ω = 1`: the route of `rg_mem_commutatorSet`.)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem rg_outer_mem_commutatorSet [Finite K] (T0 : Set (ModGL τ K)) (hp : IsPath τ m node)
    (hR : PathRootsOK τ node) {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε₀ π)
    (hcov : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      ∃ (c₀ d₀ : ModGL τ K) (n : adjointGroup τ K),
        c₀ ∈ parabolicLevi τ K (pathSet node) ∧ d₀ ∈ parabolicLevi τ K (pathSet node) ∧
        π A = c₀ * d₀ ∧
        (∀ y ∈ oppRadical τ K (pathSet node), c₀ * y = y * c₀ → y = 1) ∧
        (∀ y ∈ parabolicRadical τ K (pathSet node), d₀ * y = y * d₀ → y = 1) ∧
        (n : ModGL τ K) * c₀⁻¹ * (n : ModGL τ K)⁻¹ = d₀)
    (hD : ∀ t ∈ T0, ∃ D : Matrix.SpecialLinearGroup (Fin (m + 1)) K, π D = t)
    (g : adjointGroup τ K)
    (hgauss : ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ t ∈ T0,
      ∃ u ∈ posUnipotent τ K, ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * t * u) :
    g ∈ commutatorSet (adjointGroup τ K) := by
  classical
  haveI : Finite (ModGL τ K) := finite_modGL
  set J := pathSet node with hJ
  obtain ⟨k, v, hv, t, ht, u, hu, hkgu⟩ := hgauss
  obtain ⟨D, hDt⟩ := hD t ht
  obtain ⟨x, hx, vl, hvl, rfl⟩ := negUnipotent_split J hv
  obtain ⟨ul, hul, y, hy, rfl⟩ := posUnipotent_split J hu
  obtain ⟨L, -, hLv⟩ := path_cover_lower hR hπ hvl
  obtain ⟨U, -, hUu⟩ := path_cover_upper hR hπ hul
  obtain ⟨c₀, d₀, N0, hcL', hdL, hA, hfpfC, hfpfE, hdn0⟩ := hcov (L * D * U)
  have hcd : vl * t * ul = c₀ * d₀ := by
    rw [← hLv, ← hDt, ← hUu, ← map_mul, ← map_mul, hA]
  set n : ModGL τ K := (N0 : ModGL τ K) with hn
  have hdn : d₀ = n * c₀⁻¹ * n⁻¹ := hdn0.symm
  have hAdj : ∀ {w : ModGL τ K}, w ∈ parabolicLevi τ K J → w ∈ adjointGroup τ K := fun hw =>
    parabolicLevi_le_adjointGroup τ K J hw
  have hnA : n ∈ adjointGroup τ K := N0.2
  have hxA : x ∈ adjointGroup τ K := rootSpan_le_adjointGroup K _ hx
  have hyA : y ∈ adjointGroup τ K := rootSpan_le_adjointGroup K _ hy
  have hNr : parabolicLevi τ K J ≤ Subgroup.normalizer (parabolicRadical τ K J : Set (ModGL τ K)) :=
    (parabolicLevi_le_parabolicSubgroup J).trans (parabolicSubgroup_le_normalizer_parabolicRadical J)
  have hNo := parabolicLevi_le_normalizer_oppRadical (τ := τ) (K := K) J
  let G := adjointGroup τ K
  have norm_lift : ∀ (H : Subgroup (ModGL τ K)) (a : G),
      (a : ModGL τ K) ∈ Subgroup.normalizer (H : Set (ModGL τ K)) →
      a ∈ Subgroup.normalizer ((H.subgroupOf G : Subgroup G) : Set G) := by
    intro H a ha
    rw [Subgroup.mem_normalizer_iff] at ha ⊢
    intro h
    exact ha (h : ModGL τ K)
  have hdL' : n * c₀⁻¹ * n⁻¹ ∈ parabolicLevi τ K J := by rw [← hdn]; exact hdL
  let X : G := ⟨x, hxA⟩
  let Y : G := ⟨y, hyA⟩
  let C : G := ⟨c₀, hAdj hcL'⟩
  let N : G := ⟨n, hnA⟩
  refine mem_commutatorSet_of_parabolic ((parabolicRadical τ K J).subgroupOf G)
    ((oppRadical τ K J).subgroupOf G) g ⟨k, X, C, N * C⁻¹ * N⁻¹, N, Y, hx, hy, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have : ((k * g * k⁻¹ : G) : ModGL τ K) = x * (c₀ * (n * c₀⁻¹ * n⁻¹)) * y := by
      rw [hkgu, ← hdn, ← hcd]; group
    simpa using this
  · exact norm_lift _ C (hNo hcL')
  · exact norm_lift _ _ (hNr hdL')
  · intro z' hz' hcz
    have h1 : c₀ * (z' : ModGL τ K) = (z' : ModGL τ K) * c₀ := congrArg Subtype.val hcz
    exact Subtype.ext (hfpfC _ hz' h1)
  · intro y' hy' hdy
    have h1 : (n * c₀⁻¹ * n⁻¹) * (y' : ModGL τ K) = (y' : ModGL τ K) * (n * c₀⁻¹ * n⁻¹) :=
      congrArg Subtype.val hdy
    rw [← hdn] at h1
    exact Subtype.ext (hfpfE _ hy' h1)

end CFSG.LeanEval.Ore.ExcResidue
