module

public import LeanEval.Ore.Lie.ExcSmall.RouteP
public import LeanEval.Ore.Lie.ExcSmall.LeviPath

/-!
# Route RG: assembly with a torus part `v * t * u` (exceptional residue, E7(3))

Given the path homomorphism `π : SL_{m+1}(K) →* ModGL τ K` onto the Levi `J = pathSet node`, an
element `S` with `π S` fixed-point-free on both radicals and inverted by some `ω ∈ adjointGroup`,
and a covering hypothesis `hcov` (every `A ∈ SL_{m+1}(K)` is a product `P S P⁻¹ · Q S^ε Q⁻¹`),
every element with a Gauss decomposition `v * u` is a commutator.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

theorem rg_mem_commutatorSet_vtu [Finite K] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε₀ π) (S : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
    (ω : adjointGroup τ K) (hω : (ω : ModGL τ K) * (π S)⁻¹ * (ω : ModGL τ K)⁻¹ = π S)
    (hfpfR : ∀ y ∈ parabolicRadical τ K (pathSet node), π S * y = y * π S → y = 1)
    (hfpfO : ∀ y ∈ oppRadical τ K (pathSet node), π S * y = y * π S → y = 1)
    (hcov : ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
      ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹))
    (hD : ∀ t ∈ torusGroup τ K, ∃ D : Matrix.SpecialLinearGroup (Fin (m + 1)) K, π D = t)
    (g : adjointGroup τ K)
    (hgauss : ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ t ∈ torusGroup τ K,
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
  obtain ⟨P, Q, ε, hε, hA⟩ := hcov (L * D * U)
  have hcd : vl * t * ul = π (P * S * P⁻¹) * π (Q * S ^ ε * Q⁻¹) := by
    rw [← hLv, ← hDt, ← hUu, ← map_mul, ← map_mul, hA, map_mul]
  set p : ModGL τ K := π P with hp'
  set q : ModGL τ K := π Q with hq'
  set a : ModGL τ K := π S with ha
  have hpL : p ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ P
  have hqL : q ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ Q
  have hc : π (P * S * P⁻¹) = p * a * p⁻¹ := by simp [hp', ha, map_mul, map_inv]
  have hd : π (Q * S ^ ε * Q⁻¹) = q * a ^ ε * q⁻¹ := by
    simp [hq', ha, map_mul, map_inv, map_zpow]
  set c : ModGL τ K := p * a * p⁻¹ with hcdef
  set n : ModGL τ K := (if ε = 1 then q * (ω : ModGL τ K) * p⁻¹ else q * p⁻¹) with hn
  have hddef : q * a ^ ε * q⁻¹ = n * c⁻¹ * n⁻¹ := by
    rcases hε with rfl | rfl
    · simp only [hn, if_true, hcdef, zpow_one]
      have := hω
      calc q * a * q⁻¹ = q * ((ω : ModGL τ K) * a⁻¹ * (ω : ModGL τ K)⁻¹) * q⁻¹ := by
            rw [this]
        _ = _ := by group
    · simp only [hn, hcdef, zpow_neg, zpow_one]
      rw [if_neg (by norm_num)]
      group
  have haL : a ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ S
  have hcL : c ∈ parabolicLevi τ K J := mul_mem (mul_mem hpL haL) (inv_mem hpL)
  have hAdj : ∀ {w : ModGL τ K}, w ∈ parabolicLevi τ K J → w ∈ adjointGroup τ K := fun hw =>
    parabolicLevi_le_adjointGroup τ K J hw
  have hnA : n ∈ adjointGroup τ K := by
    simp only [hn]
    split_ifs
    · exact mul_mem (mul_mem (hAdj hqL) ω.2) (inv_mem (hAdj hpL))
    · exact mul_mem (hAdj hqL) (inv_mem (hAdj hpL))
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
  have hdL : n * c⁻¹ * n⁻¹ ∈ parabolicLevi τ K J := by
    rw [← hddef]
    exact mul_mem (mul_mem hqL (zpow_mem haL ε)) (inv_mem hqL)
  let X : G := ⟨x, hxA⟩
  let Y : G := ⟨y, hyA⟩
  let C : G := ⟨c, hAdj hcL⟩
  let N : G := ⟨n, hnA⟩
  refine mem_commutatorSet_of_parabolic ((parabolicRadical τ K J).subgroupOf G)
    ((oppRadical τ K J).subgroupOf G) g ⟨k, X, C, N * C⁻¹ * N⁻¹, N, Y, hx, hy, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have : ((k * g * k⁻¹ : G) : ModGL τ K) = x * (c * (n * c⁻¹ * n⁻¹)) * y := by
      rw [hkgu, ← hddef, show x * vl * t * (ul * y) = x * (vl * t * ul) * y by group, hcd, hc, hd]
    simpa using this
  · exact norm_lift _ C (hNo hcL)
  · exact norm_lift _ _ (hNr hdL)
  · intro z' hz' hcz
    have h1 : c * (z' : ModGL τ K) = (z' : ModGL τ K) * c := congrArg Subtype.val hcz
    have hz'' : p⁻¹ * (z' : ModGL τ K) * p ∈ oppRadical τ K J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNo hpL)) (z' : ModGL τ K)).1 hz'
      simpa using this
    have h2 : a * (p⁻¹ * (z' : ModGL τ K) * p) = (p⁻¹ * (z' : ModGL τ K) * p) * a := by
      have e1 : a * (p⁻¹ * (z' : ModGL τ K) * p) = p⁻¹ * (c * (z' : ModGL τ K)) * p := by
        simp only [hcdef]; group
      have e2 : (p⁻¹ * (z' : ModGL τ K) * p) * a = p⁻¹ * ((z' : ModGL τ K) * c) * p := by
        simp only [hcdef]; group
      rw [e1, e2, h1]
    have h4 := hfpfO _ hz'' h2
    apply Subtype.ext
    have : (z' : ModGL τ K) = p * (p⁻¹ * (z' : ModGL τ K) * p) * p⁻¹ := by group
    rw [this, h4]; simp
  · intro y' hy' hdy
    have h1 : (n * c⁻¹ * n⁻¹) * (y' : ModGL τ K) = (y' : ModGL τ K) * (n * c⁻¹ * n⁻¹) :=
      congrArg Subtype.val hdy
    rw [← hddef] at h1
    have hy'' : q⁻¹ * (y' : ModGL τ K) * q ∈ parabolicRadical τ K J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNr hqL)) (y' : ModGL τ K)).1 hy'
      simpa using this
    have h2 : a ^ ε * (q⁻¹ * (y' : ModGL τ K) * q) = (q⁻¹ * (y' : ModGL τ K) * q) * a ^ ε := by
      have e1 : a ^ ε * (q⁻¹ * (y' : ModGL τ K) * q) =
          q⁻¹ * ((q * a ^ ε * q⁻¹) * (y' : ModGL τ K)) * q := by group
      have e2 : (q⁻¹ * (y' : ModGL τ K) * q) * a ^ ε =
          q⁻¹ * ((y' : ModGL τ K) * (q * a ^ ε * q⁻¹)) * q := by group
      rw [e1, e2, h1]
    have h3 : a * (q⁻¹ * (y' : ModGL τ K) * q) = (q⁻¹ * (y' : ModGL τ K) * q) * a := by
      rcases hε with rfl | rfl
      · simpa using h2
      · have hc' : Commute (a ^ (-1 : ℤ)) (q⁻¹ * (y' : ModGL τ K) * q) := h2
        rw [zpow_neg_one, Commute.inv_left_iff] at hc'
        exact hc'
    have h4 := hfpfR _ hy'' h3
    apply Subtype.ext
    have : (y' : ModGL τ K) = q * (q⁻¹ * (y' : ModGL τ K) * q) * q⁻¹ := by group
    rw [this, h4]; simp

end CFSG.LeanEval.Ore.ExcResidue
