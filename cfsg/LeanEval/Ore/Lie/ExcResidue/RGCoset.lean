module

public import LeanEval.Ore.Lie.ExcResidue.RGAssembly

/-!
# Route RG with an arbitrary torus part (exceptional residue, T2-2′)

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

theorem rg_coset_mem_commutatorSet [Finite K] (hp : IsPath τ m node) (hR : PathRootsOK τ node)
    {ε₀ : Fin (m + 1) → Fin (m + 1) → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}
    (hπ : PathHomSpec node ε₀ π)
    (hdatum : ∀ t ∈ torusGroup τ K, ∃ (a b : ModGL τ K) (S D : Matrix.SpecialLinearGroup (Fin (m + 1)) K)
        (ε : ℤ) (ω : adjointGroup τ K),
      (ε = 1 ∨ ε = -1) ∧
      a ∈ parabolicLevi τ K (pathSet node) ∧ b ∈ parabolicLevi τ K (pathSet node) ∧
      (∀ w ∈ parabolicLevi τ K (pathSet node), a * w = w * a) ∧
      (∀ w ∈ parabolicLevi τ K (pathSet node), b * w = w * b) ∧
      t = a * b * π D ∧
      (∀ y ∈ oppRadical τ K (pathSet node), (a * π S) * y = y * (a * π S) → y = 1) ∧
      (∀ y ∈ parabolicRadical τ K (pathSet node),
        (b * (π S) ^ ε) * y = y * (b * (π S) ^ ε) → y = 1) ∧
      (ω : ModGL τ K) * (a * π S)⁻¹ * (ω : ModGL τ K)⁻¹ = b * (π S) ^ ε ∧
      ∀ A : Matrix.SpecialLinearGroup (Fin (m + 1)) K,
        ∃ P Q : Matrix.SpecialLinearGroup (Fin (m + 1)) K, A = P * S * P⁻¹ * (Q * S ^ ε * Q⁻¹))
    (g : adjointGroup τ K)
    (hgauss : ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ t ∈ torusGroup τ K,
      ∃ u ∈ posUnipotent τ K, ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * t * u) :
    g ∈ commutatorSet (adjointGroup τ K) := by
  classical
  haveI : Finite (ModGL τ K) := finite_modGL
  set J := pathSet node with hJ
  obtain ⟨k, v, hv, t, ht, u, hu, hkgu⟩ := hgauss
  obtain ⟨a, b, S, D, ε, ω, hε, haL, hbL, hac, hbc, hteq, hfpfC, hfpfE, hω, hcov⟩ := hdatum t ht
  obtain ⟨x, hx, vl, hvl, rfl⟩ := negUnipotent_split J hv
  obtain ⟨ul, hul, y, hy, rfl⟩ := posUnipotent_split J hu
  obtain ⟨L, -, hLv⟩ := path_cover_lower hR hπ hvl
  obtain ⟨U, -, hUu⟩ := path_cover_upper hR hπ hul
  obtain ⟨P, Q, hA⟩ := hcov (L * D * U)
  set p : ModGL τ K := π P with hp'
  set q : ModGL τ K := π Q with hq'
  set s : ModGL τ K := π S with hs'
  have hpL : p ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ P
  have hqL : q ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ Q
  have hsL : s ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ S
  have hLL : (π L : ModGL τ K) ∈ parabolicLevi τ K J := path_hom_mem_levi hp hπ L
  have hsε : s ^ ε ∈ parabolicLevi τ K J := zpow_mem hsL ε
  set c : ModGL τ K := a * s with hcdef
  set e : ModGL τ K := b * s ^ ε with hedef
  set c₀ : ModGL τ K := p * c * p⁻¹ with hc₀
  set d₀ : ModGL τ K := q * e * q⁻¹ with hd₀
  have hπA : π (L * D * U) = p * s * p⁻¹ * (q * s ^ ε * q⁻¹) := by
    rw [hA]; simp [hp', hq', hs', map_mul, map_inv, map_zpow]
  have hcd : vl * t * ul = c₀ * d₀ := by
    rw [← hLv, ← hUu, hteq]
    have hab : (π L : ModGL τ K) * (a * b) = (a * b) * π L := by
      rw [← mul_assoc, ← hac _ hLL, mul_assoc, ← hbc _ hLL, ← mul_assoc]
    have e1 : (π L : ModGL τ K) * (a * b * π D) * π U = a * b * π (L * D * U) := by
      calc (π L : ModGL τ K) * (a * b * π D) * π U
          = ((π L : ModGL τ K) * (a * b)) * π D * π U := by group
        _ = ((a * b) * π L) * π D * π U := by rw [hab]
        _ = a * b * π (L * D * U) := by rw [map_mul, map_mul]; group
    have hap : a * p = p * a := hac _ hpL
    have hbq : b * q = q * b := hbc _ hqL
    have hbps : b * (p * s * p⁻¹) = (p * s * p⁻¹) * b :=
      hbc _ (mul_mem (mul_mem hpL hsL) (inv_mem hpL))
    have e2 : c₀ * d₀ = a * (p * s * p⁻¹) * (b * (q * s ^ ε * q⁻¹)) := by
      have h1 : c₀ = a * (p * s * p⁻¹) := by
        simp only [hc₀, hcdef]
        calc p * (a * s) * p⁻¹ = (p * a) * s * p⁻¹ := by group
          _ = (a * p) * s * p⁻¹ := by rw [hap]
          _ = _ := by group
      have h2 : d₀ = b * (q * s ^ ε * q⁻¹) := by
        simp only [hd₀, hedef]
        calc q * (b * s ^ ε) * q⁻¹ = (q * b) * s ^ ε * q⁻¹ := by group
          _ = (b * q) * s ^ ε * q⁻¹ := by rw [hbq]
          _ = _ := by group
      rw [h1, h2]
    rw [e1, hπA, e2]
    calc a * b * (p * s * p⁻¹ * (q * s ^ ε * q⁻¹))
        = a * (b * (p * s * p⁻¹)) * (q * s ^ ε * q⁻¹) := by group
      _ = a * ((p * s * p⁻¹) * b) * (q * s ^ ε * q⁻¹) := by rw [hbps]
      _ = _ := by group
  set n : ModGL τ K := q * (ω : ModGL τ K) * p⁻¹ with hn
  have hdn : d₀ = n * c₀⁻¹ * n⁻¹ := by
    calc d₀ = q * ((ω : ModGL τ K) * c⁻¹ * (ω : ModGL τ K)⁻¹) * q⁻¹ := by
          rw [hω]
      _ = _ := by simp only [hn, hc₀]; group
  have hcL : c₀ ∈ parabolicLevi τ K J :=
    mul_mem (mul_mem hpL (mul_mem haL hsL)) (inv_mem hpL)
  have heL : e ∈ parabolicLevi τ K J := mul_mem hbL hsε
  have hdL : d₀ ∈ parabolicLevi τ K J := mul_mem (mul_mem hqL heL) (inv_mem hqL)
  have hAdj : ∀ {w : ModGL τ K}, w ∈ parabolicLevi τ K J → w ∈ adjointGroup τ K := fun hw =>
    parabolicLevi_le_adjointGroup τ K J hw
  have hnA : n ∈ adjointGroup τ K :=
    mul_mem (mul_mem (hAdj hqL) ω.2) (inv_mem (hAdj hpL))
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
  let C : G := ⟨c₀, hAdj hcL⟩
  let N : G := ⟨n, hnA⟩
  refine mem_commutatorSet_of_parabolic ((parabolicRadical τ K J).subgroupOf G)
    ((oppRadical τ K J).subgroupOf G) g ⟨k, X, C, N * C⁻¹ * N⁻¹, N, Y, hx, hy, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have : ((k * g * k⁻¹ : G) : ModGL τ K) = x * (c₀ * (n * c₀⁻¹ * n⁻¹)) * y := by
      rw [hkgu, ← hdn, ← hcd]; group
    simpa using this
  · exact norm_lift _ C (hNo hcL)
  · exact norm_lift _ _ (hNr hdL')
  · intro z' hz' hcz
    have h1 : c₀ * (z' : ModGL τ K) = (z' : ModGL τ K) * c₀ := congrArg Subtype.val hcz
    have hz'' : p⁻¹ * (z' : ModGL τ K) * p ∈ oppRadical τ K J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNo hpL)) (z' : ModGL τ K)).1 hz'
      simpa using this
    have h2 : c * (p⁻¹ * (z' : ModGL τ K) * p) = (p⁻¹ * (z' : ModGL τ K) * p) * c := by
      have e1 : c * (p⁻¹ * (z' : ModGL τ K) * p) = p⁻¹ * (c₀ * (z' : ModGL τ K)) * p := by
        simp only [hc₀]; group
      have e2 : (p⁻¹ * (z' : ModGL τ K) * p) * c = p⁻¹ * ((z' : ModGL τ K) * c₀) * p := by
        simp only [hc₀]; group
      rw [e1, e2, h1]
    have h4 := hfpfC _ hz'' h2
    apply Subtype.ext
    have : (z' : ModGL τ K) = p * (p⁻¹ * (z' : ModGL τ K) * p) * p⁻¹ := by group
    rw [this, h4]; simp
  · intro y' hy' hdy
    have h1 : (n * c₀⁻¹ * n⁻¹) * (y' : ModGL τ K) = (y' : ModGL τ K) * (n * c₀⁻¹ * n⁻¹) :=
      congrArg Subtype.val hdy
    rw [← hdn] at h1
    have hy'' : q⁻¹ * (y' : ModGL τ K) * q ∈ parabolicRadical τ K J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNr hqL)) (y' : ModGL τ K)).1 hy'
      simpa using this
    have h2 : e * (q⁻¹ * (y' : ModGL τ K) * q) = (q⁻¹ * (y' : ModGL τ K) * q) * e := by
      have e1 : e * (q⁻¹ * (y' : ModGL τ K) * q) = q⁻¹ * (d₀ * (y' : ModGL τ K)) * q := by
        simp only [hd₀]; group
      have e2 : (q⁻¹ * (y' : ModGL τ K) * q) * e = q⁻¹ * ((y' : ModGL τ K) * d₀) * q := by
        simp only [hd₀]; group
      rw [e1, e2, h1]
    have h4 := hfpfE _ hy'' h2
    apply Subtype.ext
    have : (y' : ModGL τ K) = q * (q⁻¹ * (y' : ModGL τ K) * q) * q⁻¹ := by group
    rw [this, h4]; simp

end CFSG.LeanEval.Ore.ExcResidue
