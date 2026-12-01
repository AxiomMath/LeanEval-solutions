module

public import LeanEval.Ore.Lie.ExcResidue.RGAssembly

/-!
# Route RG, variable-source form

Like `rg_mem_commutatorSet_gen`, but the cover of a Levi core `A` may use a source `c` and a partner `d`
depending on `A`: `A = P c P⁻¹ · Q d Q⁻¹`, with `π c` fpf on the opposite radical, `π d` fpf on the radical and
`π d = ω (π c)⁻¹ ω⁻¹` for some `ω` in the adjoint group (`ω = 1` when `d = c⁻¹`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {τ : Tag} {K : Type} [Field K]

theorem rg_mem_commutatorSet_var [Finite K] {H : Type} [Group H] (J : Set (Fin τ.rank))
    (π : H →* ModGL τ K) (hπL : ∀ h, π h ∈ parabolicLevi τ K J)
    (E : H → Prop)
    (hcov : ∀ A : H, E A → ∃ c d P Q : H, ∃ ω : adjointGroup τ K,
      (∀ y ∈ oppRadical τ K J, π c * y = y * π c → y = 1) ∧
      (∀ y ∈ parabolicRadical τ K J, π d * y = y * π d → y = 1) ∧
      (ω : ModGL τ K) * (π c)⁻¹ * (ω : ModGL τ K)⁻¹ = π d ∧
      A = P * c * P⁻¹ * (Q * d * Q⁻¹))
    (g : adjointGroup τ K)
    (hgauss : ∃ k : adjointGroup τ K, ∃ x ∈ oppRadical τ K J, ∃ A : H, E A ∧
      ∃ y ∈ parabolicRadical τ K J,
      ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = x * π A * y) :
    g ∈ commutatorSet (adjointGroup τ K) := by
  classical
  haveI : Finite (ModGL τ K) := finite_modGL
  obtain ⟨k, x, hx, A, hEA, y, hy, hkgu⟩ := hgauss
  obtain ⟨S, T, P, Q, ω, hfpfO, hfpfR, hω, hA⟩ := hcov A hEA
  have hcd : π A = π (P * S * P⁻¹) * π (Q * T * Q⁻¹) := by rw [← map_mul, ← hA]
  set p : ModGL τ K := π P with hp'
  set q : ModGL τ K := π Q with hq'
  set a : ModGL τ K := π S with ha
  set b : ModGL τ K := π T with hb
  have hpL : p ∈ parabolicLevi τ K J := hπL P
  have hqL : q ∈ parabolicLevi τ K J := hπL Q
  have hc : π (P * S * P⁻¹) = p * a * p⁻¹ := by simp [hp', ha, map_mul, map_inv]
  have hd : π (Q * T * Q⁻¹) = q * b * q⁻¹ := by simp [hq', hb, map_mul, map_inv]
  set c : ModGL τ K := p * a * p⁻¹ with hcdef
  set n : ModGL τ K := q * (ω : ModGL τ K) * p⁻¹ with hn
  have hddef : q * b * q⁻¹ = n * c⁻¹ * n⁻¹ := by
    rw [← hω]
    simp only [hn, hcdef]
    group
  have haL : a ∈ parabolicLevi τ K J := hπL S
  have hbL : b ∈ parabolicLevi τ K J := hπL T
  have hcL : c ∈ parabolicLevi τ K J := mul_mem (mul_mem hpL haL) (inv_mem hpL)
  have hdL0 : q * b * q⁻¹ ∈ parabolicLevi τ K J := mul_mem (mul_mem hqL hbL) (inv_mem hqL)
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
  have hdL : n * c⁻¹ * n⁻¹ ∈ parabolicLevi τ K J := by
    rw [← hddef]; exact hdL0
  let X : G := ⟨x, hxA⟩
  let Y : G := ⟨y, hyA⟩
  let C : G := ⟨c, hAdj hcL⟩
  let N : G := ⟨n, hnA⟩
  refine mem_commutatorSet_of_parabolic ((parabolicRadical τ K J).subgroupOf G)
    ((oppRadical τ K J).subgroupOf G) g ⟨k, X, C, N * C⁻¹ * N⁻¹, N, Y, hx, hy, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have : ((k * g * k⁻¹ : G) : ModGL τ K) = x * (c * (n * c⁻¹ * n⁻¹)) * y := by
      rw [hkgu, ← hddef, hcd, hc, hd]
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
    have h2 : b * (q⁻¹ * (y' : ModGL τ K) * q) = (q⁻¹ * (y' : ModGL τ K) * q) * b := by
      have e1 : b * (q⁻¹ * (y' : ModGL τ K) * q) =
          q⁻¹ * ((q * b * q⁻¹) * (y' : ModGL τ K)) * q := by group
      have e2 : (q⁻¹ * (y' : ModGL τ K) * q) * b =
          q⁻¹ * ((y' : ModGL τ K) * (q * b * q⁻¹)) * q := by group
      rw [e1, e2, h1]
    have h4 := hfpfR _ hy'' h2
    apply Subtype.ext
    have : (y' : ModGL τ K) = q * (q⁻¹ * (y' : ModGL τ K) * q) * q⁻¹ := by group
    rw [this, h4]; simp

end CFSG.LeanEval.Ore.ExcResidue
