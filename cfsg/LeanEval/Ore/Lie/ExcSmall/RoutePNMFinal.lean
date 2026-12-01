module

public import LeanEval.Ore.Lie.ExcSmall.RoutePNMStubs
public import LeanEval.Ore.Lie.ExcSmall.LeviInstNM

/-!
# Route P, non-maximal Levi: pointwise theorem and assembly (piece 5)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.Chev
  CFSG.TauCetiBridge.BigCell

variable {τ : Tag} {K : Type} [Field K]

theorem nm_act_supported (ρ : (Fin τ.rank → ℤ) →+ ℤ) (z : ModGL τ K) (lam : Kˣ)
    (hl : ∀ i : Label τ, (z : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      ((lam ^ ρ (labelWt τ i) : Kˣ) : K) • Finsupp.single i 1) (e : ℤ) {x : RootModule τ K}
    (hx : x ∈ Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = e}) :
    (z : Module.End K (RootModule τ K)) x = ((lam ^ e : Kˣ) : K) • x := by
  classical
  have hx' : x = ∑ a ∈ x.support, (Finsupp.single a (x a) : RootModule τ K) :=
    (Finsupp.sum_single x).symm
  have e1 : (z : Module.End K (RootModule τ K)) x =
      ∑ a ∈ x.support, (z : Module.End K (RootModule τ K)) (Finsupp.single a (x a)) := by
    rw [← map_sum, ← hx']
  have e2 : ((lam ^ e : Kˣ) : K) • x =
      ∑ a ∈ x.support, ((lam ^ e : Kˣ) : K) • (Finsupp.single a (x a) : RootModule τ K) := by
    rw [← Finset.smul_sum, ← hx']
  rw [e1, e2]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hae : ρ (labelWt τ a) = e := hx ha
  have : (Finsupp.single a (x a) : RootModule τ K) = x a • Finsupp.single a 1 := by simp
  rw [this, map_smul, hl a, hae, smul_comm]

/-- A level torus element is central in the Levi. -/
theorem levelTorus_commute_nm (J : Set (Fin τ.rank)) (ρ : (Fin τ.rank → ℤ) →+ ℤ)
    (hρJ : ∀ i ∈ J, ρ (Pi.single i 1) = 0) (lam : Kˣ) {z b : ModGL τ K}
    (hl : ∀ i : Label τ, (z : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      ((lam ^ ρ (labelWt τ i) : Kˣ) : K) • Finsupp.single i 1)
    (hb : b ∈ parabolicLevi τ K J) : z * b = b * z := by
  apply Units.ext
  apply Finsupp.lhom_ext
  intro b0 c
  have hx0 : (Finsupp.single b0 c : RootModule τ K) ∈
      Finsupp.supported K K {a : Label τ | ρ (labelWt τ a) = ρ (labelWt τ b0)} :=
    Finsupp.single_mem_supported K c rfl
  have hbx := Fpf.levi_preserves_rho J ρ hρJ hb _ hx0
  simp only [Units.val_mul, Module.End.mul_apply]
  rw [nm_act_supported ρ z lam hl _ hbx, nm_act_supported ρ z lam hl _ hx0, map_smul]

theorem routeNM_mem_commutatorSet (J : Set (Fin τ.rank))
    (ρ : (Fin τ.rank → ℤ) →+ ℤ) (hρJ : ∀ i ∈ J, ρ (Pi.single i 1) = 0) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, 1 ≤ ρ α ∧ ρ α ≤ m)
    [Finite K] (hK : 4 ≤ Nat.card K)
    (hlevi : ∀ {v u : ModGL τ K}, v ∈ negLeviUnipotent τ K J → u ∈ parabolicLeviUnipotent τ K J →
      ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K J ∧ n ∈ parabolicLevi τ K J ∧
        (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
        v * u = b₁ * (n * b₁⁻¹ * n⁻¹))
    (lam : Kˣ) (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1)
    (z : ModGL τ K) (hzT : z ∈ torusGroup τ K)
    (hz : ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α →
      (z : Module.End K (RootModule τ K)) (rootVec τ K α) = ((lam ^ ρ α : Kˣ) : K) • rootVec τ K α)
    (hzh : ∀ j, (z : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j)
    (g : adjointGroup τ K)
    (hgauss : ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ u ∈ posUnipotent τ K,
      ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * u) :
    g ∈ commutatorSet (adjointGroup τ K) := by
  classical
  haveI : Finite (ModGL τ K) := finite_modGL
  obtain ⟨k, v, hv, u, hu, hkgu⟩ := hgauss
  obtain ⟨x, hx, vl, hvl, rfl⟩ := negUnipotent_split J hv
  obtain ⟨ul, hul, y, hy, rfl⟩ := posUnipotent_split J hu
  obtain ⟨b1, n, hb1, hn, hbu, hfac⟩ := hlevi hvl hul
  set c : ModGL τ K := z * b1 with hc
  set d : ModGL τ K := n * c⁻¹ * n⁻¹ with hd
  have hzL : z ∈ parabolicLevi τ K J := torusGroup_le_parabolicLevi J hzT
  have hcL : c ∈ parabolicLevi τ K J := mul_mem hzL hb1
  have hdL : d ∈ parabolicLevi τ K J := mul_mem (mul_mem hn (inv_mem hcL)) (inv_mem hn)
  have hm'L : b1 * n * b1⁻¹ ∈ parabolicLevi τ K J := mul_mem (mul_mem hb1 hn) (inv_mem hb1)
  have hzm : z * (b1 * n * b1⁻¹) = (b1 * n * b1⁻¹) * z := levelTorus_commute_nm J ρ hρJ lam (nm_hz_label ρ z lam hz hzh) hm'L
  have hzb : z * b1 = b1 * z := levelTorus_commute_nm J ρ hρJ lam (nm_hz_label ρ z lam hz hzh) hb1
  have hcd : c * d = b1 * (n * b1⁻¹ * n⁻¹) := by
    have h1 : z * (b1 * n * b1⁻¹) * z⁻¹ = b1 * n * b1⁻¹ := by rw [hzm]; group
    calc c * d = (z * (b1 * n * b1⁻¹) * z⁻¹) * n⁻¹ := by simp only [hc, hd]; group
      _ = b1 * (n * b1⁻¹ * n⁻¹) := by rw [h1]; group
  have hAdj : ∀ {w : ModGL τ K}, w ∈ parabolicLevi τ K J → w ∈ adjointGroup τ K := fun hw =>
    parabolicLevi_le_adjointGroup τ K J hw
  have hxA : x ∈ adjointGroup τ K := rootSpan_le_adjointGroup K _ hx
  have hyA : y ∈ adjointGroup τ K := rootSpan_le_adjointGroup K _ hy
  have hNr : parabolicLevi τ K J ≤ Subgroup.normalizer (parabolicRadical τ K J : Set (ModGL τ K)) :=
    (parabolicLevi_le_parabolicSubgroup J).trans (parabolicSubgroup_le_normalizer_parabolicRadical J)
  have hNo := parabolicLevi_le_normalizer_oppRadical (τ := τ) (K := K) J
  -- lifting to `adjointGroup`
  let G := adjointGroup τ K
  have norm_lift : ∀ (H : Subgroup (ModGL τ K)) (a : G),
      (a : ModGL τ K) ∈ Subgroup.normalizer (H : Set (ModGL τ K)) →
      a ∈ Subgroup.normalizer ((H.subgroupOf G : Subgroup G) : Set G) := by
    intro H a ha
    rw [Subgroup.mem_normalizer_iff] at ha ⊢
    intro h
    exact ha (h : ModGL τ K)
  let X : G := ⟨x, hxA⟩
  let Y : G := ⟨y, hyA⟩
  let C : G := ⟨c, hAdj hcL⟩
  let N : G := ⟨n, hAdj hn⟩
  refine mem_commutatorSet_of_parabolic ((parabolicRadical τ K J).subgroupOf G)
    ((oppRadical τ K J).subgroupOf G) g ⟨k, X, C, N * C⁻¹ * N⁻¹, N, Y, hx, hy, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have : ((k * g * k⁻¹ : G) : ModGL τ K) = x * (c * d) * y := by
      rw [hkgu, hcd, show x * vl * (ul * y) = x * (vl * ul) * y by group, hfac]
    simpa using this
  · exact norm_lift _ C (hNo hcL)
  · exact norm_lift _ _ (hNr hdL)
  · intro z' hz' hcz
    have h1 : c * (z' : ModGL τ K) = (z' : ModGL τ K) * c := congrArg Subtype.val hcz
    have := oppRadical_fpf_nm J ρ hρJ m hm z b1 lam hz hzh hb1 hbu hlam (z' : ModGL τ K) hz' h1
    exact Subtype.ext this
  · intro y' hy' hdy
    have h1 : d * (y' : ModGL τ K) = (y' : ModGL τ K) * d := congrArg Subtype.val hdy
    have hy'' : n⁻¹ * (y' : ModGL τ K) * n ∈ parabolicRadical τ K J := by
      have := (Subgroup.mem_normalizer_iff.1 (inv_mem (hNr hn)) (y' : ModGL τ K)).1 hy'
      simpa using this
    have h2 : c * (n⁻¹ * (y' : ModGL τ K) * n) = (n⁻¹ * (y' : ModGL τ K) * n) * c := by
      have h3 : c⁻¹ * (n⁻¹ * (y' : ModGL τ K) * n) = (n⁻¹ * (y' : ModGL τ K) * n) * c⁻¹ := by
        have : c⁻¹ * (n⁻¹ * (y' : ModGL τ K) * n) =
            n⁻¹ * (d * (y' : ModGL τ K)) * n := by simp only [hd]; group
        rw [this, h1]; simp only [hd]; group
      calc c * (n⁻¹ * (y' : ModGL τ K) * n)
          = c * (n⁻¹ * (y' : ModGL τ K) * n) * c⁻¹ * c := by group
        _ = c * (c⁻¹ * (n⁻¹ * (y' : ModGL τ K) * n)) * c := by
            rw [h3]; group
        _ = (n⁻¹ * (y' : ModGL τ K) * n) * c := by group
    have h4 := radical_fpf_nm J ρ hρJ m hm z b1 lam hz hzh hb1 hbu hlam _ hy'' h2
    apply Subtype.ext
    have : (y' : ModGL τ K) = n * (n⁻¹ * (y' : ModGL τ K) * n) * n⁻¹ := by group
    rw [this, h4]; simp


/-- **Piece 5.** -/
theorem routeNM_adjointQuotient (τ : Tag) (h : τ = .E6 ∨ τ = .E7) (K : Type) [Field K] [Finite K]
    (hK : nmGood τ (Nat.card K)) :
    commutatorSet (AdjointQuotient τ K) = Set.univ := by
  classical
  have hK5 : 5 ≤ Nat.card K := by
    rcases h with rfl | rfl <;> simp only [nmGood] at hK <;> omega
  have hK4 : 4 ≤ Nat.card K := by omega
  obtain ⟨lam, hlam, z, hzT, hzh, hz⟩ := nm_levelTorus τ hK
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup τ K)
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient τ K) = 1 := (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨k₁, hk₁⟩ := exists_conj_bigCellDet_ne_all K g hgc
    have hg1 : k₁ * g * k₁⁻¹ ∉ Subgroup.center (adjointGroup τ K) := fun h => hgc (by
      have := (inferInstance : (Subgroup.center (adjointGroup τ K)).Normal).conj_mem _ h k₁⁻¹
      simpa [mul_assoc] using this)
    obtain ⟨k₂, cm, cp, a, hs, he⟩ : ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K)
        (a : Fin τ.rank → Kˣ), SimpleNe cp ∧ bigCellMat cm a cp =
        natMat τ K ((k * (k₁ * g * k₁⁻¹) * k⁻¹ : adjointGroup τ K).1 :
          Module.End K (RootModule τ K)) := by
      rcases h with rfl | rfl <;>
        exact h2_simplyLaced_five _ (by decide) K hK5 _ hg1 hk₁
    obtain ⟨k₃, cm', cp', hh1⟩ := h1_explicit K hK5 _ cm cp a hs he
    obtain ⟨v, hv, u, hu, e⟩ := mem_neg_mul_pos_of_bigCellMat (g := (((k₃ * k₂ * k₁) * g *
      (k₃ * k₂ * k₁)⁻¹ : adjointGroup τ K)).1) cm' cp' (by simpa [mul_assoc] using hh1)
    have hgauss : ∃ k : adjointGroup τ K, ∃ v ∈ negUnipotent τ K, ∃ u ∈ posUnipotent τ K,
        ((k * g * k⁻¹ : adjointGroup τ K) : ModGL τ K) = v * u := ⟨_, v, hv, u, hu, e⟩
    have hcomm := routeNM_mem_commutatorSet (τ := τ) (nmJ τ) (nmDegHom τ)
      (fun i hi => nmDeg_single τ i hi) (nmM τ) (nmDeg_spec τ h) hK4 (fun hv hu => levi_nm τ h hK4 hv hu) lam hlam z hzT
      (fun {β} hβ => hz hβ) hzh g hgauss
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcSmall
