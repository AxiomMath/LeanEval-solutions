module

public import LeanEval.Ore.Lie.ExcSmall.ParabolicEG
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpf
public import LeanEval.Ore.Lie.ExcSmall.LevelTorus
public import LeanEval.Ore.Lie.ExcSmall.LeviDefs
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalOpposite
public import CFSG.LieType.Chevalley.WeylRootTransport
public import CFSG.LieType.Chevalley.SylowOpposition

/-!
# Route P assembly: torus-free Ellers–Gordeev step in `adjointGroup τ K`

Given a Gauss decomposition `k g k⁻¹ = v * u` (`v ∈ negUnipotent`, `u ∈ posUnipotent`) and a
level torus element `z` with `ord λ > m`, `g` is a commutator in `adjointGroup τ K`.
See `tasks/exc_small_plan.md` §3.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- `U = U_L · Q`. -/
theorem posUnipotent_split (J : Set (Fin τ.rank)) {u : ModGL τ K} (hu : u ∈ posUnipotent τ K) :
    ∃ ul ∈ parabolicLeviUnipotent τ K J, ∃ y ∈ parabolicRadical τ K J, u = ul * y := by
  have hB := (parabolic_root_radical_Levi_factors τ K J).2.2.2.2.2.2.2.1
  have huB : u ∈ (borelGroup τ K : Set (ModGL τ K)) :=
    (le_sup_right : posUnipotent τ K ≤ torusGroup τ K ⊔ posUnipotent τ K) hu
  rw [hB] at huB
  obtain ⟨q, hq, tl, htl, rfl⟩ := Set.mem_mul.1 huB
  obtain ⟨t, ht, ul, hul, rfl⟩ := Set.mem_mul.1 htl
  have hqU := parabolicRadical_le_posUnipotent J hq
  have hulU := parabolicLeviUnipotent_le_posUnipotent J hul
  have htU : t ∈ posUnipotent τ K := by
    have : t = q⁻¹ * (q * (t * ul)) * ul⁻¹ := by group
    rw [this]
    exact mul_mem (mul_mem (inv_mem hqU) hu) (inv_mem hulU)
  have ht1 : t = 1 := by
    have h : t ∈ torusGroup τ K ⊓ posUnipotent τ K := Subgroup.mem_inf.2 ⟨ht, htU⟩
    rw [(triangular_borel_structure.{0, 0} τ K).2.2.2.1, Subgroup.mem_bot] at h
    exact h
  subst ht1
  have hN := parabolicSubgroup_le_normalizer_parabolicRadical (K := K) J
    (posUnipotent_le_parabolicSubgroup J hulU)
  refine ⟨ul, hul, ul⁻¹ * q * ul, ?_, by group⟩
  have := (Subgroup.mem_normalizer_iff.1 (inv_mem hN) q).1 hq
  simpa [mul_assoc] using this

/-- the longest-element data: `δ` is an involution. -/
theorem longest_delta_invol {w₀ : WeylGroup τ} {δ : Fin τ.rank → Fin τ.rank}
    (hδ : ∀ i, w₀ • (Pi.single i 1 : Fin τ.rank → ℤ) = -Pi.single (δ i) 1) (hsq : w₀ * w₀ = 1)
    (i : Fin τ.rank) : δ (δ i) = i := by
  have h1 := hδ (δ i)
  have h2 : w₀ • (w₀ • (Pi.single i 1 : Fin τ.rank → ℤ)) = Pi.single i 1 := by
    rw [smul_smul, hsq, one_smul]
  rw [hδ i, smul_neg, h1, neg_neg] at h2
  exact CFSG.LieType.Chevalley.single_injective_one h2

theorem longest_coord {w₀ : WeylGroup τ} {δ : Fin τ.rank → Fin τ.rank}
    (hδ : ∀ i, w₀ • (Pi.single i 1 : Fin τ.rank → ℤ) = -Pi.single (δ i) 1)
    (hinj : Function.Injective δ) (α : Fin τ.rank → ℤ) (k : Fin τ.rank) :
    (w₀ • α) (δ k) = - α k := by
  rw [CFSG.LieType.Chevalley.smul_eq_sum_smul_single, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [Pi.smul_apply, hδ k]; simp
  · intro j _ hjk
    rw [Pi.smul_apply, hδ j]
    simp [Pi.single_apply, hinj.eq_iff, hjk]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- `U⁻ = Q⁻ · U⁻_L`. -/
theorem negUnipotent_split (J : Set (Fin τ.rank)) {v : ModGL τ K} (hv : v ∈ negUnipotent τ K) :
    ∃ x ∈ oppRadical τ K J, ∃ vl ∈ negLeviUnipotent τ K J, v = x * vl := by
  obtain ⟨w₀, δ, hinj, hδ, hsq, h₀⟩ := CFSG.LieType.Chevalley.EvenOddRadical.exists_longest τ
  set n := canonicalRep (coxeterSystem τ) K w₀ with hn
  have hT := (CFSG.LieType.Chevalley.canonical_weyl_root_transport τ K).1 w₀
  have hdd := longest_delta_invol hδ hsq
  have hneg : negUnipotent τ K = (posUnipotent τ K).map (MulAut.conj n).toMonoidHom := by
    unfold posUnipotent negUnipotent
    rw [hT _ (by intro _ hα; exact hα.1)]
    congr 1
    ext β
    constructor
    · rintro ⟨hr, hb⟩
      refine ⟨w₀ • β, ⟨IsRoot.smul hr w₀, ?_⟩, by show w₀ • (w₀ • β) = β; rw [smul_smul, hsq, one_smul]⟩
      have := h₀ (-β) (IsRoot.neg hr) (by rw [height_neg]; omega)
      rw [smul_neg, height_neg] at this
      omega
    · rintro ⟨α, ⟨hr, hp⟩, rfl⟩
      exact ⟨IsRoot.smul hr w₀, h₀ α hr hp⟩
  have hv' : v⁻¹ ∈ negUnipotent τ K := inv_mem hv
  rw [hneg] at hv'
  obtain ⟨u, hu, hvu⟩ := hv'
  obtain ⟨ul, hul, y, hy, rfl⟩ := posUnipotent_split (δ '' J) hu
  have hQ : n * y * n⁻¹ ∈ oppRadical τ K J := by
    have h1 : n * y * n⁻¹ ∈ (parabolicRadical τ K (δ '' J)).map (MulAut.conj n).toMonoidHom :=
      ⟨y, hy, by simp⟩
    rw [parabolicRadical, hT _ (by intro _ hα; exact hα.1.1)] at h1
    refine rootSpan_mono ?_ h1
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨γ, hγ, hγβ⟩ := CFSG.LieType.Chevalley.EvenOddRadical.parabolicRadicalRoots_subset_longest
      hinj hδ hsq h₀ J hβ
    have : w₀ • β = γ := by rw [← hγβ, smul_smul, hsq, one_smul]
    show w₀ • β ∈ {α | _}
    rw [this]
    exact ⟨CFSG.LieType.Chevalley.EvenOddRadical.isRoot_of_mem_oppRadicalRoots hγ, hγ⟩
  have hL : n * ul * n⁻¹ ∈ negLeviUnipotent τ K J := by
    have h1 : n * ul * n⁻¹ ∈
        (parabolicLeviUnipotent τ K (δ '' J)).map (MulAut.conj n).toMonoidHom :=
      ⟨ul, hul, by simp⟩
    rw [parabolicLeviUnipotent, hT _ (by intro _ hα; exact hα.2.1)] at h1
    refine rootSpan_mono ?_ h1
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨⟨hroot, hzero⟩, -, hpos⟩ := hα
    have hwr := IsRoot.smul hroot w₀
    beta_reduce
    refine ⟨IsRoot.smul hroot w₀, ⟨⟨IsRoot.neg hwr, fun i hi => ?_⟩, IsRoot.neg hwr, ?_⟩⟩
    · rw [Pi.neg_apply]
      have h2 := longest_coord hδ hinj α (δ i)
      rw [hdd i] at h2
      have h3 : α (δ i) = 0 := hzero _ (fun ⟨j, hj, hji⟩ => hi (hinj hji ▸ hj))
      rw [h2, h3]; simp
    · have := h₀ α hroot hpos
      rw [height_neg]; omega
  have hvinv : v⁻¹ = (n * ul * n⁻¹) * (n * y * n⁻¹) := by
    rw [← hvu]; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  refine ⟨(n * y * n⁻¹)⁻¹, inv_mem hQ, (n * ul * n⁻¹)⁻¹, inv_mem hL, ?_⟩
  rw [← mul_inv_rev, ← hvinv, inv_inv]

/-- A level torus element is central in the Levi. -/
theorem levelTorus_commute (J : Set (Fin τ.rank)) (lam : Kˣ) {z b : ModGL τ K}
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    (hb : b ∈ parabolicLevi τ K J) : z * b = b * z := by
  apply Units.ext
  apply Finsupp.lhom_ext
  intro b0 c
  have hx0 : (Finsupp.single b0 c : RootModule τ K) ∈
      parabolicGraded τ K J (parabolicDegree τ J (labelWt τ b0)) := by
    rw [parabolicGraded_eq_supported]
    exact Finsupp.single_mem_supported K c rfl
  have hbx := parabolicLevi_preserves hb _ hx0
  simp only [Units.val_mul, Module.End.mul_apply]
  rw [hz _ _ hbx, hz _ _ hx0, map_smul]

/-- Route P, pointwise. -/
theorem routeP_mem_commutatorSet (J : Set (Fin τ.rank)) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    [Finite K] (hK : 4 ≤ Nat.card K)
    (hlevi : ∀ {v u : ModGL τ K}, v ∈ negLeviUnipotent τ K J → u ∈ parabolicLeviUnipotent τ K J →
      ∃ b₁ n : ModGL τ K, b₁ ∈ parabolicLevi τ K J ∧ n ∈ parabolicLevi τ K J ∧
        (∃ N : ℕ, ((b₁ : Module.End K (RootModule τ K)) - 1) ^ N = 0) ∧
        v * u = b₁ * (n * b₁⁻¹ * n⁻¹))
    (lam : Kˣ) (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1)
    (z : ModGL τ K) (hzT : z ∈ torusGroup τ K)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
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
  have hzm : z * (b1 * n * b1⁻¹) = (b1 * n * b1⁻¹) * z := levelTorus_commute J lam hz hm'L
  have hzb : z * b1 = b1 * z := levelTorus_commute J lam hz hb1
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
    have := oppRadical_fpf J m hm z b1 lam hz hb1 hbu hlam (z' : ModGL τ K) hz' h1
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
    have h4 := radical_fpf J m hm z b1 lam hz hb1 hbu hlam _ hy'' h2
    apply Subtype.ext
    have : (y' : ModGL τ K) = n * (n⁻¹ * (y' : ModGL τ K) * n) * n⁻¹ := by group
    rw [this, h4]; simp

end CFSG.LeanEval.Ore.ExcSmall
