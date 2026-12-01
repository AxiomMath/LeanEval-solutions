module

public import LeanEval.Ore.Lie.ReeF4.Gauss.RoutePAbs
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import LeanEval.Ore.Lie.ReeF4.Gauss.TorusAct
public import LeanEval.Ore.Lie.ReeF4.Gauss.Steps
public import LeanEval.Ore.Lie.ReeF4.Gauss.RoutePQ
public import LeanEval.Ore.Lie.ReeF4.Gauss.L1Main
public import LeanEval.Ore.Lie.ReeF4.Gauss.Q3Aux

/-!
# ²F₄(8): Route P concrete inputs [all sorried]   (tasks/ree4_routeP.md)

`Γ = reeFixed F4 K 1`, `|K| = 8`.  Maximal parabolic `P₁` with Levi `Z₁ · L'`, `L' = ⟨X₁, Y₁⟩ ≅ SL₂(8)`
(`X₁ = ucElt (single 0 ·)`, `Y₁ = reeF4Y`), radical `Q = {ucElt x | x 0 = 0}`, `Qm = w₀ Q w₀⁻¹`,
`Z₁` the order-7 subgroup of the torus fixing `X₁`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.LieType.Ree.LargeReeCover

variable {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- The radical `Q` of the parabolic `P₁`: unipotent elements with vanishing coordinate 0. -/
@[expose] def reeQ (hK : Nat.card K = 2 ^ (2 * 1 + 1)) : Subgroup (reeFixed ReeTag.F4 K 1) :=
  Subgroup.closure {g | ∃ x : Fin 12 → K, x 0 = 0 ∧ g = ucElt hK x}

/-- The opposite radical. -/
@[expose] def reeQm (hK : Nat.card K = 2 ^ (2 * 1 + 1)) : Subgroup (reeFixed ReeTag.F4 K 1) :=
  (reeQ hK).map (MulAut.conj (reeLongRep ReeTag.F4 K 1)).toMonoidHom

/-- The derived Levi `L' = ⟨X₁, Y₁⟩ ≅ SL₂(8)`. -/
@[expose] def reeLp (hK : Nat.card K = 2 ^ (2 * 1 + 1)) : Subgroup (reeFixed ReeTag.F4 K 1) :=
  Subgroup.closure (Set.range (fun b : K => ucElt hK (Pi.single 0 b)) ∪
    Set.range (fun c : K => reeF4Y hK c))

theorem reeQ_eq_radA (hK : Nat.card K = 2 ^ (2 * 1 + 1)) : reeQ hK = radA hK := by
  apply le_antisymm
  · refine Subgroup.closure_le _ |>.2 ?_
    rintro g ⟨x, hx, rfl⟩
    exact ⟨x, rfl, hx⟩
  · rintro g ⟨x, rfl, hx⟩
    exact Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- **(Q1)** `Q` is exactly the set of such elements, finite subgroup, and `U = X₁ · Q`. -/
theorem reeQ_mem_iff (hK : Nat.card K = 2 ^ (2 * 1 + 1)) (g : reeFixed ReeTag.F4 K 1) :
    g ∈ reeQ hK ↔ ∃ x : Fin 12 → K, x 0 = 0 ∧ g = ucElt hK x := by
  rw [reeQ_eq_radA]
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, hx⟩

theorem unip_eq_X1_mul_Q (hK : Nat.card K = 2 ^ (2 * 1 + 1)) {u : reeFixed ReeTag.F4 K 1}
    (hu : u ∈ reeUnipPart ReeTag.F4 K 1) :
    ∃ b : K, ∃ q ∈ reeQ hK, u = ucElt hK (Pi.single 0 b) * q := by
  obtain ⟨q, hq, b, rfl⟩ := unip_eq_radA_mul hK hu
  have hX : ucElt hK (Pi.single 0 b : Fin 12 → K) ∈ reeUnipPart ReeTag.F4 K 1 :=
    ucElt_mem_unip hK _
  refine ⟨b, (ucElt hK (Pi.single 0 b))⁻¹ * q * ucElt hK (Pi.single 0 b), ?_, by group⟩
  rw [reeQ_eq_radA]
  have := radA_normal hK (inv_mem hX) hq
  simpa using this

/-- **(Q2)** `L'` normalises `Q` and `Qm` (for `Qm`: also `w₀` normalises `L'`). -/
theorem reeLp_normalizes (hK : Nat.card K = 2 ^ (2 * 1 + 1)) :
    (∀ l ∈ reeLp hK, l ∈ Subgroup.normalizer (reeQ hK : Set (reeFixed ReeTag.F4 K 1))) ∧
    (∀ l ∈ reeLp hK, l ∈ Subgroup.normalizer (reeQm hK : Set (reeFixed ReeTag.F4 K 1))) := by
  have hle : ∀ (H : Subgroup (reeFixed ReeTag.F4 K 1)),
      (∀ b : K, ucElt hK (Pi.single 0 b) ∈ Subgroup.normalizer (H : Set _)) →
      (∀ c : K, reeF4Y hK c ∈ Subgroup.normalizer (H : Set _)) →
      ∀ l ∈ reeLp hK, l ∈ Subgroup.normalizer (H : Set (reeFixed ReeTag.F4 K 1)) := by
    intro H hX hY l hl
    refine (Subgroup.closure_le (Subgroup.normalizer (H : Set _))).2 ?_ hl
    rintro g (⟨b, rfl⟩ | ⟨c, rfl⟩)
    · exact hX b
    · exact hY c
  constructor
  · refine hle _ (fun b => ?_) (fun c => ?_)
    · refine mem_normalizer_of_conj_le fun q hq => ?_
      rw [reeQ_eq_radA] at hq ⊢
      exact radA_normal hK (ucElt_mem_unip hK _) hq
    · refine mem_normalizer_of_conj_le fun q hq => ?_
      rw [reeQ_eq_radA] at hq ⊢
      exact radA_conj_Y hK c hq
  · have hQm : ∀ q ∈ radA hK, reeLongRep ReeTag.F4 K 1 * q * (reeLongRep ReeTag.F4 K 1)⁻¹ ∈
        reeQm hK := fun q hq =>
      Subgroup.mem_map.2 ⟨q, by rw [reeQ_eq_radA]; exact hq, rfl⟩
    have hQm' : ∀ g, g ∈ reeQm hK → ∃ q ∈ radA hK,
        g = reeLongRep ReeTag.F4 K 1 * q * (reeLongRep ReeTag.F4 K 1)⁻¹ := by
      intro g hg
      obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.1 hg
      exact ⟨q, by rwa [reeQ_eq_radA] at hq, rfl⟩
    refine hle _ (fun b => ?_) (fun c => ?_)
    · refine mem_normalizer_of_conj_le fun g hg => ?_
      obtain ⟨q, hq, rfl⟩ := hQm' g hg
      have h1 := radA_conj_Y hK b hq
      have e : ucElt hK (Pi.single 0 b) * (reeLongRep ReeTag.F4 K 1 * q *
          (reeLongRep ReeTag.F4 K 1)⁻¹) * (ucElt hK (Pi.single 0 b))⁻¹ =
          reeLongRep ReeTag.F4 K 1 * (reeF4Y hK b * q * (reeF4Y hK b)⁻¹) *
            (reeLongRep ReeTag.F4 K 1)⁻¹ := by
        rw [← reeF4Y_eq_inv_conj hK b]; group
      rw [e]; exact hQm _ h1
    · refine mem_normalizer_of_conj_le fun g hg => ?_
      obtain ⟨q, hq, rfl⟩ := hQm' g hg
      have h1 := radA_normal hK (ucElt_mem_unip hK (Pi.single 0 c)) hq
      have e : reeF4Y hK c * (reeLongRep ReeTag.F4 K 1 * q *
          (reeLongRep ReeTag.F4 K 1)⁻¹) * (reeF4Y hK c)⁻¹ =
          reeLongRep ReeTag.F4 K 1 * (ucElt hK (Pi.single 0 c) * q *
            (ucElt hK (Pi.single 0 c))⁻¹) * (reeLongRep ReeTag.F4 K 1)⁻¹ := by
        simp only [reeF4Y]; group
      rw [e]; exact hQm _ h1

/-- **(Q3)** the central torus element `z` of the Levi (order 7): commutes with `L'`, inverted by
`w₀`, every nontrivial power normalises and acts fixed-point-freely on `Q`, `Qm` (checked by the
weight table: for each `h ≠ 1` of the line fixing coordinate 0, all coordinates 1..11 have a
nontrivial character), and every torus element is `z^a · h` with `h ∈ L'`. -/
theorem exists_central_z (hK : Nat.card K = 2 ^ (2 * 1 + 1)) :
    ∃ z : reeFixed ReeTag.F4 K 1, z ∈ reeTorusPart ReeTag.F4 K 1 ∧ z ≠ 1 ∧ Odd (orderOf z) ∧
      (∀ l ∈ reeLp hK, z * l = l * z) ∧
      reeLongRep ReeTag.F4 K 1 * z * (reeLongRep ReeTag.F4 K 1)⁻¹ = z⁻¹ ∧
      (∀ e ∈ Subgroup.zpowers z, e ∈ Subgroup.normalizer (reeQ hK : Set _) ∧
        e ∈ Subgroup.normalizer (reeQm hK : Set _)) ∧
      (∀ e ∈ Subgroup.zpowers z, e ≠ 1 → ∀ y ∈ reeQ hK, e * y = y * e → y = 1) ∧
      (∀ e ∈ Subgroup.zpowers z, e ≠ 1 → ∀ y ∈ reeQm hK, e * y = y * e → y = 1) ∧
      (∀ t ∈ reeTorusPart ReeTag.F4 K 1, ∃ a : ℕ, ∃ h ∈ reeLp hK, t = z ^ a * h) := by
  classical
  obtain ⟨g, hg⟩ := Ree4A.exists_g7 hK
  obtain ⟨z, hzT, hzm0⟩ := Ree4A.exists_torus_elt (m := 1) hK (g ^ 3) (g ^ 6)
  have hzm : Ree4A.zmat z = torusPair 1 (g ^ 3, g ^ 6) := hzm0
  set w := reeLongRep ReeTag.F4 K 1 with hw
  have hw0 : w * z * w⁻¹ = z⁻¹ := Ree4A.q3_w0_conj_torus z hzT
  have hw0' : w⁻¹ * z * w = z⁻¹ := by
    have h1 : w⁻¹ * z⁻¹ * w = z := by rw [← hw0]; group
    calc w⁻¹ * z * w = (w⁻¹ * z⁻¹ * w)⁻¹ := by group
      _ = z⁻¹ := by rw [h1]
  have hnot : ∀ j : ℤ, z ^ j ≠ 1 → ¬ ((7 : ℤ) ∣ j) := fun j hj hd =>
    hj (Ree4A.zpow_eq_one_of_dvd hg hzm hd)
  have hwj : ∀ j : ℤ, w⁻¹ * z ^ j * w = z ^ (-j) := by
    intro j
    have := conj_zpow (a := w⁻¹) (b := z) (i := j)
    rw [inv_inv] at this
    rw [← this, hw0', zpow_neg, inv_zpow]
  -- commutation of `z^j` with `X`
  have hX : ∀ (j : ℤ) (b : K), z ^ j * ucElt hK (Pi.single 0 b) = ucElt hK (Pi.single 0 b) * z ^ j :=
    fun j b => Ree4A.comm_X hK hg hzm j b
  refine ⟨z, hzT, ?_, Ree4A.q3_orderOf_odd z hzT, ?_, hw0, ?_, ?_, ?_, ?_⟩
  · intro h1
    have hy : (ucElt hK (Pi.single 1 (1 : K)) : reeFixed ReeTag.F4 K 1) ∈ Ree4A.QS hK :=
      ⟨_, by simp, rfl⟩
    have := Ree4A.fpf_QS hK hg hzm (j := 1) (by norm_num) hy (by rw [h1]; simp)
    have h2 := ucElt_injective hK (this.trans (ucElt_zero hK).symm)
    have := congrFun h2 1
    simp at this
  · intro l hl
    have hle : reeLp hK ≤ Subgroup.centralizer {z} := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ (⟨b, rfl⟩ | ⟨c, rfl⟩)
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        simpa using hX 1 b
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        have hXi : h⁻¹ * ucElt hK (Pi.single 0 c) = ucElt hK (Pi.single 0 c) * h⁻¹ := by
          simpa using hX (-1) c
        show h * (w * ucElt hK (Pi.single 0 c) * w⁻¹) = (w * ucElt hK (Pi.single 0 c) * w⁻¹) * h
        have e1 : h * (w * ucElt hK (Pi.single 0 c) * w⁻¹) =
            w * (w⁻¹ * h * w) * ucElt hK (Pi.single 0 c) * w⁻¹ := by group
        have e2 : (w * ucElt hK (Pi.single 0 c) * w⁻¹) * h =
            w * ucElt hK (Pi.single 0 c) * (w⁻¹ * h * w) * w⁻¹ := by group
        rw [e1, e2, hw0', mul_assoc w h⁻¹, hXi]
        group
    have := Subgroup.mem_centralizer_iff.1 (hle hl) z (Set.mem_singleton z)
    exact this
  · intro e he
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
    refine ⟨Ree4A.normalizer_closure_QS hK hzm j, ?_⟩
    refine normalizer_map_conj w (z ^ j) (reeQ hK) (by rw [hwj, zpow_neg]) ?_
    rw [← zpow_neg]
    exact Ree4A.normalizer_closure_QS hK hzm (-j)
  · intro e he hne y hy hc
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
    obtain ⟨x, hx0, rfl⟩ := (reeQ_mem_iff hK y).1 hy
    exact Ree4A.fpf_QS hK hg hzm (hnot j hne) ⟨x, hx0, rfl⟩ hc
  · intro e he hne y hy hc
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
    obtain ⟨q, hq, rfl⟩ := hy
    have hq' : q ∈ Ree4A.QS hK := (reeQ_mem_iff hK q).1 hq
    have hcq : z ^ (-j) * q = q * z ^ (-j) := by
      have e1 : z ^ (-j) * q = w⁻¹ * (z ^ j * (w * q * w⁻¹)) * w := by
        rw [← hwj]; group
      have e2 : q * z ^ (-j) = w⁻¹ * ((w * q * w⁻¹) * z ^ j) * w := by
        rw [← hwj]; group
      rw [e1, e2]
      have hc' : z ^ j * (w * q * w⁻¹) = (w * q * w⁻¹) * z ^ j := hc
      rw [hc']
    have hnj : ¬ ((7 : ℤ) ∣ -j) := fun hd => hnot j hne (by simpa using hd)
    have := Ree4A.fpf_QS hK hg hzm hnj hq' hcq
    simp [this]
  · obtain ⟨H, hH1, hH2⟩ := rank_one_sl2_explicit (m := 1) hK
    have hH : ∀ u, Ree4A.zmat (H u) = torusPair 1 (sigmaUnit 1 u, 1) := fun u => by
      have := (hH1 u).2
      unfold Ree4A.zmat
      rw [this]
      exact Ree4A.A1Hom_HSL_pair _
    have hmem : ∀ ν : Kˣ, H ν ∈ reeLp hK := by
      intro ν
      have hν : 1 + 1 * ((ν : K) - 1) ≠ 0 := by simp
      have key := hH2 1 ((ν : K) - 1) hν
      have hU : Units.mk0 (1 + 1 * ((ν : K) - 1)) hν = ν := Units.ext (by simp)
      rw [hU] at key
      have hX1 : ucElt hK (Pi.single 0 (1 : K)) ∈ reeLp hK :=
        Subgroup.subset_closure (Or.inl ⟨1, rfl⟩)
      have hYc : reeF4Y hK ((ν : K) - 1) ∈ reeLp hK := Subgroup.subset_closure (Or.inr ⟨_, rfl⟩)
      have hY' : reeF4Y hK (((ν : K) - 1) / (1 + 1 * ((ν : K) - 1))) ∈ reeLp hK :=
        Subgroup.subset_closure (Or.inr ⟨_, rfl⟩)
      have hX' : ucElt hK (Pi.single 0 (1 / (1 + 1 * ((ν : K) - 1)))) ∈ reeLp hK :=
        Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
      have : H ν = (reeF4Y hK (((ν : K) - 1) / (1 + 1 * ((ν : K) - 1))))⁻¹ *
          (ucElt hK (Pi.single 0 (1 : K)) * reeF4Y hK ((ν : K) - 1)) *
          (ucElt hK (Pi.single 0 (1 / (1 + 1 * ((ν : K) - 1)))))⁻¹ := by
        rw [key]; group
      rw [this]
      exact mul_mem (mul_mem (inv_mem hY') (mul_mem hX1 hYc)) (inv_mem hX')
    intro t ht
    obtain ⟨a, ν, hν⟩ := Ree4A.decomp_torus hK hg hzm H hH ht
    exact ⟨a, H ν, hmem ν, hν⟩

/-- **(L1)** `L' ≅ SL₂(8)` is strongly real with a uniform class of involutions: every `ℓ ∈ L'` is
`i₁ i₂` with involutions `i₁, i₂ ∈ L'`, and any two involutions of `L'` are conjugate in `L'` and via
`w₀ ·`. -/
theorem reeLp_strongly_real (hK : Nat.card K = 2 ^ (2 * 1 + 1)) :
    ∀ l ∈ reeLp hK, ∃ i₁ i₂ : reeFixed ReeTag.F4 K 1, i₁ ∈ reeLp hK ∧ i₂ ∈ reeLp hK ∧
      i₁ * i₁ = 1 ∧ i₂ * i₂ = 1 ∧ l = i₁ * i₂ ∧
      (∃ n ∈ reeLp hK, n * i₁ * n⁻¹ = i₂) ∧
      (∃ n ∈ reeLp hK, reeLongRep ReeTag.F4 K 1 * n * i₁ * n⁻¹ * (reeLongRep ReeTag.F4 K 1)⁻¹ = i₂) := by
  intro l hl
  exact L1_main hK le_rfl (reeLp hK) rfl l hl

/-- **(B1)** `B = H · U` in the fixed group. -/
theorem reeBorel_torus_mul_unip {m : ℕ} {β : reeFixed ReeTag.F4 K m}
    (hβ : β ∈ reeBorelPart ReeTag.F4 K m) :
    ∃ t ∈ reeTorusPart ReeTag.F4 K m, ∃ u ∈ reeUnipPart ReeTag.F4 K m, β = t * u := by
  obtain ⟨s, hs, c, hc, h⟩ := exists_mul_of_mem_reeBorelPart m (inv_mem hβ)
  refine ⟨c⁻¹, inv_mem hc, s⁻¹, inv_mem hs, ?_⟩
  rw [← mul_inv_rev, ← h, inv_inv]

end CFSG.LeanEval.Ore
