module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2LeviT
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2FixAAux

/-!
# `ree4_h2` P4b: the S-step formula
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.SectionRank.LargeRee CFSG.LeanEval.Ore.Ree4 CFSG.LieType.Ree.LargeReeInvolution

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem sz_gauss_reeYS_aux (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ YG : Subgroup (reeFixed ReeTag.F4 K m), YG = reeYS m K ∧ YG ≤ reeF4V m K ∧
      ∀ x ∈ blockX (K := K) m 1, x ≠ 1 → ∃ y0 ∈ YG, ∀ y ∈ YG, y ≠ y0 →
        ∃ y' ∈ YG, ∃ h ∈ reeTorusPart ReeTag.F4 K m, ∃ x' ∈ blockX (K := K) m 1,
          x * y = y' * h * x' := by
  have hK' : Nat.card K = ReeTag.F4.prime ^ (2 * m + 1) := hK
  set n : reeFixed ReeTag.F4 K m := relNrepHom K m (blockGen 1) with hndef
  set X : Subgroup (reeFixed ReeTag.F4 K m) := blockX (K := K) m 1 with hXdef
  have hnn : n * n = 1 := relNrepHom_blockGen_mul_self 1
  have hn : n⁻¹ = n := inv_eq_of_mul_eq_one_right hnn
  have hnc : (n : adjointGroup ReeTag.F4.tag K) =
      nrep ReeTag.F4.tag K (ReeTag.F4.blockElt (fi 1)) := coe_relNrepHom_blockGen_one
  have hTX : ∀ t ∈ reeTorusPart ReeTag.F4 K m, ∀ x ∈ X, t * x * t⁻¹ ∈ X := fun t ht x hx =>
    conj_mem_Uminus_of_mem_H ht hx
  have hnT : ∀ t ∈ reeTorusPart ReeTag.F4 K m, n * t * n ∈ reeTorusPart ReeTag.F4 K m := by
    intro t ht
    have e : n * t * n = n * t * n⁻¹ := by rw [hn]
    rw [e]
    show ((n : adjointGroup ReeTag.F4.tag K) * (t : adjointGroup ReeTag.F4.tag K) * (n : adjointGroup ReeTag.F4.tag K)⁻¹) ∈ (nativeData ReeTag.F4.tag K).H
    rw [hnc]
    exact nrep_conj_mem_H (K := K) (t := ReeTag.F4) (ReeTag.F4.blockElt (fi 1)) ht
  have hcells : ∀ x ∈ X, (∃ t ∈ reeTorusPart ReeTag.F4 K m, ∃ y ∈ X, n * x * n = t * y) ∨
      ∃ t ∈ reeTorusPart ReeTag.F4 K m, ∃ y ∈ X, ∃ y' ∈ X, n * x * n = t * y * n * y' := by
    intro x hx
    have hle := reeTorusSub_le_reeTorusPart hK' (j := fi 1) fi_one_mem_longSet
    rcases rankOneCells_one hm hK' x hx with ⟨t, ht, y, hy, h⟩ | ⟨t, ht, y, hy, y', hy', h⟩
    · exact Or.inl ⟨t, hle ht, y, hy, h⟩
    · exact Or.inr ⟨t, hle ht, y, hy, y', hy', h⟩
  have hexcl : ∀ u ∈ X, ∀ t ∈ reeTorusPart ReeTag.F4 K m, ∀ y ∈ X, n * u * n = t * y → u = 1 := by
    intro u hu t ht y hy h
    have h1 : (n : adjointGroup ReeTag.F4.tag K) * u * (n : adjointGroup ReeTag.F4.tag K)⁻¹ =
        t * y := by
      have e : n * u * n = n * u * n⁻¹ := by rw [hn]
      rw [e] at h
      have := congrArg Subtype.val h
      simpa using this
    have hB : (n : adjointGroup ReeTag.F4.tag K) * u * (n : adjointGroup ReeTag.F4.tag K)⁻¹ ∈
        (nativeData ReeTag.F4.tag K).B ⊓ Uneg ReeTag.F4.tag K := by
      refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
      · rw [h1]
        exact mul_mem ((nativeData ReeTag.F4.tag K).H_le_B ht)
          ((nativeData ReeTag.F4.tag K).U_le_B (Uminus_le_U _ _ _ hy))
      · rw [hnc]
        exact nrep_conj_mem_Uneg hu
    rw [nativeData_B_inf_Uneg, Subgroup.mem_bot, conj_eq_one_iff] at hB
    exact Subtype.ext hB
  refine ⟨X.map (MulAut.conj n).toMonoidHom, rfl, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    set r := reeLongRep ReeTag.F4 K m with hr
    refine ⟨r⁻¹ * (n * u * n⁻¹) * r, ?_, by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]
      rw [← hr]; group⟩
    have hy : ((n * u * n⁻¹ : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) ∈
        Uneg ReeTag.F4.tag K := by
      have e : ((n * u * n⁻¹ : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) =
          (n : adjointGroup ReeTag.F4.tag K) * u * (n : adjointGroup ReeTag.F4.tag K)⁻¹ := rfl
      rw [e, hnc]
      exact nrep_conj_mem_Uneg hu
    exact longRep_inv_conj_mem_U hy
  · intro x hx hx1
    obtain ⟨y0', hy0', hy0⟩ := sz_gauss_abstract X (reeTorusPart ReeTag.F4 K m) n hnn hTX hnT
      hcells hexcl hx hx1
    refine ⟨n * y0' * n⁻¹, ⟨y0', hy0', rfl⟩, ?_⟩
    rintro _ ⟨y2, hy2, rfl⟩ hne
    obtain ⟨w, hw, h, hh, x', hx', e⟩ := hy0 y2 hy2 (fun h => hne (by simp [h]))
    refine ⟨n * w * n⁻¹, ⟨w, hw, rfl⟩, h, hh, x', hx', ?_⟩
    simpa [hn] using e

theorem sz_gauss_reeYS (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    reeYS m K ≤ reeF4V m K ∧
      ∀ x ∈ blockX (K := K) m 1, x ≠ 1 → ∃ y0 ∈ reeYS m K, ∀ y ∈ reeYS m K, y ≠ y0 →
        ∃ y' ∈ reeYS m K, ∃ h ∈ reeTorusPart ReeTag.F4 K m, ∃ x' ∈ blockX (K := K) m 1,
          x * y = y' * h * x' := by
  obtain ⟨YG, rfl, h⟩ := sz_gauss_reeYS_aux hm hK
  exact h

theorem exists_miss_one {α : Type*} [DecidableEq α] (Y : Finset α) (y0 : α) (hy0 : y0 ∈ Y)
    (f : α → α) (hf : ∀ y ∈ Y, y ≠ y0 → f y ∈ Y) (hinj : Set.InjOn f (Y.erase y0 : Set α)) :
    ∃ y₁ ∈ Y, ∀ y' ∈ Y, y' ≠ y₁ → ∃ y ∈ Y, y ≠ y0 ∧ f y = y' := by
  set I := (Y.erase y0).image f with hI
  have hIY : I ⊆ Y := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact hf y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
  have hcard : I.card + 1 = Y.card := by
    rw [hI, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hy0]
    have : 0 < Y.card := Finset.card_pos.2 ⟨y0, hy0⟩
    omega
  have h1 : (Y \ I).card = 1 := by
    rw [Finset.card_sdiff_of_subset hIY]; omega
  obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.1 h1
  have hy₁' : y₁ ∈ Y \ I := by rw [hy₁]; exact Finset.mem_singleton_self _
  refine ⟨y₁, (Finset.mem_sdiff.1 hy₁').1, fun y' hy' hne => ?_⟩
  by_contra hcon
  have : y' ∈ Y \ I := Finset.mem_sdiff.2 ⟨hy', fun hmem => hcon (by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hmem
    exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy, rfl⟩)⟩
  rw [hy₁, Finset.mem_singleton] at this
  exact hne this

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

omit hK in
theorem V_meet_B {v : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K)
    (hB : (v : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).B) : v = 1 := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hv
  have hu' : (u : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).U := hu
  have e : (((MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom u : reeFixed ReeTag.F4 K m) :
      adjointGroup ReeTag.F4.tag K) =
      nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) * u *
      (nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord))⁻¹ := rfl
  rw [e] at hB
  have := eq_one_of_nrep_longWord_conj_mem_B hu' hB
  have hu1 : u = 1 := Subtype.ext this
  simp [hu1]

omit hK in
theorem torusX_mem_B {h x : reeFixed ReeTag.F4 K m} (hh : h ∈ reeTorusPart ReeTag.F4 K m)
    (hx : x ∈ blockX (K := K) m 1) :
    ((h * x : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) ∈
      (nativeData ReeTag.F4.tag K).B := by
  have h1 : (h : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).H := hh
  have h2 : (x : adjointGroup ReeTag.F4.tag K) ∈ (nativeData ReeTag.F4.tag K).U :=
    UminusFixed_le_reeUnipPart _ hx
  exact mul_mem ((nativeData ReeTag.F4.tag K).H_le_B h1) ((nativeData ReeTag.F4.tag K).U_le_B h2)

/-- **P4b, the S-step formula.** -/
theorem ree4_stepS (hm : 1 ≤ m)
    {V T U y₀ n q X : reeFixed ReeTag.F4 K m}
    (hy₀ : y₀ ∈ reeYS m K) (hn : n ∈ negS hK (m := m)) (hV : V = y₀ * n)
    (hT : T ∈ reeTorusPart ReeTag.F4 K m) (hq : q ∈ radS hK)
    (hX : X ∈ blockX (K := K) m 1) (hU : U = q * X) :
    ∃ y₁ ∈ reeYS m K, ∀ y' ∈ reeYS m K, y' ≠ y₁ →
      ∃ kk V'' T'' h x' : reeFixed ReeTag.F4 K m, V'' ∈ reeF4V m K ∧
        T'' ∈ reeTorusPart ReeTag.F4 K m ∧ h ∈ reeTorusPart ReeTag.F4 K m ∧
        x' ∈ blockX (K := K) m 1 ∧
        kk * (V * T * U) * kk⁻¹ = V'' * T'' * ((h⁻¹ * (y'⁻¹ * q * y') * h) * x') := by
  classical
  obtain ⟨hYV, hsz⟩ := sz_gauss_reeYS hm hK
  have hnV : n ∈ reeF4V m K :=
    Subgroup.map_mono (radS_le_unip hK) hn
  -- the algebra, given `X y = y' h x'`
  have core : ∀ y y' h x' : reeFixed ReeTag.F4 K m, y ∈ reeYS m K → y' ∈ reeYS m K →
      h ∈ reeTorusPart ReeTag.F4 K m → x' ∈ blockX (K := K) m 1 → X * y = y' * h * x' →
      ∃ kk V'' T'' h x' : reeFixed ReeTag.F4 K m, V'' ∈ reeF4V m K ∧
        T'' ∈ reeTorusPart ReeTag.F4 K m ∧ h ∈ reeTorusPart ReeTag.F4 K m ∧
        x' ∈ blockX (K := K) m 1 ∧
        kk * (V * T * U) * kk⁻¹ = V'' * T'' * ((h⁻¹ * (y'⁻¹ * q * y') * h) * x') := by
    intro y y' h x' hy hy' hh hx' hXy
    refine ⟨y⁻¹, y⁻¹ * y₀ * n * (T * y' * T⁻¹), T * h, h, x',
      mul_mem (mul_mem (hYV (mul_mem (inv_mem hy) hy₀)) hnV) (hYV (reeYS_conj_torus hK hT hy')),
      mul_mem hT hh, hh, hx', ?_⟩
    subst hV hU
    have e : X = y' * h * x' * y⁻¹ := by rw [← hXy]; group
    calc y⁻¹ * (y₀ * n * T * (q * X)) * y⁻¹⁻¹ = y⁻¹ * y₀ * n * T * q * (X * y) := by group
      _ = _ := by rw [hXy]; group
  by_cases hX1 : X = 1
  · refine ⟨1, one_mem _, fun y' hy' _ => ?_⟩
    exact core y' y' 1 1 hy' hy' (one_mem _) (one_mem _) (by rw [hX1]; group)
  · obtain ⟨y0, hy0, hall⟩ := hsz X hX hX1
    have H : ∀ y : reeFixed ReeTag.F4 K m, ∃ y' h x' : reeFixed ReeTag.F4 K m,
        y ∈ reeYS m K → y ≠ y0 → (y' ∈ reeYS m K ∧ h ∈ reeTorusPart ReeTag.F4 K m ∧
          x' ∈ blockX (K := K) m 1 ∧ X * y = y' * h * x') := by
      intro y
      by_cases hc : y ∈ reeYS m K ∧ y ≠ y0
      · obtain ⟨y', hy', h, hh, x', hx', e⟩ := hall y hc.1 hc.2
        exact ⟨y', h, x', fun _ _ => ⟨hy', hh, hx', e⟩⟩
      · exact ⟨1, 1, 1, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    choose f g w hspec using H
    let Yf : Finset (reeFixed ReeTag.F4 K m) := (reeYS m K : Set _).toFinite.toFinset
    have hYf : ∀ z, z ∈ Yf ↔ z ∈ reeYS m K := fun z => by simp [Yf]
    obtain ⟨y₁, hy₁, hmiss⟩ := exists_miss_one Yf y0 ((hYf _).2 hy0) f
      (fun y hy hne => (hYf _).2 (hspec y ((hYf _).1 hy) hne).1) (by
        intro y1 h1 y2 h2 heq
        have h1' := Finset.mem_coe.1 h1
        have h2' := Finset.mem_coe.1 h2
        obtain ⟨hy1, hyne1⟩ := (Finset.mem_erase.1 h1')
        obtain ⟨hy2, hyne2⟩ := (Finset.mem_erase.1 h2')
        obtain ⟨-, hg1, hw1, e1⟩ := hspec y1 ((hYf _).1 hyne1) hy1
        obtain ⟨-, hg2, hw2, e2⟩ := hspec y2 ((hYf _).1 hyne2) hy2
        rw [heq] at e1
        have hy1Y := (hYf _).1 hyne1
        have hy2Y := (hYf _).1 hyne2
        have key : y1⁻¹ * y2 = (g y1 * w y1)⁻¹ * (g y2 * w y2) := by
          have : X = f y2 * g y1 * w y1 * y1⁻¹ := by rw [← e1]; group
          rw [this] at e2
          have e3 : g y1 * w y1 * y1⁻¹ * y2 = g y2 * w y2 := by
            apply mul_left_cancel (a := f y2)
            simpa only [mul_assoc] using e2
          calc y1⁻¹ * y2 = (g y1 * w y1)⁻¹ * (g y1 * w y1 * y1⁻¹ * y2) := by group
            _ = _ := by rw [e3]
        have hB : ((y1⁻¹ * y2 : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) ∈
            (nativeData ReeTag.F4.tag K).B := by
          rw [key]
          exact mul_mem (inv_mem (torusX_mem_B hg1 hw1)) (torusX_mem_B hg2 hw2)
        have := V_meet_B (hYV (mul_mem (inv_mem hy1Y) hy2Y)) hB
        exact inv_mul_eq_one.1 this)
    refine ⟨y₁, (hYf _).1 hy₁, fun y' hy' hne => ?_⟩
    obtain ⟨y, hyY, hyne, rfl⟩ := hmiss y' ((hYf _).2 hy') hne
    obtain ⟨hf, hg, hw, e⟩ := hspec y ((hYf _).1 hyY) hyne
    exact core y (f y) (g y) (w y) ((hYf _).1 hyY) hf hg hw e

/-- `X_S ≤ radA`: elements of `X_S` have `x 0 = 0`. -/
theorem blockX_le_radA {x : reeFixed ReeTag.F4 K m} (hx : x ∈ blockX (K := K) m 1) :
    x ∈ radA hK := by
  rw [radA_iff]
  have h : reeFixedEmb K m x ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ := by
    rw [← map_UminusFixed]
    exact Subgroup.mem_map_of_mem _ hx
  refine Subgroup.mem_inf.2 ⟨?_, (Subgroup.mem_inf.1 h).2⟩
  refine rootSpan_mono ?_ (Subgroup.mem_inf.1 h).1
  intro α hα
  rw [ReeTag.mem_fixedOrbitRoots] at hα
  obtain ⟨⟨hroot, hpos⟩, hsupp⟩ := hα
  rw [ReeTag.mem_fixedOrbitComplementRoots_iff]
  refine ⟨hroot, hpos, ?_⟩
  have hne : ∃ i, α i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : α = 0 := funext hcon
    subst this
    simp [height] at hpos
  obtain ⟨i, hi⟩ := hne
  have hiS : i ∈ ReeTag.F4.fixedOrbitSet ⟨1, by decide⟩ := by
    by_contra hc; exact hi (hsupp i hc)
  refine ⟨i, ?_, hi⟩
  rw [(ReeTag.mem_fixedOrbitSet (t := ReeTag.F4) ⟨1, by decide⟩ i).1 hiS]
  decide

/-- Coordinate `x 0` of the output of the S-step: `c₀(h⁻¹ q' h · x') = ε · c₀(q')`. -/
theorem stepS_c0 {h x' : reeFixed ReeTag.F4 K m} (hh : h ∈ reeTorusPart ReeTag.F4 K m)
    (hx' : x' ∈ blockX (K := K) m 1) :
    ∃ ε : Kˣ, ∀ z : Fin 12 → K, HasC0 hK ((h⁻¹ * ucElt hK z * h) * x') ((ε : K) * z 0) := by
  obtain ⟨e, he, -⟩ := uc_conj_torus (m := m) (K := K) hK
  obtain ⟨u, v, huv⟩ := he h⁻¹ (inv_mem hh)
  obtain ⟨xx, rfl, hxx⟩ := blockX_le_radA hK hx'
  refine ⟨u ^ (e 0).1 * v ^ (e 0).2, fun z => ?_⟩
  refine ⟨mulCoord m (fun k => (u : K) ^ (e k).1 * (v : K) ^ (e k).2 * z k) xx, ?_, ?_⟩
  · rw [← ucElt_mul, ← huv z]; simp
  · rw [ree4_c0_mul, hxx]; simp

end CFSG.LeanEval.Ore
