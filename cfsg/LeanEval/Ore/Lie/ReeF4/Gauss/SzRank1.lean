module

public import LeanEval.Ore.Lie.ReeF4.Gauss.SzAbstract
public import LeanEval.Ore.Lie.ReeF4.Gauss.Defs0
public import CFSG.LocalAnalysis.SectionRank.LargeRee.SuzukiData

/-!
# Suzuki-type rank-one Gauss step for `²F₄`

For the relative simple orbit `{α₂,α₃}`: `X = blockX m 1` (the Sz-type root group, order `|K|²`),
`Y = n X n⁻¹ ⊆ V`, `n = relNrepHom (blockGen 1)`.  For each `x ∈ X \ 1` there is exactly one
`y₀ ∈ Y` with `x y₀` outside `Y · H · X`; every other `y ∈ Y` has `x y = y' h x'`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- `Uneg` conjugated by the inverse of the long-element representative lies in `U`. -/
theorem longRep_inv_conj_mem_U {x : adjointGroup ReeTag.F4.tag K} (hx : x ∈ Uneg ReeTag.F4.tag K) :
    (nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord))⁻¹ * x *
      nrep ReeTag.F4.tag K ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) ∈
      (nativeData ReeTag.F4.tag K).U := by
  set w₀ := (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord with hw₀def
  have hw0 : ∀ α : Root ReeTag.F4.tag, (w₀ • α).1 = -α.1 := fun α =>
    congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 α)
  obtain ⟨n, hn, hφ⟩ : ∃ n : monomialGroup ReeTag.F4.tag K,
      (n : adjointGroup ReeTag.F4.tag K) = nrep ReeTag.F4.tag K w₀ ∧
      weylHom ReeTag.F4.tag K n = w₀ := ⟨_, rfl, weylHom_nrep _ K w₀⟩
  have hinv : ∀ α : Root ReeTag.F4.tag, weylHom ReeTag.F4.tag K n⁻¹ • α = -α := fun α => by
    rw [map_inv, hφ]
    apply Subtype.ext
    have := hw0 (w₀⁻¹ • α)
    rw [smul_inv_smul] at this
    change (w₀⁻¹ • α).1 = -α.1
    rw [this, neg_neg]
  have := RootGroupData.conj_mem_iSup_of_smul (D := nativeData ReeTag.F4.tag K) n⁻¹
    (S := fun α => height α.1 < 0) (T := fun α => (rootCombinatorics ReeTag.F4.tag).pos α)
    (fun α hα => by
      have h1 := congrArg Subtype.val (hinv α)
      change 0 < height (weylHom ReeTag.F4.tag K n⁻¹ • α).1
      rw [show (weylHom ReeTag.F4.tag K n⁻¹ • α).1 = -α.1 from h1]
      have hα' : height α.1 < 0 := hα
      have : height (-α.1) = - height α.1 := by simp [height, Finset.sum_neg_distrib]
      omega) hx
  have e : (nrep ReeTag.F4.tag K w₀)⁻¹ * x * nrep ReeTag.F4.tag K w₀ =
      ((n⁻¹ : monomialGroup ReeTag.F4.tag K) : adjointGroup ReeTag.F4.tag K) * x *
        ((n⁻¹ : monomialGroup ReeTag.F4.tag K) : adjointGroup ReeTag.F4.tag K)⁻¹ := by
    rw [← hn]; simp
  rw [e]
  exact this

/-- **Sz-type rank-one Gauss step** (group-level form).  `X = blockX m 1` is the root group of the
relative simple orbit `{α₂,α₃}` (order `|K|²`, inside `U`), `Y = n X n⁻¹ ⊆ V` its opposite.
For `x ∈ X \ 1` exactly one `y₀ ∈ Y` is bad; every other `y ∈ Y` gives `x y = y' h x'`
with `y' ∈ Y`, `h` in the torus, `x' ∈ X`. -/
theorem sz_gauss_reeF4_blockX (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ YG : Subgroup (reeFixed ReeTag.F4 K m), YG ≤ reeF4V m K ∧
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
  refine ⟨X.map (MulAut.conj n).toMonoidHom, ?_, ?_⟩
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

theorem sz_gauss_reeF4 (hm : 1 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ XG YG : Subgroup (reeFixed ReeTag.F4 K m),
      XG ≤ reeUnipPart ReeTag.F4 K m ∧ YG ≤ reeF4V m K ∧
      ∀ x ∈ XG, x ≠ 1 → ∃ y0 ∈ YG, ∀ y ∈ YG, y ≠ y0 →
        ∃ y' ∈ YG, ∃ h ∈ reeTorusPart ReeTag.F4 K m, ∃ x' ∈ XG, x * y = y' * h * x' := by
  obtain ⟨YG, hY, h⟩ := sz_gauss_reeF4_blockX hm hK
  exact ⟨blockX (K := K) m 1, YG, UminusFixed_le_reeUnipPart _, hY, h⟩

end CFSG.LeanEval.Ore
