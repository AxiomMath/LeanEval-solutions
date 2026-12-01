module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2LeviT
public import CFSG.LieType.Chevalley.ParabolicRadicalsOpposite
public import CFSG.LieType.Chevalley.RightBruhatMultiplication
public import CFSG.LieType.Chevalley.WeylRootTransport

/-!
# Negative radicals: Levi normalisation (L3a/L3b)

`negA = w₀ radA w₀⁻¹`, `negS = w₀ radS w₀⁻¹`, identified with `rootSpan(-radical roots) ⊓ Γ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.SectionRank.LargeRee CFSG.LeanEval.Ore

section Generic

variable {τ : Tag} {R : Type} [Field R]

/-- Conjugation by the inverse of a canonical representative. -/
theorem map_conj_inv_rootSpan (w : WeylGroup τ) {S : Set (Fin τ.rank → ℤ)}
    (hS : ∀ α ∈ S, IsRoot τ α) :
    (rootSpan τ R S).map (MulAut.conj (canonicalRep (coxeterSystem τ) R w)⁻¹).toMonoidHom =
      rootSpan τ R ((fun α => w⁻¹ • α) '' S) := by
  obtain ⟨k, hk, hkc⟩ := canonicalRep_inv_eq (K := R) w
  rw [hkc]
  have e : (MulAut.conj (k * canonicalRep (coxeterSystem τ) R w⁻¹)).toMonoidHom =
      (MulAut.conj k).toMonoidHom.comp
        (MulAut.conj (canonicalRep (coxeterSystem τ) R w⁻¹)).toMonoidHom := by
    ext g; simp [MulAut.conj_apply, mul_assoc]
  rw [e, ← Subgroup.map_map, (canonical_weyl_root_transport τ R).1 w⁻¹ S hS]
  exact map_conj_eq_of_mem_normalizer
    (torusGroup_le_normalizer_rootSpan (by rintro _ ⟨a, ha, rfl⟩; exact IsRoot.smul (hS a ha) _) hk)

end Generic

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem w0_smul_root {α : Fin ReeTag.F4.tag.rank → ℤ} (hα : IsRoot ReeTag.F4.tag α) :
    ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) • α = -α :=
  congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 (⟨α, hα⟩ : Root ReeTag.F4.tag))

theorem w0_inv_smul_root {α : Fin ReeTag.F4.tag.rank → ℤ} (hα : IsRoot ReeTag.F4.tag α) :
    ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord)⁻¹ • α = -α := by
  have h := w0_smul_root (IsRoot.neg hα)
  rw [neg_neg] at h
  calc ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord)⁻¹ • α =
      ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord)⁻¹ •
        (((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) • -α) := by rw [h]
    _ = -α := inv_smul_smul _ _


/-- Ambient negative radical `rootSpan(-radical roots) ⊓ Γ`. -/
abbrev NegRad (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    (j : Fin ReeTag.F4.fixedOrbitCount) : Subgroup (ModGL ReeTag.F4.tag K) :=
  rootSpan ReeTag.F4.tag K (Neg.neg '' ReeTag.F4.fixedOrbitComplementRoots j) ⊓
    ReeTag.F4.reeGamma K m

theorem compl_roots_isRoot (j : Fin ReeTag.F4.fixedOrbitCount) :
    ∀ α ∈ ReeTag.F4.fixedOrbitComplementRoots j, IsRoot ReeTag.F4.tag α :=
  fun _ h => (ReeTag.mem_fixedOrbitComplementRoots_iff.1 h).1

theorem emb_longRep :
    reeFixedEmb K m (reeLongRep ReeTag.F4 K m) =
      canonicalRep (coxeterSystem ReeTag.F4.tag) K
        ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) := rfl

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem map_conj_w0_compl (j : Fin ReeTag.F4.fixedOrbitCount) :
    (ReeTag.F4.reeFixedOrbitComplementUnipotent K m j).map
      (MulAut.conj (reeFixedEmb K m (reeLongRep ReeTag.F4 K m))).toMonoidHom = NegRad m K j := by
  have hn : reeFixedEmb K m (reeLongRep ReeTag.F4 K m) ∈ ReeTag.F4.reeGamma K m :=
    emb_mem_reeGamma hK _
  rw [ReeTag.reeFixedOrbitComplementUnipotent, Subgroup.map_inf_eq _ _ _ (MulAut.conj _).injective,
    emb_longRep, (canonical_weyl_root_transport ReeTag.F4.tag K).1 _ _ (compl_roots_isRoot j)]
  rw [emb_longRep] at hn
  rw [map_conj_eq_of_mem_normalizer (Subgroup.le_normalizer hn)]
  congr 2
  exact Set.image_congr fun α hα => w0_smul_root (compl_roots_isRoot j α hα)

theorem levi_normalizes_negrad (j : Fin ReeTag.F4.fixedOrbitCount) :
    parabolicLevi ReeTag.F4.tag K (ReeTag.F4.fixedOrbitSet j) ≤ Subgroup.normalizer
      (rootSpan ReeTag.F4.tag K (Neg.neg '' ReeTag.F4.fixedOrbitComplementRoots j) :
        Set (ModGL ReeTag.F4.tag K)) := by
  have h := parabolicLevi_le_normalizer_opposite (τ := ReeTag.F4.tag) (k := K)
    (w₀ := (coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord) (δ := id)
    (fun i => by rw [w0_smul_root (isRoot_single ReeTag.F4.tag i)]; rfl)
    (ReeTag.F4.fixedOrbitSet j)
  rw [Set.image_id] at h
  have e : (parabolicRadical ReeTag.F4.tag K (ReeTag.F4.fixedOrbitSet j)).map
      (MulAut.conj (canonicalRep (coxeterSystem ReeTag.F4.tag) K
        ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord))⁻¹).toMonoidHom =
      rootSpan ReeTag.F4.tag K (Neg.neg '' ReeTag.F4.fixedOrbitComplementRoots j) := by
    show (rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots j)).map _ = _
    rw [map_conj_inv_rootSpan _ (compl_roots_isRoot j)]
    congr 1
    exact Set.image_congr fun α hα => w0_inv_smul_root (compl_roots_isRoot j α hα)
  rw [e] at h
  exact h

/-- Transport of a membership criterion through conjugation by `w₀`. -/
theorem mem_map_conj_w0_iff (H : Subgroup (reeFixed ReeTag.F4 K m))
    (C : Subgroup (ModGL ReeTag.F4.tag K))
    (hHC : ∀ g, g ∈ H ↔ reeFixedEmb K m g ∈ C) (g : reeFixed ReeTag.F4 K m) :
    g ∈ H.map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom ↔
      reeFixedEmb K m g ∈ C.map (MulAut.conj (reeFixedEmb K m (reeLongRep ReeTag.F4 K m))).toMonoidHom := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨reeFixedEmb K m q, (hHC q).1 hq, by simp [MulAut.conj_apply]⟩
  · rintro ⟨c, hc, hcg⟩
    set w := reeLongRep ReeTag.F4 K m
    have hg' : w⁻¹ * g * w ∈ H := by
      rw [hHC]
      have : reeFixedEmb K m (w⁻¹ * g * w) = c := by
        simp only [map_mul, map_inv]
        have : reeFixedEmb K m g = reeFixedEmb K m w * c * (reeFixedEmb K m w)⁻¹ := by
          simpa [MulAut.conj_apply] using hcg.symm
        rw [this]; group
      rw [this]; exact hc
    exact ⟨_, hg', by
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply]; group⟩


theorem negA_iff (g : reeFixed ReeTag.F4 K m) :
    g ∈ negA hK (m := m) ↔ reeFixedEmb K m g ∈ NegRad m K ⟨0, by decide⟩ := by
  unfold negA
  rw [mem_map_conj_w0_iff hK (radA hK) (Compl0 m K) (radA_iff hK) g, map_conj_w0_compl hK]

theorem negS_iff (g : reeFixed ReeTag.F4 K m) :
    g ∈ negS hK (m := m) ↔ reeFixedEmb K m g ∈ NegRad m K ⟨1, by decide⟩ := by
  unfold negS
  rw [mem_map_conj_w0_iff hK (radS hK) (Compl1 m K) (radS_iff hK) g, map_conj_w0_compl hK]

theorem emb_reeUA_mem_levi (b : K) :
    reeFixedEmb K m (reeUA hK b) ∈ parabolicLevi ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitSet ⟨0, by decide⟩) := by
  have e : reeFixedEmb K m (reeUA hK b) = sylowA m K b := by
    rw [← sylowVec_single_zero]; exact ucElt_val hK _
  rw [e]
  exact parabolicLeviUnipotent_le_parabolicLevi _ (Subgroup.mem_inf.1 (sylowA_mem_orb0 hK b)).1

/-- **(L3b)** `U_A` normalises `negA`. -/
theorem negA_conj_UA (b : K) {n : reeFixed ReeTag.F4 K m} (hn : n ∈ negA hK (m := m)) :
    reeUA hK b * n * (reeUA hK b)⁻¹ ∈ negA hK (m := m) := by
  rw [negA_iff] at hn ⊢
  have hnorm := levi_normalizes_negrad hK (m := m) ⟨0, by decide⟩ (emb_reeUA_mem_levi hK b)
  rw [map_mul, map_mul, map_inv]
  exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_normalizer_iff.1 hnorm _).1 (Subgroup.mem_inf.1 hn).1,
    mul_mem (mul_mem (emb_mem_reeGamma hK _) (emb_mem_reeGamma hK _))
      (inv_mem (emb_mem_reeGamma hK _))⟩

/-- **(L3b)** `Y_S` normalises `negS`. -/
theorem negS_conj_YS {y n : reeFixed ReeTag.F4 K m} (hy : y ∈ reeYS m K)
    (hn : n ∈ negS hK (m := m)) : y * n * y⁻¹ ∈ negS hK (m := m) := by
  rw [negS_iff] at hn ⊢
  have hnorm := levi_normalizes_negrad hK (m := m) ⟨1, by decide⟩ (emb_reeYS_mem_levi hK hy)
  rw [map_mul, map_mul, map_inv]
  exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_normalizer_iff.1 hnorm _).1 (Subgroup.mem_inf.1 hn).1,
    mul_mem (mul_mem (emb_mem_reeGamma hK _) (emb_mem_reeGamma hK _))
      (inv_mem (emb_mem_reeGamma hK _))⟩


omit hK in
theorem orb_roots_isRoot (j : Fin ReeTag.F4.fixedOrbitCount) :
    ∀ α ∈ ReeTag.F4.fixedOrbitRoots j, IsRoot ReeTag.F4.tag α :=
  fun _ h => (ReeTag.mem_fixedOrbitRoots_iff.1 h).1

omit hK in
theorem map_conj_orb (w : WeylGroup ReeTag.F4.tag)
    (hw : canonicalRep (coxeterSystem ReeTag.F4.tag) K w ∈ ReeTag.F4.reeGamma K m)
    (j : Fin ReeTag.F4.fixedOrbitCount)
    (him : (fun α => w • α) '' ReeTag.F4.fixedOrbitRoots j =
      Neg.neg '' ReeTag.F4.fixedOrbitRoots j) :
    (ReeTag.F4.reeFixedOrbitUnipotent K m j).map
      (MulAut.conj (canonicalRep (coxeterSystem ReeTag.F4.tag) K w)).toMonoidHom =
    rootSpan ReeTag.F4.tag K (Neg.neg '' ReeTag.F4.fixedOrbitRoots j) ⊓ ReeTag.F4.reeGamma K m := by
  have hΓm : (ReeTag.F4.reeGamma K m).map
      (MulAut.conj (canonicalRep (coxeterSystem ReeTag.F4.tag) K w)).toMonoidHom =
      ReeTag.F4.reeGamma K m := map_conj_eq_of_mem_normalizer (Subgroup.le_normalizer hw)
  rw [ReeTag.reeFixedOrbitUnipotent, Subgroup.map_inf_eq _ _ _ (MulAut.conj _).injective,
    (canonical_weyl_root_transport ReeTag.F4.tag K).1 _ _ (orb_roots_isRoot j), him, hΓm]

omit hK in
theorem map_emb_map_conj (H : Subgroup (reeFixed ReeTag.F4 K m)) (a : reeFixed ReeTag.F4 K m) :
    (H.map (MulAut.conj a).toMonoidHom).map (reeFixedEmb K m) =
      (H.map (reeFixedEmb K m)).map (MulAut.conj (reeFixedEmb K m a)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1

omit hK in
theorem emb_blockX (m : ℕ) :
    (blockX (K := K) m 1).map (reeFixedEmb K m) =
      ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ := map_UminusFixed ⟨1, by decide⟩

/-- `Y_S = n X_S n⁻¹ = w₀ X_S w₀⁻¹` as subgroups. -/
theorem reeYS_eq : reeYS m K =
    (blockX (K := K) m 1).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom := by
  apply Subgroup.map_injective (reeFixedEmb_injective (K := K) (a := m))
  unfold reeYS
  rw [map_emb_map_conj, map_emb_map_conj, emb_blockX, reeFixedEmb_relNrepHom_one, emb_longRep]
  have hΓ : ∀ w : WeylGroup ReeTag.F4.tag, w ∈ ReeTag.F4.relWeylRee →
      canonicalRep (coxeterSystem ReeTag.F4.tag) K w ∈ ReeTag.F4.reeGamma K m := fun w hw =>
    (ReeTag.canonicalRep_mem_reeFixedMonomial ReeTag.F4 K m hw).2
  rw [map_conj_orb (m := m) _ (hΓ _ (ReeTag.fixedOrbitElement_mem _)) _ (ReeTag.image_fixedOrbitRoots _),
    map_conj_orb (m := m) _ (emb_longRep (K := K) (m := m) ▸ emb_mem_reeGamma hK _) _ ?_]
  exact Set.image_congr fun α hα => w0_smul_root (orb_roots_isRoot _ α hα)

theorem XS_mem_blockX (t s : K) : reeXS hK t s ∈ blockX (K := K) m 1 := by
  have h : reeFixedEmb K m (reeXS hK t s) ∈ (blockX (K := K) m 1).map (reeFixedEmb K m) := by
    rw [emb_blockX]
    have e : reeFixedEmb K m (reeXS hK t s) = sylowB m K t s := by
      rw [← sylowVec_single12]; exact ucElt_val hK _
    rw [e]; exact sylowB_mem_orb1 hK t s
  obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.1 h
  rwa [← reeFixedEmb_injective hxe]

/-- **(L3a, orbit S)** `V = Y_S · negS`. -/
theorem V_eq_YS_mul {v : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) :
    ∃ y ∈ reeYS m K, ∃ n ∈ negS hK (m := m), v = y * n := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hv
  obtain ⟨q, hq, t, s, rfl⟩ := unip_eq_radS_mul hK hu
  have hX : reeXS hK t s ∈ reeUnipPart ReeTag.F4 K m := ucElt_mem_unip hK _
  have hq' : (reeXS hK t s)⁻¹ * q * reeXS hK t s ∈ radS hK := by
    have := radS_normal hK (inv_mem hX) hq
    simpa using this
  set w := reeLongRep ReeTag.F4 K m with hw
  refine ⟨w * reeXS hK t s * w⁻¹, ?_, w * ((reeXS hK t s)⁻¹ * q * reeXS hK t s) * w⁻¹,
    Subgroup.mem_map.2 ⟨_, hq', rfl⟩, ?_⟩
  · rw [reeYS_eq hK]
    exact Subgroup.mem_map.2 ⟨reeXS hK t s, XS_mem_blockX hK t s, rfl⟩
  · simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, reeXS]
    group

end CFSG.LeanEval.Ore.Ree4
