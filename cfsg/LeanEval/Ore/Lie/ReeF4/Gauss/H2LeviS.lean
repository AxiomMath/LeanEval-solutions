module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Levi
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs

/-!
# Orbit `S = {α₂,α₃}`: `radS` is the corpus orbit complement `Compl_1`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag
  CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem idx_ne1 : ∀ i : Fin ReeTag.F4.tag.rank, (i.1 = 0 ∨ i.1 = 3) →
    ReeTag.F4.fixedOrbitIndex i ≠ (⟨1, by decide⟩ : Fin ReeTag.F4.fixedOrbitCount) := by
  decide +kernel

/-- Certificate roots outside the `{α₂,α₃}`-span are radical roots for the orbit `S`. -/
theorem cert_compl1 (r : ℕ)
    (hr : r ∈ ([24, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] :
      List ℕ)) :
    orbitCertRoot ReeTag.F4.tag r ∈ ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩ := by
  have hr' : 24 ≤ r ∧ r < 48 := by simp at hr; omega
  have h := orbitCertRoot_pos ⟨r - 24, by omega⟩
  have h24 : 24 + (r - 24) = r := by omega
  simp only [h24] at h
  rw [mem_fixedOrbitComplementRoots_iff]
  refine ⟨h.1, h.2, ?_⟩
  have key : ∀ r ∈ ([24, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
      47] : List ℕ),
      orbitCertRoot ReeTag.F4.tag r ⟨0, by decide⟩ ≠ 0 ∨
          orbitCertRoot ReeTag.F4.tag r ⟨3, by decide⟩ ≠ 0 := by
    decide +kernel
  rcases key r hr with h1 | h1
  · exact ⟨⟨0, by decide⟩, idx_ne1 _ (Or.inl rfl), h1⟩
  · exact ⟨⟨3, by decide⟩, idx_ne1 _ (Or.inr rfl), h1⟩

theorem cert_orb1 (r : ℕ) (hr : r = 25 ∨ r = 27 ∨ r = 28 ∨ r = 30) :
    orbitCertRoot ReeTag.F4.tag r ∈ ReeTag.F4.fixedOrbitRoots ⟨1, by decide⟩ := by
  have hr' : 24 ≤ r ∧ r < 48 := by omega
  have h := orbitCertRoot_pos ⟨r - 24, by omega⟩
  have h24 : 24 + (r - 24) = r := by omega
  simp only [h24] at h
  rw [ReeTag.mem_fixedOrbitRoots]
  refine ⟨⟨h.1, h.2⟩, ?_⟩
  have key : ∀ r ∈ ([25, 27, 28, 30] : List ℕ), ∀ i : Fin ReeTag.F4.tag.rank,
      ReeTag.F4.fixedOrbitIndex i ≠ (⟨1, by decide⟩ : Fin ReeTag.F4.fixedOrbitCount) →
        orbitCertRoot ReeTag.F4.tag r i = 0 := by
    decide +kernel
  intro i hi
  exact key r (by rcases hr with rfl | rfl | rfl | rfl <;> simp) i
    (fun he => hi ((ReeTag.mem_fixedOrbitSet (t := ReeTag.F4) ⟨1, by decide⟩ i).2 he))

theorem sylowB_zero : sylowB m K (0 : K) 0 = 1 := by
  simp [sylowB, sylowX, pinnedX_zero, largeReeSigma, zero_pow]

theorem sylowVec_single12 (b c : K) :
    sylowVec m K (Pi.single 1 b + Pi.single 2 c) = sylowB m K b c := by
  simp [sylowVec, sylowV, sylowA, sylowD, sylowF, sylowH, sylowJ, sylowK, sylowL, sylowX,
    pinnedX_zero, largeReeSigma, zero_pow, Pi.single_apply]

/-- The orbit-complement radical for `{α₂,α₃}` in the ambient group. -/
abbrev Compl1 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (ModGL ReeTag.F4.tag K) :=
  ReeTag.F4.reeFixedOrbitComplementUnipotent K m ⟨1, by decide⟩

theorem sylowX_mem_compl1 (r : ℕ)
    (hr : r ∈ ([24, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] :
      List ℕ)) (c : K) :
    sylowX K r c ∈
      rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) :=
  pinnedX_mem_rootSpan (cert_compl1 r hr) c

theorem sylowA_mem_span1 (b : K) : sylowA m K b ∈
    rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) :=
  mul_mem (sylowX_mem_compl1 24 (by simp) _) (sylowX_mem_compl1 33 (by simp) _)

theorem restS_mem (x : Fin 12 → K) :
    sylowD m K (x 3) (x 4) * sylowF m K (x 5) (x 6) * sylowH m K (x 7) (x 8) *
      sylowJ m K (x 9) * sylowK m K (x 10) * sylowL m K (x 11) ∈
      rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := by
  have h := fun r (hr : r ∈ ([24, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
      45, 46, 47] : List ℕ)) (c : K) => sylowX_mem_compl1 r hr c
  have hD : ∀ b c, sylowD m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 26 (by simp) _) (h 34 (by simp) _)) (h 36 (by simp) _))
      (h 39 (by simp) _)
  have hF : ∀ b c, sylowF m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 29 (by simp) _) (h 37 (by simp) _)) (h 43 (by simp) _))
      (h 46 (by simp) _)
  have hH : ∀ b c, sylowH m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 35 (by simp) _) (h 32 (by simp) _)) (h 44 (by simp) _))
      (h 47 (by simp) _)
  have hJ : ∀ b, sylowJ m K b ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := fun b =>
    mul_mem (h 31 (by simp) _) (h 40 (by simp) _)
  have hK' : ∀ b, sylowK m K b ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := fun b =>
    mul_mem (h 38 (by simp) _) (h 42 (by simp) _)
  have hL : ∀ b, sylowL m K b ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨1, by decide⟩) := fun b =>
    mul_mem (h 41 (by simp) _) (h 45 (by simp) _)
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hD _ _) (hF _ _)) (hH _ _)) (hJ _))
    (hK' _)) (hL _)


theorem sylowVec_eq_ABR (x : Fin 12 → K) :
    sylowVec m K x = sylowA m K (x 0) * (sylowB m K (x 1) (x 2) *
      (sylowD m K (x 3) (x 4) * sylowF m K (x 5) (x 6) * sylowH m K (x 7) (x 8) *
        sylowJ m K (x 9) * sylowK m K (x 10) * sylowL m K (x 11))) := by
  simp only [sylowVec, sylowV, mul_assoc]

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem sylowB_mem_orb1 (b c : K) :
    sylowB m K b c ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · have h := fun r (hr : r = 25 ∨ r = 27 ∨ r = 28 ∨ r = 30) (c : K) =>
      pinnedX_mem_rootSpan (cert_orb1 r hr) c
    exact mul_mem (mul_mem (mul_mem (h 25 (by simp) _) (h 27 (by simp) _)) (h 28 (by simp) _))
      (h 30 (by simp) _)
  · rw [← sylowVec_single12]
    exact sylowVec_mem_reeGamma hK _

theorem radS_iff (g : reeFixed ReeTag.F4 K m) :
    g ∈ radS hK ↔ reeFixedEmb K m g ∈ Compl1 m K := by
  constructor
  · rintro ⟨x, rfl, h1, h2⟩
    have e : reeFixedEmb K m (ucElt hK x) = sylowVec m K x := ucElt_val hK x
    rw [e]
    refine Subgroup.mem_inf.2 ⟨?_, sylowVec_mem_reeGamma hK x⟩
    rw [sylowVec_eq_ABR, h1, h2, sylowB_zero, one_mul]
    exact mul_mem (sylowA_mem_span1 _) (restS_mem x)
  · intro h
    have hpos : reeFixedEmb K m g ∈ ReeTag.F4.reeFixedPosUnipotent K m :=
      reeFixedOrbitComplementUnipotent_le _ h
    rw [← map_reeUnipPart] at hpos
    obtain ⟨u, hu, hug⟩ := Subgroup.mem_map.1 hpos
    have hgu : g ∈ reeUnipPart ReeTag.F4 K m := by
      rwa [← reeFixedEmb_injective hug]
    obtain ⟨x, rfl⟩ := exists_ucElt_eq hK hgu
    have e : reeFixedEmb K m (ucElt hK x) = sylowVec m K x := ucElt_val hK x
    rw [e] at h
    refine ⟨x, rfl, ?_⟩
    set A := sylowA m K (x 0) with hA
    set B := sylowB m K (x 1) (x 2) with hB
    set R := sylowD m K (x 3) (x 4) * sylowF m K (x 5) (x 6) * sylowH m K (x 7) (x 8) *
        sylowJ m K (x 9) * sylowK m K (x 10) * sylowL m K (x 11) with hR
    have eABR : sylowVec m K x = A * (B * R) := sylowVec_eq_ABR x
    have hBo : B ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ :=
      sylowB_mem_orb1 (m := m) hK (x 1) (x 2)
    have hAΓ : A ∈ ReeTag.F4.reeGamma K m := by
      rw [hA, ← sylowVec_single_zero]; exact sylowVec_mem_reeGamma hK _
    have hBΓ := (Subgroup.mem_inf.1 hBo).2
    have hRΓ : R ∈ ReeTag.F4.reeGamma K m := by
      have : R = (A * B)⁻¹ * sylowVec m K x := by
        rw [eABR]; group
      rw [this]
      exact mul_mem (inv_mem (mul_mem hAΓ hBΓ)) (sylowVec_mem_reeGamma hK x)
    have hRc : R ∈ Compl1 m K := Subgroup.mem_inf.2 ⟨restS_mem x, hRΓ⟩
    have hAc : A ∈ Compl1 m K := Subgroup.mem_inf.2 ⟨sylowA_mem_span1 _, hAΓ⟩
    have hBp : B ∈ ReeTag.F4.reeFixedPosUnipotent K m := reeFixedOrbitUnipotent_le _ hBo
    have hv : A * (B * R * B⁻¹) ∈ Compl1 m K :=
      mul_mem hAc ((Subgroup.mem_normalizer_iff.1
        (reeFixedPosUnipotent_le_normalizer (a := m) ⟨1, by decide⟩ hBp) _).1 hRc)
    have key := eq_of_mul_eq_mul_complement (a := m) ⟨1, by decide⟩ hv h hBo (one_mem _)
      (by rw [mul_one, eABR]; group)
    have h1 : B = 1 := key.2
    have h2 : ucElt hK (Pi.single 1 (x 1) + Pi.single 2 (x 2)) = ucElt hK 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      rw [ucElt_val hK, ucElt_zero hK, sylowVec_single12]
      exact h1
    have h3 := ucElt_injective hK h2
    constructor
    · simpa using congrFun h3 1
    · simpa using congrFun h3 2


theorem emb_blockX_mem_levi {x : reeFixed ReeTag.F4 K m} (hx : x ∈ blockX (K := K) m 1) :
    reeFixedEmb K m x ∈ parabolicLevi ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitSet ⟨1, by decide⟩) := by
  have h : reeFixedEmb K m x ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨1, by decide⟩ := by
    rw [← map_UminusFixed]
    exact Subgroup.mem_map_of_mem _ hx
  exact parabolicLeviUnipotent_le_parabolicLevi _ (Subgroup.mem_inf.1 h).1

theorem emb_relN_mem_levi :
    reeFixedEmb K m (relNrepHom K m (blockGen 1)) ∈ parabolicLevi ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitSet ⟨1, by decide⟩) := by
  rw [reeFixedEmb_relNrepHom_one]
  exact canonicalRep_mem_parabolicLevi (fixedOrbitElement_mem_fixedOrbitWeyl _)

theorem emb_reeYS_mem_levi {y : reeFixed ReeTag.F4 K m} (hy : y ∈ reeYS m K) :
    reeFixedEmb K m y ∈ parabolicLevi ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitSet ⟨1, by decide⟩) := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hy
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, map_mul, map_inv]
  exact mul_mem (mul_mem (emb_relN_mem_levi hK) (emb_blockX_mem_levi hK hx))
    (inv_mem (emb_relN_mem_levi hK))

/-- **(L2)** `Y_S` normalises `radS`. -/
theorem radS_conj_YS {y q : reeFixed ReeTag.F4 K m} (hy : y ∈ reeYS m K) (hq : q ∈ radS hK) :
    y * q * y⁻¹ ∈ radS hK := by
  rw [radS_iff] at hq ⊢
  have hn := parabolicSubgroup_le_normalizer_parabolicRadical (K := K)
    (τ := ReeTag.F4.tag) (ReeTag.F4.fixedOrbitSet ⟨1, by decide⟩)
    (parabolicLevi_le_parabolicSubgroup _ (emb_reeYS_mem_levi hK hy))
  rw [map_mul, map_mul, map_inv]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · exact (Subgroup.mem_normalizer_iff.1 hn _).1 (Subgroup.mem_inf.1 hq).1
  · exact mul_mem (mul_mem (emb_mem_reeGamma hK _) (emb_mem_reeGamma hK _))
      (inv_mem (emb_mem_reeGamma hK _))

end CFSG.LeanEval.Ore.Ree4
