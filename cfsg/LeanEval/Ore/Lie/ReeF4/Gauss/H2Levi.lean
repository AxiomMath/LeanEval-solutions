module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Rad
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2
public import CFSG.LieType.Ree.LargeReeInvolutionCentralizersParabolic

/-!
# Levi normalisation of the radicals (for `ree4_h2`)

`radA hK` is the preimage in `reeFixed` of the corpus orbit-complement subgroup
`F4.reeFixedOrbitComplementUnipotent K m 0 = parabolicRadical F4 K {α₁,α₄} ⊓ Γ`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Ree4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LieType.Ree.LargeReeInvolution CFSG.LieType.Chevalley.RootOps CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

theorem idx_ne : ∀ i : Fin ReeTag.F4.tag.rank, (i.1 = 1 ∨ i.1 = 2) →
    ReeTag.F4.fixedOrbitIndex i ≠ (⟨0, by decide⟩ : Fin ReeTag.F4.fixedOrbitCount) := by
  decide +kernel

/-- The non-orbit certificate roots are radical roots for the orbit `{α₁,α₄}`. -/
theorem cert_compl0 (r : ℕ)
    (hr : r ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
      46, 47] : List ℕ)) :
    orbitCertRoot ReeTag.F4.tag r ∈ ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩ := by
  have hr' : 24 ≤ r ∧ r < 48 := by simp at hr; omega
  have h := orbitCertRoot_pos ⟨r - 24, by omega⟩
  have h24 : 24 + (r - 24) = r := by omega
  simp only [h24] at h
  rw [mem_fixedOrbitComplementRoots_iff]
  refine ⟨h.1, h.2, ?_⟩
  have key : ∀ r ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44,
      45, 46, 47] : List ℕ),
      orbitCertRoot ReeTag.F4.tag r ⟨1, by decide⟩ ≠ 0 ∨
          orbitCertRoot ReeTag.F4.tag r ⟨2, by decide⟩ ≠ 0 := by
    decide +kernel
  have hidx := idx_ne
  rcases key r hr with h1 | h1
  · exact ⟨⟨1, by decide⟩, hidx _ (Or.inl rfl), h1⟩
  · exact ⟨⟨2, by decide⟩, hidx _ (Or.inr rfl), h1⟩


theorem sylowA_zero : sylowA m K (0 : K) = 1 := by
  simp [sylowA, sylowX, pinnedX_zero, largeReeSigma, zero_pow]

/-- The orbit-complement radical `parabolicRadical {α₁,α₄} ⊓ Γ` in the ambient group. -/
abbrev Compl0 (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (ModGL ReeTag.F4.tag K) :=
  ReeTag.F4.reeFixedOrbitComplementUnipotent K m ⟨0, by decide⟩

theorem sylowX_mem_compl0 (r : ℕ)
    (hr : r ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
      46, 47] : List ℕ)) (c : K) :
    sylowX K r c ∈
      rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) :=
  pinnedX_mem_rootSpan (cert_compl0 r hr) c

theorem rest_mem (x : Fin 12 → K) :
    (sylowA m K (x 0))⁻¹ * sylowVec m K x ∈
      rootSpan ReeTag.F4.tag K (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := by
  have e : sylowVec m K x = sylowA m K (x 0) * (sylowB m K (x 1) (x 2) * sylowD m K (x 3) (x 4) *
      sylowF m K (x 5) (x 6) * sylowH m K (x 7) (x 8) * sylowJ m K (x 9) * sylowK m K (x 10) *
      sylowL m K (x 11)) := by
    simp only [sylowVec, sylowV, mul_assoc]
  rw [e, inv_mul_cancel_left]
  have h := fun r (hr : r ∈ ([25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42,
      43, 44, 45, 46, 47] : List ℕ)) (c : K) => sylowX_mem_compl0 r hr c
  have hB : ∀ b c, sylowB m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 25 (by simp) _) (h 27 (by simp) _)) (h 28 (by simp) _))
      (h 30 (by simp) _)
  have hD : ∀ b c, sylowD m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 26 (by simp) _) (h 34 (by simp) _)) (h 36 (by simp) _))
      (h 39 (by simp) _)
  have hF : ∀ b c, sylowF m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 29 (by simp) _) (h 37 (by simp) _)) (h 43 (by simp) _))
      (h 46 (by simp) _)
  have hH : ∀ b c, sylowH m K b c ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b c =>
    mul_mem (mul_mem (mul_mem (h 35 (by simp) _) (h 32 (by simp) _)) (h 44 (by simp) _))
      (h 47 (by simp) _)
  have hJ : ∀ b, sylowJ m K b ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b =>
    mul_mem (h 31 (by simp) _) (h 40 (by simp) _)
  have hK' : ∀ b, sylowK m K b ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b =>
    mul_mem (h 38 (by simp) _) (h 42 (by simp) _)
  have hL : ∀ b, sylowL m K b ∈ rootSpan ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitComplementRoots ⟨0, by decide⟩) := fun b =>
    mul_mem (h 41 (by simp) _) (h 45 (by simp) _)
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hB _ _) (hD _ _)) (hF _ _))
    (hH _ _)) (hJ _)) (hK' _)) (hL _)


theorem cert_orb0 (r : ℕ) (hr : r = 24 ∨ r = 33) :
    orbitCertRoot ReeTag.F4.tag r ∈ ReeTag.F4.fixedOrbitRoots ⟨0, by decide⟩ := by
  have hr' : 24 ≤ r ∧ r < 48 := by omega
  have h := orbitCertRoot_pos ⟨r - 24, by omega⟩
  have h24 : 24 + (r - 24) = r := by omega
  simp only [h24] at h
  rw [ReeTag.mem_fixedOrbitRoots]
  refine ⟨⟨h.1, h.2⟩, ?_⟩
  have key : ∀ r ∈ ([24, 33] : List ℕ), ∀ i : Fin ReeTag.F4.tag.rank,
      ReeTag.F4.fixedOrbitIndex i ≠ (⟨0, by decide⟩ : Fin ReeTag.F4.fixedOrbitCount) →
        orbitCertRoot ReeTag.F4.tag r i = 0 := by
    decide +kernel
  intro i hi
  exact key r (by rcases hr with rfl | rfl <;> simp) i
    (fun he => hi ((ReeTag.mem_fixedOrbitSet (t := ReeTag.F4) ⟨0, by decide⟩ i).2 he))

variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem sylowA_mem_orb0 (b : K) :
    sylowA m K b ∈ ReeTag.F4.reeFixedOrbitUnipotent K m ⟨0, by decide⟩ := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · exact mul_mem (pinnedX_mem_rootSpan (cert_orb0 24 (Or.inl rfl)) _)
      (pinnedX_mem_rootSpan (cert_orb0 33 (Or.inr rfl)) _)
  · rw [← sylowVec_single_zero]
    exact sylowVec_mem_reeGamma hK _

theorem radA_iff (g : reeFixed ReeTag.F4 K m) :
    g ∈ radA hK ↔ reeFixedEmb K m g ∈ Compl0 m K := by
  constructor
  · rintro ⟨x, rfl, hx⟩
    have e : reeFixedEmb K m (ucElt hK x) = sylowVec m K x := ucElt_val hK x
    rw [e]
    refine Subgroup.mem_inf.2 ⟨?_, sylowVec_mem_reeGamma hK x⟩
    have := rest_mem (m := m) x
    rwa [hx, sylowA_zero, inv_one, one_mul] at this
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
    have hAo := sylowA_mem_orb0 (m := m) hK (x 0)
    have hrest : A⁻¹ * sylowVec m K x ∈ Compl0 m K := by
      refine Subgroup.mem_inf.2 ⟨rest_mem x, ?_⟩
      exact mul_mem (inv_mem (Subgroup.mem_inf.1 hAo).2) (sylowVec_mem_reeGamma hK x)
    have hAp : A ∈ ReeTag.F4.reeFixedPosUnipotent K m := reeFixedOrbitUnipotent_le _ hAo
    have hv : A * (A⁻¹ * sylowVec m K x) * A⁻¹ ∈ Compl0 m K :=
      (Subgroup.mem_normalizer_iff.1 (reeFixedPosUnipotent_le_normalizer _ hAp) _).1 hrest
    have key := eq_of_mul_eq_mul_complement (a := m) ⟨0, by decide⟩ hv h hAo (one_mem _)
      (by rw [mul_one, inv_mul_cancel_right, mul_inv_cancel_left])
    have h1 : A = 1 := key.2
    have h2 : ucElt hK (Pi.single 0 (x 0)) = ucElt hK 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      rw [ucElt_val hK, ucElt_zero hK, sylowVec_single_zero]
      exact h1
    have h3 := congrFun (ucElt_injective hK h2) 0
    simpa using h3


theorem emb_mem_reeGamma (g : reeFixed ReeTag.F4 K m) :
    reeFixedEmb K m g ∈ ReeTag.F4.reeGamma K m := by
  rw [← map_reeFixed_eq_reeGamma (K := K) (a := m)]
  exact Subgroup.mem_map.2 ⟨(g : adjointGroup ReeTag.F4.tag K), g.2, rfl⟩

theorem emb_reeF4Y_mem_levi (c : K) :
    reeFixedEmb K m (reeF4Y hK c) ∈ parabolicLevi ReeTag.F4.tag K
      (ReeTag.F4.fixedOrbitSet ⟨0, by decide⟩) := by
  have e : reeFixedEmb K m (reeF4Y hK c) =
      yUnit ReeTag.F4.tag K largeReeI1 (largeReeSigma m c) *
        yUnit ReeTag.F4.tag K largeReeI4 ((largeReeSigma m c) ^ 2 ^ m) :=
    (reeF4Y_val hK c).trans (by rw [largeReeA1Hom_vSL])
  rw [e]
  exact mul_mem
    (yUnit_mem_parabolicLevi ((ReeTag.mem_fixedOrbitSet (t := ReeTag.F4) ⟨0, by decide⟩ _).2
      (by decide)) _)
    (yUnit_mem_parabolicLevi ((ReeTag.mem_fixedOrbitSet (t := ReeTag.F4) ⟨0, by decide⟩ _).2
      (by decide)) _)

/-- **(L1)** The Levi root group `Y_A` normalises the radical `radA`. -/
theorem radA_conj_Y (c : K) {q : reeFixed ReeTag.F4 K m} (hq : q ∈ radA hK) :
    reeF4Y hK c * q * (reeF4Y hK c)⁻¹ ∈ radA hK := by
  rw [radA_iff] at hq ⊢
  have hn := parabolicSubgroup_le_normalizer_parabolicRadical (K := K)
    (τ := ReeTag.F4.tag) (ReeTag.F4.fixedOrbitSet ⟨0, by decide⟩)
    (parabolicLevi_le_parabolicSubgroup _ (emb_reeF4Y_mem_levi hK c))
  rw [map_mul, map_mul, map_inv]
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · exact (Subgroup.mem_normalizer_iff.1 hn _).1 (Subgroup.mem_inf.1 hq).1
  · exact mul_mem (mul_mem (emb_mem_reeGamma hK _) (emb_mem_reeGamma hK _))
      (inv_mem (emb_mem_reeGamma hK _))


/-- `negA = w₀ · radA · w₀⁻¹`. -/
@[expose] def negA : Subgroup (reeFixed ReeTag.F4 K m) :=
  (radA hK).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom

/-- **(L3a, orbit A)** `V = Y_A · negA`. -/
theorem V_eq_Y_mul {v : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) :
    ∃ c : K, ∃ n ∈ negA hK (m := m), v = reeF4Y hK c * n := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hv
  obtain ⟨q, hq, b, rfl⟩ := unip_eq_radA_mul hK hu
  have hX : ucElt hK (Pi.single 0 b : Fin 12 → K) ∈ reeUnipPart ReeTag.F4 K m :=
    ucElt_mem_unip hK _
  have hq' : (ucElt hK (Pi.single 0 b))⁻¹ * q * ucElt hK (Pi.single 0 b) ∈ radA hK := by
    have := radA_normal hK (inv_mem hX) hq
    simpa using this
  refine ⟨b, _, Subgroup.mem_map.2 ⟨_, hq', rfl⟩, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, reeF4Y]
  group

/-- `Y_A` normalises `negA`. -/
theorem negA_conj_Y (c : K) {n : reeFixed ReeTag.F4 K m} (hn : n ∈ negA hK (m := m)) :
    reeF4Y hK c * n * (reeF4Y hK c)⁻¹ ∈ negA hK (m := m) := by
  obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.1 hn
  refine Subgroup.mem_map.2 ⟨_, radA_normal hK (ucElt_mem_unip hK (Pi.single 0 c)) hq, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply, reeF4Y]
  group

end CFSG.LeanEval.Ore.Ree4
