module

public import LeanEval.FiveTransitive.LieDHeis
public import LeanEval.FiveTransitive.LieDW

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.LieType.Universal.Spin

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]
  {ι : Type} [Fintype ι] [DecidableEq ι]

section Lam

variable (Phi : V2 K W ≃ₗ[K] (ι → K))

/-- Conjugation by `Phi`. -/
@[expose] noncomputable def Lam0G :
    (V2 K W ≃ₗ[K] V2 K W) →* ((ι → K) ≃ₗ[K] (ι → K)) where
  toFun A := Phi.symm.trans (A.trans Phi)
  map_one' := by ext v; simp
  map_mul' A B := by ext v; simp

/-- `(V ≃ₗ V) ≃* GL`. -/
@[expose] noncomputable def XiG : ((ι → K) ≃ₗ[K] (ι → K)) ≃* GL ι K :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))).symm

theorem XiG_mulVec (g : (ι → K) ≃ₗ[K] (ι → K)) (v : ι → K) :
    ((XiG g : GL ι K) : Matrix ι ι K) *ᵥ v = g v := by
  have h := Matrix.GeneralLinearGroup.toLin_apply (XiG g) v
  have h2 : Matrix.GeneralLinearGroup.toLin (XiG g) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)).symm g := by
    simp [XiG]
  rw [h2] at h
  exact h.symm.trans rfl

/-- The embedding `Λ : (V2 ≃ₗ V2) →* GL`. -/
@[expose] noncomputable def LamG : (V2 K W ≃ₗ[K] V2 K W) →* GL ι K :=
  (XiG (K := K) (ι := ι)).toMonoidHom.comp (Lam0G Phi)

theorem LamG_mulVec (A : V2 K W ≃ₗ[K] V2 K W) (v : ι → K) :
    ((LamG Phi A : GL ι K) : Matrix ι ι K) *ᵥ v = Phi (A (Phi.symm v)) := by
  show ((XiG (Lam0G Phi A) : GL ι K) : Matrix ι ι K) *ᵥ v = _
  rw [XiG_mulVec]
  rfl

theorem LamG_injective : Function.Injective (LamG Phi : (V2 K W ≃ₗ[K] V2 K W) →* GL ι K) := by
  intro A B h
  apply LinearEquiv.ext
  intro x
  have h1 := LamG_mulVec Phi A (Phi x)
  have h2 := LamG_mulVec Phi B (Phi x)
  have h3 : Phi (A (Phi.symm (Phi x))) = Phi (B (Phi.symm (Phi x))) := by
    rw [← h1, ← h2, h]
  simp only [LinearEquiv.symm_apply_apply] at h3
  exact Phi.injective h3

variable (Qc : QuadraticForm K (ι → K)) (QW : QuadraticForm K W)
  (hPhi : ∀ x, Qc (Phi x) = Qv QW x)

include hPhi in
theorem LamG_mem_isoSub {A : V2 K W ≃ₗ[K] V2 K W} (hA : A ∈ isoV2 QW) :
    LamG Phi A ∈ Siegel.isoSub Qc := by
  intro v
  rw [LamG_mulVec, hPhi, hA, ← hPhi, LinearEquiv.apply_symm_apply]

include hPhi in
theorem LamG_mem_omega {A : V2 K W ≃ₗ[K] V2 K W}
    (hA : A ∈ ⁅isoV2 QW, isoV2 QW⁆) :
    LamG Phi A ∈ CFSG.Open.StatedOmega (ι := ι) (K := K) ⇑Qc := by
  rw [Siegel.statedOmega_eq]
  have h1 : (⁅isoV2 QW, isoV2 QW⁆).map (LamG Phi : _ →* GL ι K) ≤
      ⁅Siegel.isoSub Qc, Siegel.isoSub Qc⁆ := by
    rw [Subgroup.map_commutator]
    apply Subgroup.commutator_mono <;>
    · rintro _ ⟨B, hB, rfl⟩
      exact LamG_mem_isoSub Phi Qc QW hPhi hB
  exact h1 ⟨A, hA, rfl⟩

end Lam


end CFSG.Applications.LeanEval.FiveTransitive.BV

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open MulAction BV QuadraticMap

/-- **Index bound from the Heisenberg datum** for a model `G ≅ PΩ(Qc)` of the shape
`V2 K W ≅ K^ι` (odd characteristic): every proper subgroup has index `≥ (|K|+1)·|W|`. -/
theorem index_lower_of_phi {G : Type} [Group G] [Finite G] (hsimple : IsSimpleGroup G)
    {K : Type} [Field K] [Fintype K] (hKodd : Odd (Nat.card K)) (h2 : (2 : K) ≠ 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Qc : QuadraticForm K (ι → K))
    (Q₀ : (ι → K) → K) (hQ₀ : ⇑Qc = Q₀) (e : G ≃* StatedProj (StatedOmega (ι := ι) (K := K) Q₀))
    {W : Type} [AddCommGroup W] [Module K W] [Finite W] [Nontrivial W] (QW : QuadraticForm K W)
    (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0) {m' : ℕ} (LD : LeviData QW m')
    (Phi : V2 K W ≃ₗ[K] (ι → K)) (hPhi : ∀ x, Qc (Phi x) = Qv QW x)
    (hW : Nat.card K ≤ Nat.card W) (H : Subgroup G) (hH : H ≠ ⊤) :
    (Nat.card K + 1) * Nat.card W ≤ H.index := by
  classical
  subst hQ₀
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K (ringChar K)⟩
  obtain ⟨hΩ, hd⟩ := abs_heisData (p := ringChar K) QW h2 hnd LD
  set Kg := Kgrp h2 LD with hKg
  set Ω := StatedOmega (ι := ι) (K := K) ⇑Qc with hΩdef
  have hmemΩ : ∀ x : ↥Kg, LamG Phi (x : V2 K W ≃ₗ[K] V2 K W) ∈ Ω := fun x =>
    LamG_mem_omega Phi Qc QW hPhi (hΩ x.2)
  let ρ0 : ↥Kg →* ↥Ω := ((LamG Phi).comp Kg.subtype).codRestrict Ω hmemΩ
  let ρ : ↥Kg →* G :=
    e.symm.toMonoidHom.comp ((QuotientGroup.mk' ((StatedScalars ι K).subgroupOf Ω)).comp ρ0)
  -- an element of `Z` mapping to `1` is `1`
  have hscal : ∀ c : ↥Kg, (c : V2 K W ≃ₗ[K] V2 K W) ∈ Zg QW h2 → ρ c = 1 →
      (c : V2 K W ≃ₗ[K] V2 K W) = 1 := by
    intro c hcZ hc
    have h1 : QuotientGroup.mk' ((StatedScalars ι K).subgroupOf Ω) (ρ0 c) = 1 := by
      have := congrArg e hc
      simpa [ρ] using this
    have h3 := (QuotientGroup.eq_one_iff _).mp h1
    have h4 : (LamG Phi (c : V2 K W ≃ₗ[K] V2 K W) : GL ι K) ∈ StatedScalars ι K :=
      Subgroup.mem_subgroupOf.mp h3
    obtain ⟨u, hu⟩ := h4
    obtain ⟨s, hs⟩ := (mem_Zg QW h2).mp hcZ
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    set x : V2 K W := (0, w, 0) with hx
    have hcx : (c : V2 K W ≃ₗ[K] V2 K W) x = x := by
      rw [hs, gEquiv_apply]
      simp only [hx, gMap_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext a; fin_cases a <;> simp [Jv]
      · simp
      · rfl
    have hux : (c : V2 K W ≃ₗ[K] V2 K W) x = (u : K) • x := by
      have := LamG_mulVec Phi (c : V2 K W ≃ₗ[K] V2 K W) (Phi x)
      rw [← hu, Siegel.scalar_mulVec] at this
      simp only [LinearEquiv.symm_apply_apply] at this
      apply Phi.injective
      rw [map_smul, ← this]
    have hx0 : x ≠ 0 := by
      intro h; apply hw
      have := congrArg (fun y : V2 K W => y.2.1) h
      simpa [hx] using this
    have hu1 : (u : K) = 1 := by
      have h5 : ((u : K) - 1) • x = 0 := by
        rw [sub_smul, one_smul, ← hux, hcx, sub_self]
      rcases smul_eq_zero.mp h5 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hx0
    apply LamG_injective Phi
    rw [← hu, map_one]
    have : u = 1 := Units.ext hu1
    rw [this, map_one]
  have hcore : H.normalCore = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal H.normalCore with h | h
    · exact h
    · exact absurd (top_le_iff.mp (h ▸ H.normalCore_le)) hH
  letI : MulAction ↥Kg (G ⧸ H) := MulAction.compHom (G ⧸ H) ρ
  have hfy : ∃ y : G ⧸ H, (Zg QW h2).subgroupOf Kg ⊓ stabilizer ↥Kg y ≠ (Zg QW h2).subgroupOf Kg := by
    by_contra hcon
    push Not at hcon
    have hZtriv : Zg QW h2 = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hzK : z ∈ Kg := hd.EK (hd.ZE hz)
      have hzZ : (⟨z, hzK⟩ : ↥Kg) ∈ (Zg QW h2).subgroupOf Kg := hz
      have hstab : ∀ y : G ⧸ H, (⟨z, hzK⟩ : ↥Kg) ∈ stabilizer ↥Kg y := fun y => by
        have := hcon y
        rw [← this] at hzZ
        exact hzZ.2
      have hρz : ρ ⟨z, hzK⟩ ∈ H.normalCore := by
        rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]
        ext y
        exact mem_stabilizer_iff.mp (hstab y)
      rw [hcore, Subgroup.mem_bot] at hρz
      have := hscal ⟨z, hzK⟩ hz hρz
      simpa using this
    have hc := hd.cardZ
    rw [hZtriv, Subgroup.card_bot] at hc
    have : 2 ≤ Nat.card K := by
      have := Finite.one_lt_card (α := K)
      omega
    omega
  have hq2 : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K)
    omega
  obtain ⟨t, ht⟩ := hKodd
  have hcardK : Fintype.card K = Nat.card K := Nat.card_eq_fintype_card.symm
  rw [hcardK] at hd
  have hR1 : 1 ≤ (Nat.card K + 1) / 2 := by omega
  have hRM : (Nat.card K + 1) / 2 ≤ Nat.card W := by omega
  haveI : Finite (V2 K W ≃ₗ[K] V2 K W) :=
    Finite.of_injective (fun f : V2 K W ≃ₗ[K] V2 K W => (f : V2 K W → V2 K W)) DFunLike.coe_injective
  obtain ⟨y, hy⟩ := HeisData.orbit_bound_nt hd hq2 hW hR1 hRM (Ω := G ⧸ H) hfy
  have h1 : (orbit ↥Kg y).ncard ≤ H.index := by
    calc (orbit ↥Kg y).ncard ≤ (Set.univ : Set (G ⧸ H)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = H.index := by rw [Set.ncard_univ]; rfl
  have h2' : 2 * ((Nat.card K + 1) / 2) = Nat.card K + 1 := by omega
  calc (Nat.card K + 1) * Nat.card W = 2 * ((Nat.card K + 1) / 2) * Nat.card W := by rw [h2']
    _ ≤ _ := hy.trans h1

end CFSG.Applications.LeanEval.FiveTransitive
