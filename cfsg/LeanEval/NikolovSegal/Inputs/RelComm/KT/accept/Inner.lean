module

public import LeanEval.NikolovSegal.Inputs.RelComm.KT.accept.Defs
public import LeanEval.NikolovSegal.Inputs.KeyThm.Interface
public import LeanEval.NikolovSegal.Inputs.RelComm.KT.accept.Narrow

/-! # The soluble residual acts innerly on a bad chief factor (NS12 Prop `accept`, step 4)

If `B/A` is a non-abelian chief factor of `G` with fewer than three components, then
`G_s ≤ B · C_G(B/A)` (Schreier, via `OutDerivedBound`). -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u

open KeyThm
open scoped commutatorElement

variable {G : Type u} [Group G]

/-- `C_G(B/A)`: elements centralising `B/A` modulo `A`. -/
def cmod (B A : Subgroup G) [A.Normal] : Subgroup G :=
  (Subgroup.centralizer ((B.map (QuotientGroup.mk' A) : Subgroup (G ⧸ A)) : Set (G ⧸ A))).comap
    (QuotientGroup.mk' A)

theorem mem_cmod {B A : Subgroup G} [A.Normal] {g : G} :
    g ∈ cmod B A ↔ ∀ b ∈ B, ⁅g, b⁆ ∈ A := by
  unfold cmod
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
  refine ⟨fun h b hb => ?_, fun h z hz => ?_⟩
  · have := h (QuotientGroup.mk' A b) ⟨b, hb, rfl⟩
    refine (QuotientGroup.eq_one_iff _).mp ?_
    show QuotientGroup.mk' A ⁅g, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact this.symm
  · obtain ⟨b, hb, rfl⟩ := hz
    have := h b hb
    have h2 : QuotientGroup.mk' A ⁅g, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr this
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2.symm

instance cmod_normal (B A : Subgroup G) [A.Normal] [B.Normal] : (cmod B A).Normal := by
  unfold cmod
  haveI : (B.map (QuotientGroup.mk' A)).Normal := Subgroup.Normal.map ‹_› _
      (QuotientGroup.mk'_surjective A)
  haveI : (Subgroup.centralizer ((B.map (QuotientGroup.mk' A) : Subgroup (G ⧸ A)) : Set (G ⧸
      A))).Normal :=
    inferInstance
  infer_instance


section Core

variable {Q : Type u} [Group Q] [Finite Q] {N : Subgroup Q} [N.Normal]

section Comps

variable (hN : (⊥ : Subgroup Q) < N) (hperf : ⁅N, N⁆ = N)
  (hmin : ∀ M : Subgroup Q, M.Normal → (⊥ : Subgroup Q) ≤ M → M ≤ N → M = ⊥ ∨ M = N)
include hN hperf hmin

theorem minS_perf {M : Subgroup Q} (hM : QSS.Comp.IsMinS N ⊥ M) : ⁅M, M⁆ = M := by
  simpa using hM.sup_eq hN bot_le hperf hmin

theorem minS_commute_of_ne {M M' : Subgroup Q} (hM : QSS.Comp.IsMinS N ⊥ M)
    (hM' : QSS.Comp.IsMinS N ⊥ M') (hne : M ≠ M') {x y : Q} (hx : x ∈ M) (hy : y ∈ M') :
    Commute x y :=
  hM.commute_comm hM' hne bot_le (by rw [minS_perf hN hperf hmin hM]; exact hx) hy

theorem minS_center {M : Subgroup Q} (hM : QSS.Comp.IsMinS N ⊥ M) {z : Q} (hz : z ∈ M)
    (hc : ∀ x ∈ M, z * x = x * z) : z = 1 := by
  by_contra hz1
  have hzN : ∀ b ∈ N, Commute z b := by
    intro b hb
    rw [← QSS.Comp.iSup_minS hN bot_le hperf hmin] at hb
    refine Subgroup.iSup_induction _ (C := fun b => Commute z b) hb ?_ (Commute.one_right z)
      (fun a b ha hb => ha.mul_right hb)
    intro M' x hx
    by_cases h : (M' : Subgroup Q) = M
    · rw [h] at hx; exact hc x hx
    · exact minS_commute_of_ne hN hperf hmin hM M'.2 (Ne.symm h) hz hx
  refine QSS.Comp.no_zcomm hN bot_le hperf hmin (M := Subgroup.zpowers z) ?_ ?_ ?_
  · exact bot_lt_iff_ne_bot.mpr (by simpa [Subgroup.zpowers_eq_bot] using hz1)
  · rw [Subgroup.zpowers_le]; exact hM.2.1 hz
  · rw [Subgroup.commutator_le]
    rintro a ha b hb
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact ((hzN b hb).zpow_left k).eq

theorem minS_simple {M : Subgroup Q} (hM : QSS.Comp.IsMinS N ⊥ M) :
    IsSimpleGroup M ∧ ¬ IsMulCommutative M := by
  have e := minS_perf hN hperf hmin hM
  have hq := hM.isQuasisimple hN bot_le hperf hmin
  rw [e] at hq
  have hc : Subgroup.center M = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => Subtype.ext ?_
    exact minS_center hN hperf hmin hM z.2 fun x hx =>
      (congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨x, hx⟩)).symm
  have hq2 := hq.2
  refine ⟨?_, fun hcomm => ?_⟩
  · haveI := hq2
    exact (((QuotientGroup.quotientMulEquivOfEq hc).trans
        QuotientGroup.quotientBot).symm).isSimpleGroup
  · have h1 := (Subgroup.commutator_self_eq_bot_iff (H := M)).mpr hcomm
    rw [e] at h1
    exact hM.1.ne' h1

end Comps

/-- A perfect subgroup `P` normalising a non-abelian simple subgroup `M` with trivial centre of a
finite group acts on `M` by inner automorphisms (`OutDerivedBound`). -/
theorem exists_inner_of_perfect (hO : NikolovSegal.OutDerivedBound.{u}) {Q : Type u} [Group Q]
    [Finite Q] (M : Subgroup Q) (hS : IsSimpleGroup M) (hnc : ¬ IsMulCommutative M)
    (hcen : ∀ z ∈ M, (∀ x ∈ M, z * x = x * z) → z = 1)
    (P : Subgroup Q) (hP : ⁅P, P⁆ = P) (hPM : ∀ g ∈ P, QSS.Comp.cj g M = M) :
    ∀ g ∈ P, ∃ m ∈ M, ∀ x ∈ M, (m⁻¹ * g) * x = x * (m⁻¹ * g) := by
  obtain ⟨ℓ, hℓ⟩ := hO
  haveI : Finite (MulAut M) := Finite.of_injective (fun φ : MulAut M => (φ : M → M))
    (fun a b h => MulEquiv.ext (congrFun h))
  let c : M →* MulAut M := MulAut.conj
  have hcinj : Function.Injective c := by
    rw [injective_iff_map_eq_one]
    intro m hm
    have := hcen m.1 m.2 fun x hx => by
      have h2 := congrArg (fun φ : MulAut M => (φ ⟨x, hx⟩ : M).1) hm
      simp only [c, MulAut.conj_apply] at h2
      simp at h2
      calc m.1 * x = m.1 * x * m.1⁻¹ * m.1 := by group
        _ = x * m.1 := by rw [h2]
    exact Subtype.ext this
  let S := c.range
  haveI hSn : S.Normal := ⟨by
    rintro _ ⟨m, rfl⟩ φ
    refine ⟨φ m, ?_⟩
    ext y
    simp [c, MulAut.conj_apply]⟩
  have hSsimple : IsSimpleGroup S := (MonoidHom.ofInjective hcinj).symm.isSimpleGroup
  have hSnc : ¬ IsMulCommutative S := by
    intro hc
    apply hnc
    refine ⟨⟨fun a b => hcinj ?_⟩⟩
    have := hc.is_comm.comm ⟨c a, a, rfl⟩ ⟨c b, b, rfl⟩
    simpa using congrArg Subtype.val this
  have hcent : Subgroup.centralizer (S : Set (MulAut M)) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro φ hφ
    rw [Subgroup.mem_centralizer_iff] at hφ
    ext m
    have key : ∀ m : M, (m⁻¹ * φ m) = 1 := by
      intro m
      refine Subtype.ext (hcen _ (Subgroup.mul_mem _ (inv_mem m.2) (φ m).2) fun x hx => ?_)
      obtain ⟨y, hy⟩ := φ.surjective ⟨x, hx⟩
      have h := congrArg (fun ψ : MulAut M => (ψ y : M).1) (hφ (c m) ⟨m, rfl⟩)
      simp only [c, MulAut.conj_apply, MulAut.mul_apply, map_mul, map_inv] at h
      rw [hy] at h
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at h ⊢
      set a : Q := (m : Q)
      set b : Q := (φ m : Q)
      have h' : b * x = a * x * a⁻¹ * b := by
        calc b * x = (b * x * b⁻¹) * b := by group
          _ = (a * x * a⁻¹) * b := by rw [← h]
      calc a⁻¹ * b * x = a⁻¹ * (b * x) := by group
        _ = a⁻¹ * (a * x * a⁻¹ * b) := by rw [h']
        _ = x * (a⁻¹ * b) := by group
    exact congrArg Subtype.val (inv_mul_eq_one.mp (key m)).symm
  have hD := hℓ (MulAut M) S hSn hSsimple hSnc hcent
  let ψ : P →* MulAut M :=
    { toFun := fun g => QSS.Comp.conjAut M g.1 (hPM g.1 g.2)
      map_one' := by ext x; simp [QSS.Comp.conjAut_apply]
      map_mul' := fun g h => by ext x; simp [QSS.Comp.conjAut_apply, mul_assoc] }
  have hPt : commutator ↥P = ⊤ := by
    rw [commutator_def]
    apply Subgroup.map_injective P.subtype_injective
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, P.range_subtype, hP]
  have hR : ⁅ψ.range, ψ.range⁆ = ψ.range := by
    rw [ψ.range_eq_map, ← Subgroup.map_commutator, ← commutator_def, hPt]
  have hRD : ∀ k, ψ.range ≤ derivedSeries (MulAut M) k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [derivedSeries_succ]
      calc ψ.range = ⁅ψ.range, ψ.range⁆ := hR.symm
        _ ≤ _ := Subgroup.commutator_mono ih ih
  intro g hg
  obtain ⟨m, hm⟩ := hD (hRD ℓ ⟨⟨g, hg⟩, rfl⟩)
  refine ⟨m.1, m.2, fun x hx => ?_⟩
  have := congrArg (fun φ : MulAut M => (φ ⟨x, hx⟩ : M).1) hm
  simp only [c, ψ, MulAut.conj_apply, QSS.Comp.conjAut_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    at this
  have h2 : (m : Q) * x * (m : Q)⁻¹ = g * x * g⁻¹ := this
  calc (m.1)⁻¹ * g * x = (m.1)⁻¹ * (g * x * g⁻¹) * g := by group
    _ = (m.1)⁻¹ * (m.1 * x * (m.1)⁻¹) * g := by rw [h2]
    _ = x * ((m.1)⁻¹ * g) := by group


section Final

variable (hN : (⊥ : Subgroup Q) < N) (hperf : ⁅N, N⁆ = N)
  (hmin : ∀ M : Subgroup Q, M.Normal → (⊥ : Subgroup Q) ≤ M → M ≤ N → M = ⊥ ∨ M = N)
include hN hperf hmin

/-- Permutation action of `Q` on the components of `N`. -/
noncomputable def compPerm (N : Subgroup Q) [N.Normal] :
    Q →* Equiv.Perm {M : Subgroup Q // QSS.Comp.IsMinS N ⊥ M} where
  toFun g :=
    { toFun := fun M => ⟨QSS.Comp.cj g M, M.2.conj g⟩
      invFun := fun M => ⟨QSS.Comp.cj g⁻¹ M, M.2.conj g⁻¹⟩
      left_inv := fun M => Subtype.ext (QSS.Comp.cj_inv_cj g M)
      right_inv := fun M => Subtype.ext (QSS.Comp.cj_cj_inv g M) }
  map_one' := by ext M; simp [QSS.Comp.cj_one]
  map_mul' := fun g h => by ext M; simp [QSS.Comp.cj_cj]

theorem perfect_le_sup_centralizer (hO : NikolovSegal.OutDerivedBound.{u})
    (hc : Nat.card {M : Subgroup Q // QSS.Comp.IsMinS N ⊥ M} < 3)
    (P : Subgroup Q) (hP : ⁅P, P⁆ = P) : P ≤ N ⊔ Subgroup.centralizer (N : Set Q) := by
  classical
  set I := {M : Subgroup Q // QSS.Comp.IsMinS N ⊥ M}
  haveI : Fintype I := Fintype.ofFinite I
  have hcomm : IsMulCommutative (Equiv.Perm I) :=
    Equiv.Perm.isMulCommutative_iff_card_le_two.mpr (by omega)
  have hker : ⁅P, P⁆ ≤ (compPerm N).ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hcomm.is_comm.comm _ _)
  rw [hP] at hker
  intro g hg
  have hfix : ∀ M : I, QSS.Comp.cj g M = M := fun M => by
    have := congrArg (fun σ : Equiv.Perm I => (σ M).1) (MonoidHom.mem_ker.mp (hker hg))
    simpa [compPerm] using this
  have hex : ∀ M : I, ∃ m ∈ (M : Subgroup Q), m⁻¹ * g ∈ Subgroup.centralizer ((M : Subgroup Q) :
      Set Q) := by
    intro M
    obtain ⟨hs, hnc⟩ := minS_simple hN hperf hmin M.2
    obtain ⟨m, hm, h⟩ := exists_inner_of_perfect hO M hs hnc
      (fun z hz hc => minS_center hN hperf hmin M.2 hz hc) P hP
      (fun g hg => by
        have := congrArg (fun σ : Equiv.Perm I => (σ M).1) (MonoidHom.mem_ker.mp (hker hg))
        simpa [compPerm] using this) g hg
    refine ⟨m, hm, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    exact (h x hx).symm
  have key : ∀ F : Finset I, ∃ b ∈ (⨆ (M : I) (_ : M ∈ F), (M : Subgroup Q)),
      ∀ M ∈ F, b⁻¹ * g ∈ Subgroup.centralizer ((M : Subgroup Q) : Set Q) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert M0 F hM0 ih =>
      obtain ⟨b, hb, hbF⟩ := ih
      obtain ⟨m0, hm0, hm0c⟩ := hex M0
      have hcommF : ∀ y ∈ (⨆ (M : I) (_ : M ∈ F), (M : Subgroup Q)), Commute y m0 := by
        intro y hy
        have : (⨆ (M : I) (_ : M ∈ F), (M : Subgroup Q)) ≤ Subgroup.centralizer {m0} := by
          refine iSup₂_le fun M hM x hx => ?_
          have hne : (M : Subgroup Q) ≠ M0 := fun h => hM0 (Subtype.ext h ▸ hM)
          rw [Subgroup.mem_centralizer_singleton_iff]
          exact (minS_commute_of_ne hN hperf hmin M.2 M0.2 hne hx hm0).eq
        exact (Subgroup.mem_centralizer_singleton_iff.mp (this hy))
      have hbC : b⁻¹ ∈ Subgroup.centralizer ((M0 : Subgroup Q) : Set Q) := by
        have : (⨆ (M : I) (_ : M ∈ F), (M : Subgroup Q)) ≤ Subgroup.centralizer ((M0 : Subgroup Q)
            : Set Q) := by
          refine iSup₂_le fun M hM x hx => ?_
          have hne : (M : Subgroup Q) ≠ M0 := fun h => hM0 (Subtype.ext h ▸ hM)
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          exact (minS_commute_of_ne hN hperf hmin M.2 M0.2 hne hx hy).eq.symm
        exact this (inv_mem hb)
      refine ⟨m0 * b, ?_, ?_⟩
      · have h1 : (M0 : Subgroup Q) ≤ ⨆ (M : I) (_ : M ∈ insert M0 F), (M : Subgroup Q) :=
          le_iSup₂_of_le M0 (Finset.mem_insert_self _ _) le_rfl
        have h2 : (⨆ (M : I) (_ : M ∈ F), (M : Subgroup Q)) ≤
            ⨆ (M : I) (_ : M ∈ insert M0 F), (M : Subgroup Q) :=
          iSup₂_le fun M hM => le_iSup₂_of_le M (Finset.mem_insert_of_mem hM) le_rfl
        exact Subgroup.mul_mem _ (h1 hm0) (h2 hb)
      · intro M hM
        rcases Finset.mem_insert.mp hM with rfl | hM
        · have : (m0 * b)⁻¹ * g = b⁻¹ * (m0⁻¹ * g) := by group
          rw [this]; exact Subgroup.mul_mem _ hbC hm0c
        · have hne : (M : Subgroup Q) ≠ M0 := fun h => hM0 (Subtype.ext h ▸ hM)
          have e : (m0 * b)⁻¹ * g = m0⁻¹ * (b⁻¹ * g) := by
            rw [mul_inv_rev, mul_assoc, ← mul_assoc b⁻¹, ← mul_assoc m0⁻¹,
              ((hcommF b (by exact hb)).symm.inv_inv).eq]
          rw [e]
          refine Subgroup.mul_mem _ ?_ (hbF M hM)
          rw [Subgroup.mem_centralizer_iff]
          intro x hx
          exact ((minS_commute_of_ne hN hperf hmin M.2 M0.2 hne hx hm0).inv_right).eq
  obtain ⟨b, hb, hbF⟩ := key Finset.univ
  simp only [Finset.mem_univ, iSup_pos] at hb
  rw [QSS.Comp.iSup_minS hN bot_le hperf hmin] at hb
  have hcN : b⁻¹ * g ∈ Subgroup.centralizer (N : Set Q) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [← QSS.Comp.iSup_minS hN bot_le hperf hmin] at hh
    refine Subgroup.iSup_induction _ (C := fun h => h * (b⁻¹ * g) = (b⁻¹ * g) * h) hh
      (fun M x hx => Subgroup.mem_centralizer_iff.mp (hbF M (Finset.mem_univ M)) x hx) (by simp)
      (fun a c ha hc => by rw [mul_assoc, hc, ← mul_assoc, ha, mul_assoc])
  have : g = b * (b⁻¹ * g) := by group
  rw [this]
  exact Subgroup.mul_mem_sup hb hcN

end Final

end Core

/-- Components of the quotient pull back to components. -/
theorem isMinS_comap_bot {A B : Subgroup G} [A.Normal] [B.Normal] (hAB : A ≤ B)
    {Mb : Subgroup (G ⧸ A)} (h : QSS.Comp.IsMinS (B.map (QuotientGroup.mk' A)) ⊥ Mb) :
    QSS.Comp.IsMinS B A (Mb.comap (QuotientGroup.mk' A)) := by
  have hsurj : Function.Surjective (QuotientGroup.mk' A) := QuotientGroup.mk'_surjective A
  have hc : ∀ P : Subgroup G, A ≤ P →
      (P.map (QuotientGroup.mk' A)).comap (QuotientGroup.mk' A) = P := fun P hP => by
    rw [QuotientGroup.comap_map_mk']; exact sup_eq_right.mpr hP
  have hmc : (Mb.comap (QuotientGroup.mk' A)).map (QuotientGroup.mk' A) = Mb :=
    Subgroup.map_comap_eq_self_of_surjective hsurj _
  obtain ⟨hZM, hMN, hNn, hmin⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : A ≤ Mb.comap (QuotientGroup.mk' A) := fun a ha => by
      show QuotientGroup.mk' A a ∈ Mb
      have e : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [e]; exact Mb.one_mem
    refine lt_of_le_of_ne hle fun h => hZM.ne ?_
    have := congrArg (Subgroup.map (QuotientGroup.mk' A)) h
    rw [hmc, QuotientGroup.map_mk'_self] at this
    exact this
  · exact (Subgroup.comap_mono hMN).trans (hc B hAB).le
  · rw [Subgroup.le_normalizer_iff]
    intro x hx y hy
    have := Subgroup.le_normalizer_iff.mp hNn (QuotientGroup.mk' A x) ⟨x, hx, rfl⟩
      (QuotientGroup.mk' A y) hy
    show QuotientGroup.mk' A (x * y * x⁻¹) ∈ Mb
    simpa using this
  · intro J hAJ hJM hJn
    have hJc := hc J hAJ
    have hn : (B.map (QuotientGroup.mk' A)) ≤
        Subgroup.normalizer ((J.map (QuotientGroup.mk' A) : Subgroup (G ⧸ A)) : Set (G ⧸ A)) := by
      rw [Subgroup.le_normalizer_iff]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨x * y * x⁻¹, Subgroup.le_normalizer_iff.mp hJn x hx y hy, by simp⟩
    rcases hmin (J.map (QuotientGroup.mk' A)) bot_le
      ((Subgroup.map_mono hJM).trans (hmc.le)) hn with h | h
    · left; rw [← hJc, h, MonoidHom.comap_bot, QuotientGroup.ker_mk']
    · right; rw [← hJc, h]

theorem card_comps_map {A B : Subgroup G} [A.Normal] [B.Normal] [Finite G] (hAB : A ≤ B)
    (hc : Nat.card {M : Subgroup G // QSS.Comp.IsMinS B A M} < 3) :
    Nat.card {M : Subgroup (G ⧸ A) // QSS.Comp.IsMinS (B.map (QuotientGroup.mk' A)) ⊥ M} < 3 := by
  have hsurj : Function.Surjective (QuotientGroup.mk' A) := QuotientGroup.mk'_surjective A
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  haveI : Finite {M : Subgroup G // QSS.Comp.IsMinS B A M} := inferInstance
  refine lt_of_le_of_lt (Nat.card_le_card_of_injective
    (fun M : {M : Subgroup (G ⧸ A) // QSS.Comp.IsMinS (B.map (QuotientGroup.mk' A)) ⊥ M} =>
      (⟨M.1.comap (QuotientGroup.mk' A), isMinS_comap_bot hAB M.2⟩ :
        {M : Subgroup G // QSS.Comp.IsMinS B A M})) ?_) hc
  intro M₁ M₂ h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  simp only at h'
  rw [← Subgroup.map_comap_eq_self_of_surjective hsurj M₁.1,
    ← Subgroup.map_comap_eq_self_of_surjective hsurj M₂.1, h']

theorem mem_sup_cmod_of_map {A B : Subgroup G} [A.Normal] [B.Normal] {g : G}
    (h : QuotientGroup.mk' A g ∈ B.map (QuotientGroup.mk' A) ⊔
      Subgroup.centralizer ((B.map (QuotientGroup.mk' A) : Subgroup (G ⧸ A)) : Set (G ⧸ A))) :
    g ∈ B ⊔ cmod B A := by
  haveI : (B.map (QuotientGroup.mk' A)).Normal := Subgroup.Normal.map ‹_› _
      (QuotientGroup.mk'_surjective A)
  obtain ⟨n, hn, c, hcc, hnc'⟩ := Subgroup.mem_sup_of_normal_left.mp h
  obtain ⟨b, hb, rfl⟩ := hn
  have hbg : b⁻¹ * g ∈ cmod B A := by
    have e : QuotientGroup.mk' A (b⁻¹ * g) = c := by
      rw [map_mul, map_inv, ← hnc', inv_mul_cancel_left]
    exact Subgroup.mem_comap.mpr (e ▸ hcc)
  have e2 : g = b * (b⁻¹ * g) := (mul_inv_cancel_left b g).symm
  rw [e2]
  exact Subgroup.mul_mem_sup hb hbg

theorem solRes_le_sup_cmod (hO : NikolovSegal.OutDerivedBound.{u}) [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hAB : A < B)
    (hmin : ∀ M : Subgroup G, M.Normal → A ≤ M → M ≤ B → M = A ∨ M = B)
    (hnc : ¬ ⁅B, B⁆ ≤ A) (hc : Nat.card {M : Subgroup G // QSS.Comp.IsMinS B A M} < 3) :
    solRes G ≤ B ⊔ cmod B A := by
  have hsurj : Function.Surjective (QuotientGroup.mk' A) := QuotientGroup.mk'_surjective A
  have hcm : ∀ P : Subgroup G, A ≤ P →
      (P.map (QuotientGroup.mk' A)).comap (QuotientGroup.mk' A) = P := fun P hP => by
    rw [QuotientGroup.comap_map_mk']; exact sup_eq_right.mpr hP
  haveI hNn : (B.map (QuotientGroup.mk' A)).Normal := Subgroup.Normal.map ‹_› _ hsurj
  have hN : (⊥ : Subgroup (G ⧸ A)) < B.map (QuotientGroup.mk' A) := by
    refine lt_of_le_of_ne bot_le fun h => hAB.not_ge ?_
    have := (Subgroup.map_le_iff_le_comap).mp h.symm.le
    rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this
  have hmin' : ∀ M : Subgroup (G ⧸ A), M.Normal → (⊥ : Subgroup (G ⧸ A)) ≤ M →
      M ≤ B.map (QuotientGroup.mk' A) → M = ⊥ ∨ M = B.map (QuotientGroup.mk' A) := by
    intro M hM _ hMB
    have hAM : A ≤ M.comap (QuotientGroup.mk' A) := fun a ha => by
      show QuotientGroup.mk' A a ∈ M
      have e : QuotientGroup.mk' A a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [e]; exact M.one_mem
    have hMB' : M.comap (QuotientGroup.mk' A) ≤ B :=
      (Subgroup.comap_mono hMB).trans (hcm B hAB.le).le
    have hme : (M.comap (QuotientGroup.mk' A)).map (QuotientGroup.mk' A) = M :=
      Subgroup.map_comap_eq_self_of_surjective hsurj _
    rcases hmin _ (hM.comap _) hAM hMB' with h | h
    · left; rw [← hme, h, QuotientGroup.map_mk'_self]
    · right; rw [← hme, h]
  have hperf : ⁅B.map (QuotientGroup.mk' A), B.map (QuotientGroup.mk' A)⁆ =
      B.map (QuotientGroup.mk' A) := by
    rcases hmin' _ (Subgroup.commutator_normal _ _) bot_le (Subgroup.commutator_le_self _) with h |
        h
    · exfalso; apply hnc
      rw [← Subgroup.map_commutator] at h
      have := (Subgroup.map_le_iff_le_comap).mp h.le
      rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this
    · exact h
  have hc' := card_comps_map hAB.le hc
  have hP : ⁅(solRes G).map (QuotientGroup.mk' A), (solRes G).map (QuotientGroup.mk' A)⁆ =
      (solRes G).map (QuotientGroup.mk' A) := by
    rw [← Subgroup.map_commutator, solRes_perfect_narrow]
  have key := perfect_le_sup_centralizer hN hperf hmin' hO hc' _ hP
  intro g hg
  exact mem_sup_cmod_of_map (key ⟨g, hg, rfl⟩)

end NikolovSegal.RelComm.AcceptSeries
