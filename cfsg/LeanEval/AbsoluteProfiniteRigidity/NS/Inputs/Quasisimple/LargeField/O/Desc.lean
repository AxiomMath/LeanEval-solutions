module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.OmCore
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Layers

/-!
# Descent of semilinear similarities to `PΩ` and the AutCover assembly (node `om_lf_desc`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {K : Type} [Field K] [Finite K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem o_map_eq_of_le {G : Type*} [Group G] [Finite G] (f : G ≃* G) {H : Subgroup G}
    (hle : H.map f.toMonoidHom ≤ H) : H.map f.toMonoidHom = H := by
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [Subgroup.card_map_of_injective f.injective]

/-- `ℓ σ(·) ℓ⁻¹` preserves `OG`. -/
@[expose] def OHs (M₀ : Matrix κ κ K) (ℓ : GL (OI m κ) K) (σ : K ≃+* K) : Prop :=
  ∀ x ∈ OG m M₀, omAut ℓ σ x ∈ OG m M₀

theorem OHs.map_OG {M₀ : Matrix κ κ K} {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ) :
    (OG m M₀).map (omAut ℓ σ).toMonoidHom ≤ OG m M₀ := by
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

theorem OHs.map_OmG {M₀ : Matrix κ κ K} {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ) :
    (OmG m M₀).map (omAut ℓ σ).toMonoidHom = OmG m M₀ := by
  have hle : (OmG m M₀).map (omAut ℓ σ).toMonoidHom ≤ OmG m M₀ := by
    unfold OmG
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono h.map_OG h.map_OG
  exact o_map_eq_of_le _ hle

/-- The automorphism of `Ω` induced by `ℓ σ(·) ℓ⁻¹`. -/
@[expose] noncomputable def omRes (M₀ : Matrix κ κ K) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (h : OHs M₀ ℓ σ) : MulAut (OmG m M₀) :=
  ((omAut ℓ σ).subgroupMap (OmG m M₀)).trans (MulEquiv.subgroupCongr h.map_OmG)

theorem omRes_val (M₀ : Matrix κ κ K) {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ)
    (x : OmG m M₀) : ((omRes M₀ h x : OmG m M₀) : GL (OI m κ) K) = omAut ℓ σ x := rfl

/-- Scalars of `Ω`. -/
@[expose] def OSc (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (K : Type) [Field K]
    (M₀ : Matrix κ κ K) : Subgroup (OmG m M₀) :=
  (StatedScalars (OI m κ) K).subgroupOf (OmG m M₀)

theorem omAut_scalar (ℓ : GL (OI m κ) K) (σ : K ≃+* K) (a : Kˣ) :
    omAut ℓ σ (Matrix.GeneralLinearGroup.scalar (OI m κ) a) =
      Matrix.GeneralLinearGroup.scalar (OI m κ) (Units.map σ.toMonoidHom a) := by
  have h1 : omMap σ (Matrix.GeneralLinearGroup.scalar (OI m κ) a) =
      Matrix.GeneralLinearGroup.scalar (OI m κ) (Units.map σ.toMonoidHom a) := by
    apply Units.ext
    rw [coe_omMap, Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hc : Matrix.GeneralLinearGroup.scalar (OI m κ) (Units.map σ.toMonoidHom a) ∈
      Subgroup.center (GL (OI m κ) K) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨_, rfl⟩
  rw [omAut_apply]
  show ℓ * omMap σ _ * ℓ⁻¹ = _
  rw [h1, Subgroup.mem_center_iff.1 hc ℓ, mul_assoc, mul_inv_cancel, mul_one]

theorem OHs.map_OSc {M₀ : Matrix κ κ K} {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ) :
    (OSc m κ K M₀).map (omRes M₀ h).toMonoidHom = OSc m κ K M₀ := by
  apply o_map_eq_of_le (omRes M₀ h)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := (Subgroup.mem_subgroupOf.1 hx)
  rw [OSc, Subgroup.mem_subgroupOf]
  show omAut ℓ σ x ∈ _
  rw [← ha, omAut_scalar]
  exact ⟨_, rfl⟩

instance {M₀ : Matrix κ κ K} : (OSc m κ K M₀).Normal := inferInstanceAs ((StatedScalars (OI m κ) K).subgroupOf (OmG m M₀)).Normal

/-- The induced automorphism of `PΩ = Ω / (Ω ∩ scalars)`. -/
@[expose] noncomputable def omDesc (M₀ : Matrix κ κ K) {ℓ : GL (OI m κ) K} {σ : K ≃+* K}
    (h : OHs M₀ ℓ σ) : MulAut (OmG m M₀ ⧸ OSc m κ K M₀) :=
  QuotientGroup.congr _ _ (omRes M₀ h) h.map_OSc

theorem omDesc_mk (M₀ : Matrix κ κ K) {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ)
    (x : OmG m M₀) : omDesc M₀ h (x : OmG m M₀ ⧸ OSc m κ K M₀) = ((omRes M₀ h x : OmG m M₀) :
      OmG m M₀ ⧸ OSc m κ K M₀) := rfl

theorem OHs.cmul {M₀ : Matrix κ κ K} {ℓ : GL (OI m κ) K} {σ : K ≃+* K} (h : OHs M₀ ℓ σ)
    {c : GL (OI m κ) K} (hc : c ∈ OG m M₀) : OHs M₀ (c * ℓ) σ := by
  intro x hx
  rw [omAut_mul]
  exact mul_mem (mul_mem hc (h x hx)) (inv_mem hc)

theorem omRes_prodFin_aux {G : Type*} [Group G] {H : Type*} [Group H] (f : G →* H) {n : ℕ}
    (t : Fin n → G) : f (prodFin t) = prodFin fun i => f (t i) := by
  simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]

/-- **Assembly.** Covering of `PΩ` from the covering `OCov` and a standard form. -/
theorem o_autCover_proj (M₀ : Matrix κ κ K) {L : ℕ}
    (hcov : OCov m κ K M₀ (OmG m M₀ : Set (GL (OI m κ) K)) (OmG m M₀ : Set (GL (OI m κ) K)) L)
    (hstd : ∀ β : MulAut (OmG m M₀ ⧸ OSc m κ K M₀), ∃ g : OmG m M₀ ⧸ OSc m κ K M₀,
      ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL κ K) (h : OHs M₀ (stdLev (m := m) 1 1 δ ν H) σ),
        β = MulAut.conj g * omDesc M₀ h) :
    AutCover (OmG m M₀ ⧸ OSc m κ K M₀) L := by
  refine autCover_of_standard
    {γ | ∃ (σ : K ≃+* K) (δ ν : Kˣ) (H : GL κ K) (h : OHs M₀ (stdLev (m := m) 1 1 δ ν H) σ),
      γ = omDesc M₀ h} (fun β => ?_) L (fun γ hγ => ?_)
  · obtain ⟨g, σ, δ, ν, H, h, e⟩ := hstd β
    exact ⟨g, _, ⟨σ, δ, ν, H, h, rfl⟩, e⟩
  · choose σ δ ν H h he using hγ
    obtain ⟨c, hcΩ, hc⟩ := hcov σ δ ν H (fun i => h i)
    refine ⟨fun i => ((⟨c i, hcΩ i⟩ : OmG m M₀) : OmG m M₀ ⧸ OSc m κ K M₀), fun g => ?_⟩
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨x, hxX, hx⟩ := hc g0 g0.2
    refine ⟨fun i => ((⟨x i, hxX i⟩ : OmG m M₀) : OmG m M₀ ⧸ OSc m κ K M₀), ?_⟩
    set t : Fin L → OmG m M₀ := fun i => twComm (MulAut.conj (⟨c i, hcΩ i⟩ : OmG m M₀) *
      omRes M₀ (h i)) ⟨x i, hxX i⟩ with ht
    have h1 : g0 = prodFin t := by
      apply Subtype.ext
      have := omRes_prodFin_aux (OmG m M₀).subtype t
      simp only [Subgroup.subtype_apply] at this
      rw [this, hx]
      congr 1
    have h2 := omRes_prodFin_aux (QuotientGroup.mk' (OSc m κ K M₀)) t
    rw [h1]
    refine h2.trans (congrArg prodFin (funext fun i => ?_))
    simp only [he, omDesc_mk, ht, twComm, map_mul, map_inv, MulAut.mul_apply, MulAut.conj_apply,
      QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv]

end NikolovSegal.Quasisimple.LargeField.O
