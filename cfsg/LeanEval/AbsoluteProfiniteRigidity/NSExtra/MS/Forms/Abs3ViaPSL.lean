module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Abs3Basic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.ComponentsOfPerfect
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.Reps

/-!
# Case-3 orbits via `APR.exists_reps'` (= `PSL.exists_reps`, proved in `PSLAbsIrr/Reps.lean`)

`BLUEPRINT-MSForms.md` §3 (orbit count O3, case B).

Helpers for `abs3_orbits` (`AbsIrrDeep.lean`).  For `Ŝ ≤ SL(ι)` and `e : ι ≃ Fin n` we embed
`StatedProj Ŝ` into `PSL_n(K)` (`psi`) and show that the case-3 subgroups map into
`PSL.absIrredFamily n K`; when the image modulo scalars is a product of nonabelian simple groups,
two members with `GL_n`-conjugate images are conjugate by an element of the normaliser of `Ŝ`.
The final statement `abs3B_orbits` bounds the number of orbits of such subgroups; the
absolutely irreducible subgroups of case 3 correspond to the Aschbacher classes C5–C8 and S
(Aschbacher 1984; Kleidman–Liebeck, ch. 4), and the counting is the Nikolov–Segal class bound
(Ann. Math. 165 (2007), arXiv 1102.3037) combined with the Liebeck–Shalev style count of
representatives.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

/-- Conjugation `GL_n(K) → Aut(PSL_n(K))` (disambiguated from `Forms.conjAut`). -/
local notation "glConj" => CFSG.LocalAnalysis.ComponentInitial.LinearFlag.conjAut

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

section Reindex

variable {n : ℕ} (e : ι ≃ Fin n)

/-- Reindexing of `GL` along a bijection. -/
noncomputable def glRe : GL ι K ≃* GL (Fin n) K :=
  Units.mapEquiv (Matrix.reindexAlgEquiv K K e).toMulEquiv

/-- Underlying matrix of `glRe e g`: the reindexing of `g` along `e`. -/
theorem coe_glRe (g : GL ι K) :
    ((glRe e g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Matrix.reindexAlgEquiv K K e g := rfl

/-- Reindexing along `e` preserves the determinant. -/
theorem det_glRe (g : GL ι K) : ((glRe e g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det =
    (g : Matrix ι ι K).det := by
  rw [coe_glRe]; simp

/-- Reindexing sends scalar matrices to scalar matrices. -/
theorem glRe_scalar (a : Kˣ) :
    glRe e (Matrix.GeneralLinearGroup.scalar ι a) = Matrix.GeneralLinearGroup.scalar (Fin n) a := by
  ext i j
  simp [coe_glRe, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply]

/-- Reindexed matrices act on reindexed vectors: `glRe e g *ᵥ (u ∘ e.symm) = (g *ᵥ u) ∘ e.symm`. -/
theorem glRe_mulVec (g : GL ι K) (u : ι → K) :
    (glRe e g : Matrix (Fin n) (Fin n) K) *ᵥ (u ∘ e.symm) = ((g : Matrix ι ι K) *ᵥ u) ∘ e.symm := by
  rw [coe_glRe]
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  rw [Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

variable {Ŝ : Subgroup (GL ι K)}

/-- The embedding `Ŝ → SL_n(K)` for `Ŝ ≤ SL(ι)`. -/
noncomputable def psiS (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) :
    Ŝ →* SpecialLinearGroup (Fin n) K where
  toFun s := ⟨(glRe e (s : GL ι K) : Matrix (Fin n) (Fin n) K), by
    rw [det_glRe]; exact hdet _ s.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    simp only [Subgroup.coe_mul, map_mul, Units.val_mul]; rfl)

/-- Underlying matrix of `psiS e hdet s` is the reindexing of `s`. -/
theorem coe_psiS (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) (s : Ŝ) :
    ((psiS e hdet s : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (glRe e (s : GL ι K) : Matrix (Fin n) (Fin n) K) := rfl

/-- `psiS e hdet s` is a scalar matrix iff `s` is a scalar in `GL ι K`. -/
theorem psiS_mem_scalars_iff (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) (s : Ŝ) :
    psiS e hdet s ∈ scalars n K ↔ (s : GL ι K) ∈ StatedScalars ι K := by
  constructor
  · rintro ⟨c, -, hc⟩
    rw [coe_psiS] at hc
    have h1 : glRe e (s : GL ι K) = Matrix.GeneralLinearGroup.scalar (Fin n) c :=
      Units.ext (by rw [hc]; rfl)
    refine ⟨c, ?_⟩
    apply (glRe e).injective
    rw [glRe_scalar]; exact h1.symm
  · rintro ⟨a, ha⟩
    have h1 : glRe e (s : GL ι K) = Matrix.GeneralLinearGroup.scalar (Fin n) a := by
      rw [← ha, glRe_scalar]
    refine ⟨a, ?_, by rw [coe_psiS, h1]; rfl⟩
    have hd := hdet _ s.2
    rw [← ha] at hd
    rw [← det_glRe e, glRe_scalar] at hd
    simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
    exact Units.ext (by simpa using hd)

/-- The embedding `StatedProj Ŝ → PSL_n(K)`. -/
noncomputable def psi (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) :
    StatedProj Ŝ →* projectiveSL n K :=
  QuotientGroup.lift _ ((proj n K).comp (psiS e hdet)) (by
    intro s hs
    exact (proj_eq_one_iff).2 ((psiS_mem_scalars_iff e hdet s).2 hs))

/-- `psi` is compatible with the projections `projS` and `proj`. -/
theorem psi_projS (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) (s : Ŝ) :
    psi e hdet (projS Ŝ s) = proj n K (psiS e hdet s) := rfl

/-- The embedding `psi` of `StatedProj Ŝ` into `PSL_n(K)` is injective. -/
theorem psi_injective (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) :
    Function.Injective (psi e hdet) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective z
  have h1 : proj n K (psiS e hdet s) = 1 := hz
  exact (QuotientGroup.eq_one_iff _).2
    ((psiS_mem_scalars_iff e hdet s).1 (proj_eq_one_iff.1 h1))

/-- Membership in the preimage `liftS Ŝ L`: `h` is the image of some `s ∈ Ŝ` projecting into `L`. -/
theorem mem_liftS_iff {L : Subgroup (StatedProj Ŝ)} {h : GL ι K} :
    h ∈ liftS Ŝ L ↔ ∃ s : Ŝ, projS Ŝ s ∈ L ∧ (s : GL ι K) = h := by
  simp [liftS, Subgroup.mem_map]

/-- Irreducibility of \`H\` transfers to invariant subspaces of the reindexed matrices. -/
theorem irred_transfer {H : Subgroup (GL ι K)} (hH : IsIrred H) (W : Submodule K (Fin n → K))
    (hW : ∀ h ∈ H, ∀ w ∈ W, (glRe e h : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let W₀ : Submodule K (ι → K) := W.comap (LinearMap.funLeft K K e.symm)
  have hinv : IsInvSub H W₀ := by
    intro h hh v hv
    have hv' : v ∘ e.symm ∈ W := hv
    have := hW h hh _ hv'
    rw [glRe_mulVec] at this
    exact this
  rcases hH W₀ hinv with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    have h1 : w ∘ e ∈ W₀ := by
      show (w ∘ e) ∘ e.symm ∈ W
      simpa [Function.comp_def] using hw
    rw [h] at h1
    have h2 := (Submodule.mem_bot K).1 h1
    refine (Submodule.mem_bot K).2 (funext fun i => ?_)
    have := congr_fun h2 (e.symm i)
    simpa using this
  · right
    rw [eq_top_iff]
    intro w _
    have h1 : w ∘ e ∈ W₀ := h ▸ Submodule.mem_top
    have h2 : (w ∘ e) ∘ e.symm ∈ W := h1
    simpa [Function.comp_def] using h2

section Family

variable [Fintype K] [DecidableEq K]

/-- Elements of `Ŝ` projecting into `L` map under `psiS` into the lift of the image of `L` in `PSL_n(K)`. -/
theorem psiS_mem_lift (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) {L : Subgroup (StatedProj Ŝ)}
    (s : Ŝ) (hs : projS Ŝ s ∈ L) :
    psiS e hdet s ∈ NikolovSegal.MS.PSL.lift (L.map (psi e hdet)) :=
  ⟨projS Ŝ s, hs, rfl⟩

/-- The image in \`PSL_n(K)\` of a case-3 subgroup is in absolutely irreducible family. -/
theorem psi_mem_absIrredFamily (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1)
    {L : Subgroup (StatedProj Ŝ)} (hL : L ∈ D3 Ŝ) :
    L.map (psi e hdet) ∈ NikolovSegal.MS.PSL.absIrredFamily n K := by
  obtain ⟨hcs, hne, hs, hc⟩ := hL
  have hirr : IsIrred (liftS Ŝ L) := isIrred_of_semisimple_scalarComm hs hc
  have hirr' : ∀ W : Submodule K (Fin n → K),
      NikolovSegal.MS.PSL.IsInvSub (NikolovSegal.MS.PSL.lift (L.map (psi e hdet))) W →
      W = ⊥ ∨ W = ⊤ := by
    intro W hW
    refine irred_transfer e hirr W fun h hh w hw => ?_
    obtain ⟨s, hsL, rfl⟩ := mem_liftS_iff.1 hh
    exact hW _ (psiS_mem_lift e hdet s hsL) w hw
  refine ⟨isCharSimpleSub_map (psi_injective e hdet) hcs, ?_, ?_, ?_⟩
  · intro htop
    apply hne
    apply Subgroup.map_injective (psi_injective e hdet)
    rw [htop]
    refine (top_le_iff.1 ?_).symm
    rw [← htop]
    exact Subgroup.map_mono le_top
  · intro W hW
    rcases hirr' W hW with rfl | rfl
    · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
    · exact ⟨⊥, fun _ _ v hv => by rw [(Submodule.mem_bot K).1 hv, Matrix.mulVec_zero]; exact zero_mem _,
        isCompl_top_bot⟩
  · intro X hX
    let f := Matrix.reindexAlgEquiv K K e
    have hY : f.symm X ∈ commutant (liftS Ŝ L) := by
      intro h hh
      obtain ⟨s, hsL, rfl⟩ := mem_liftS_iff.1 hh
      apply f.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact hX _ (psiS_mem_lift e hdet s hsL)
    obtain ⟨c, hc'⟩ := hc _ hY
    refine ⟨c, ?_⟩
    have := congrArg f hc'
    rw [AlgEquiv.apply_symm_apply] at this
    rw [this]
    simp

/-- If the images of `L₁` in `PSL_n(K)` are conjugated by `glRe e B` into the image of `L₂`, then conjugating `h ∈ liftS Ŝ L₁` by `B` lies in `liftS Ŝ L₂` up to a scalar factor. -/
theorem conj_mem_mul_scalar (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1)
    {L₁ L₂ : Subgroup (StatedProj Ŝ)} {B : GL ι K}
    (hB : (L₁.map (psi e hdet)).map (glConj n K (glRe e B)).toMonoidHom ≤ L₂.map (psi e hdet))
    {h : GL ι K} (hh : h ∈ liftS Ŝ L₁) :
    ∃ h₂ ∈ liftS Ŝ L₂, ∃ a : Kˣ,
      B * h * B⁻¹ = h₂ * Matrix.GeneralLinearGroup.scalar ι a := by
  obtain ⟨s, hs, rfl⟩ := mem_liftS_iff.1 hh
  have hx : glConj n K (glRe e B) (psi e hdet (projS Ŝ s)) ∈ L₂.map (psi e hdet) :=
    hB ⟨_, ⟨projS Ŝ s, hs, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨s₂, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨s₂, mem_liftS_iff.2 ⟨s₂, hy, rfl⟩, ?_⟩
  have hyx' : proj n K (psiS e hdet s₂) =
      glConj n K (glRe e B) (proj n K (psiS e hdet s)) := hyx
  rw [conjAut_proj] at hyx'
  obtain ⟨c, -, hc⟩ := proj_eq_proj_iff.1 hyx'
  refine ⟨c, ?_⟩
  apply (glRe e).injective
  simp only [map_mul, glRe_scalar]
  apply Units.ext
  have h3 : ((CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K
        (glRe e B) (psiS e hdet s) : SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (psiS e hdet s₂ : Matrix (Fin n) (Fin n) K) * Matrix.scalar (Fin n) (c : K) := by
    have : CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K
        (glRe e B) (psiS e hdet s) = psiS e hdet s₂ * ((psiS e hdet s₂)⁻¹ *
        CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation n K
        (glRe e B) (psiS e hdet s)) := by group
    rw [this, Matrix.SpecialLinearGroup.coe_mul, hc]
  rw [coe_slConjugation] at h3
  simpa [map_mul, coe_psiS] using h3

end Family

section Key

open scoped commutatorElement

/-- If `H` is a product of nonabelian simple groups modulo scalars, then `H/Z` is contained in its own commutator subgroup. -/
theorem modScalars_le_commutator {H : Subgroup (GL ι K)} (hB : AbsIrr.ModScalarsSimpleProd H) :
    AbsIrr.modScalars H ≤ ⁅AbsIrr.modScalars H, AbsIrr.modScalars H⁆ := by
  obtain ⟨-, m, T, -, hT⟩ := hB
  refine le_trans (le_of_eq hT.sup.symm) (iSup_le fun i => ?_)
  haveI := hT.simple i
  calc T i = ⁅T i, T i⁆ := (AbsIrr.cop_comm_eq_self (T i) (hT.nonab i)).symm
    _ ≤ _ := Subgroup.commutator_mono (hT.le i) (hT.le i)

/-- Over a finite field, if `H` is a product of nonabelian simple groups modulo scalars, every `h ∈ H` is a commutator-subgroup element times a central element of `GL`. -/
theorem exists_comm_mul_central [Finite K] {H : Subgroup (GL ι K)}
    (hB : AbsIrr.ModScalarsSimpleProd H) {h : GL ι K} (hh : h ∈ H) :
    ∃ q ∈ ⁅H, H⁆, ∃ z ∈ Subgroup.center (GL ι K), h = q * z := by
  have h1 : AbsIrr.copPi ι K h ∈ AbsIrr.modScalars H := by
    rw [← AbsIrr.copPi_map]; exact ⟨h, hh, rfl⟩
  have h2 := modScalars_le_commutator hB h1
  rw [← AbsIrr.copPi_map, ← Subgroup.map_commutator] at h2
  obtain ⟨q, hq, hqh⟩ := h2
  refine ⟨q, hq, q⁻¹ * h, AbsIrr.copPi_eq_one ?_, by group⟩
  rw [map_mul, map_inv, hqh, inv_mul_cancel]

end Key

/-- Scalar matrices lie in the centre of `GL ι K`. -/
theorem scalar_mem_center (a : Kˣ) :
    Matrix.GeneralLinearGroup.scalar ι a ∈ Subgroup.center (GL ι K) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨a, rfl⟩

/-- Conjugating `q * z` with `z` central equals `(B q B⁻¹) * z`. -/
theorem conj_mul_central {B q z : GL ι K} (hz : z ∈ Subgroup.center (GL ι K)) :
    B * (q * z) * B⁻¹ = (B * q * B⁻¹) * z := by
  have := Subgroup.mem_center_iff.1 hz B
  calc B * (q * z) * B⁻¹ = B * q * (z * B⁻¹) := by simp only [mul_assoc]
    _ = B * q * (B⁻¹ * z) := by
        congr 1
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← this, ← mul_assoc, inv_mul_cancel, one_mul]
    _ = _ := by simp only [mul_assoc]

section Key2

variable {n : ℕ} (e : ι ≃ Fin n) {Ŝ : Subgroup (GL ι K)} [Fintype K] [DecidableEq K]

/-- **Key lemma.**  If two case-3 subgroups have `PSL`-images conjugate by (the reindexing of)
`B ∈ GL ι K`, and the first has image modulo scalars a product of nonabelian simple groups, then
`B` normalises \`Ŝ\` (by \`hconj\`) and conjugates the first into the second. -/
theorem key_conj (hdet : ∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1)
    (hconj : ∀ (H : Subgroup (GL ι K)) (g : GL ι K), H ≤ Ŝ →
      H.map (MulAut.conj g).toMonoidHom ≤ Ŝ → IsIrred H → IsScalarCommutant H →
      g ∈ Subgroup.normalizer (Ŝ : Set (GL ι K)))
    {L₁ L₂ : Subgroup (StatedProj Ŝ)} (h₁ : L₁ ∈ D3 Ŝ)
    (hB₁ : AbsIrr.ModScalarsSimpleProd (liftS Ŝ L₁)) {B : GL ι K}
    (hB : (L₁.map (psi e hdet)).map (glConj n K (glRe e B)).toMonoidHom ≤
      L₂.map (psi e hdet)) :
    B ∈ Subgroup.normalizer (Ŝ : Set (GL ι K)) ∧
      (liftS Ŝ L₁).map (MulAut.conj B).toMonoidHom ≤ liftS Ŝ L₂ := by
  obtain ⟨-, -, hs, hc⟩ := h₁
  have hI := isIrred_of_semisimple_scalarComm hs hc
  have hcomm : (⁅liftS Ŝ L₁, liftS Ŝ L₁⁆).map (MulAut.conj B).toMonoidHom ≤
      ⁅liftS Ŝ L₂, liftS Ŝ L₂⁆ := by
    rw [Subgroup.map_commutator, Subgroup.commutator_le]
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
    obtain ⟨h₁', hh₁, a₁, ha₁⟩ := conj_mem_mul_scalar e hdet hB hg₁
    obtain ⟨h₂', hh₂, a₂, ha₂⟩ := conj_mem_mul_scalar e hdet hB hg₂
    have e1 : (MulAut.conj B).toMonoidHom g₁ = h₁' * Matrix.GeneralLinearGroup.scalar ι a₁ := by
      simpa [MulAut.conj_apply] using ha₁
    have e2 : (MulAut.conj B).toMonoidHom g₂ = h₂' * Matrix.GeneralLinearGroup.scalar ι a₂ := by
      simpa [MulAut.conj_apply] using ha₂
    rw [e1, e2, AbsIrr.cop_comm_mul_central (scalar_mem_center a₁) (scalar_mem_center a₂)]
    exact Subgroup.commutator_mem_commutator hh₁ hh₂
  obtain ⟨k, Q, -, -, hD, hIQ, hSQ⟩ := AbsIrr.components_of_perfect (liftS Ŝ L₁) hI hc hB₁
  have hQI : IsIrred ⁅liftS Ŝ L₁, liftS Ŝ L₁⁆ := hD ▸ hIQ
  have hQS : IsScalarCommutant ⁅liftS Ŝ L₁, liftS Ŝ L₁⁆ := hD ▸ hSQ
  have hnorm : B ∈ Subgroup.normalizer (Ŝ : Set (GL ι K)) :=
    hconj _ B ((AbsIrr.cop_comm_le _).trans (liftS_le Ŝ L₁))
      (hcomm.trans ((AbsIrr.cop_comm_le _).trans (liftS_le Ŝ L₂))) hQI hQS
  refine ⟨hnorm, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨q, hq, z, hz, rfl⟩ := exists_comm_mul_central hB₁ hh
  have hzH : z ∈ liftS Ŝ L₁ := by
    have := (liftS Ŝ L₁).mul_mem ((liftS Ŝ L₁).inv_mem (AbsIrr.cop_comm_le _ hq)) hh
    simpa using this
  have hzS : z ∈ Ŝ := liftS_le Ŝ L₁ hzH
  have hz₂ : z ∈ liftS Ŝ L₂ := by
    refine mem_liftS_iff.2 ⟨⟨z, hzS⟩, ?_, rfl⟩
    have hzsc : z ∈ StatedScalars ι K := by
      rw [StatedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact hz
    have : projS Ŝ ⟨z, hzS⟩ = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hzsc)
    rw [this]; exact one_mem _
  show B * (q * z) * B⁻¹ ∈ liftS Ŝ L₂
  rw [conj_mul_central hz]
  exact (liftS Ŝ L₂).mul_mem (AbsIrr.cop_comm_le _ (hcomm ⟨q, hq, rfl⟩)) hz₂

end Key2

/-- **Case B of `abs3`** via `APR.exists_reps'` (= `PSL.exists_reps`, proved in `PSLAbsIrr/Reps.lean`): the case-3 subgroups of `Ŝ ≤ SL(ι)` whose
image modulo scalars is a product of nonabelian simple groups lie in `≤ |K|^(c n)` orbits of the
normaliser of `Ŝ`. -/
theorem abs3B_orbits (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] [Fintype K]
      (Ŝ : Subgroup (GL ι K)), (∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) → 3 ≤ Fintype.card ι →
      (∀ (H : Subgroup (GL ι K)) (g : GL ι K), H ≤ Ŝ → H.map (MulAut.conj g).toMonoidHom ≤ Ŝ →
        IsIrred H → IsScalarCommutant H → g ∈ Subgroup.normalizer (Ŝ : Set (GL ι K))) →
      SubgroupOrbitBound (Subgroup.normalizer (Ŝ : Set (GL ι K)))
        {Y | Y ∈ abs3 Ŝ ∧ AbsIrr.ModScalarsSimpleProd Y}
        (Fintype.card K ^ (c * Fintype.card ι)) := by
  classical
  obtain ⟨c, hc⟩ := NikolovSegal.MS.APR.exists_reps' hCFSG
  refine ⟨c, fun ι _ _ K _ _ Ŝ hdet hn hconj => ?_⟩
  set n := Fintype.card ι with hnn
  let e : ι ≃ Fin n := Fintype.equivFin ι
  obtain ⟨R0, hR0, hrep⟩ := hc n hn K
  let f : Subgroup (projectiveSL n K) → Subgroup (GL ι K) := fun r =>
    if h : ∃ L ∈ D3 Ŝ, AbsIrr.ModScalarsSimpleProd (liftS Ŝ L) ∧
        ∃ A : GL (Fin n) K, r.map (glConj n K A).toMonoidHom = L.map (psi e hdet)
    then liftS Ŝ h.choose else ⊥
  refine ⟨f '' (R0 : Set (Subgroup (projectiveSL n K))), ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    exact (Set.ncard_image_le (Finset.finite_toSet R0)).trans
      (by rw [Set.ncard_coe_finset]; exact hR0)
  · rintro Y ⟨⟨LY, hLY, rfl⟩, hBY⟩
    obtain ⟨r, hr, A, hA⟩ := hrep _ (psi_mem_absIrredFamily e hdet hLY)
    have hex : ∃ L ∈ D3 Ŝ, AbsIrr.ModScalarsSimpleProd (liftS Ŝ L) ∧
        ∃ A : GL (Fin n) K, r.map (glConj n K A).toMonoidHom = L.map (psi e hdet) :=
      ⟨LY, hLY, hBY, A, hA⟩
    have hfr : f r = liftS Ŝ hex.choose := dif_pos hex
    obtain ⟨hL1, hB1, A1, hA1⟩ := hex.choose_spec
    set L1 := hex.choose
    set B : GL ι K := (glRe e).symm (A * A1⁻¹) with hBdef
    have hgB : glRe e B = A * A1⁻¹ := (glRe e).apply_symm_apply _
    have hcomp : (glConj n K (A * A1⁻¹)).toMonoidHom.comp (glConj n K A1).toMonoidHom =
        (glConj n K A).toMonoidHom := by
      ext x
      show (glConj n K (A * A1⁻¹)) ((glConj n K A1) x) = glConj n K A x
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right]
    have hAeq : (L1.map (psi e hdet)).map (glConj n K (glRe e B)).toMonoidHom =
        LY.map (psi e hdet) := by
      rw [← hA1, hgB, Subgroup.map_map, hcomp, hA]
    have k1 := key_conj e hdet hconj hL1 hB1 (L₂ := LY) (B := B) hAeq.le
    have hAeq' : (LY.map (psi e hdet)).map (glConj n K (glRe e B⁻¹)).toMonoidHom ≤
        L1.map (psi e hdet) := by
      rintro _ ⟨_, hy, rfl⟩
      rw [← hAeq] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have : (glConj n K (glRe e B⁻¹)).toMonoidHom ((glConj n K (glRe e B)).toMonoidHom z) = z := by
        show (glConj n K (glRe e B⁻¹)) ((glConj n K (glRe e B)) z) = z
        rw [← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel]; simp
      rw [this]; exact hz
    have k2 := key_conj e hdet hconj hLY hBY (L₂ := L1) (B := B⁻¹) hAeq'
    refine ⟨liftS Ŝ L1, ⟨r, hr, hfr⟩, B, k1.1, le_antisymm k1.2 ?_⟩
    intro y hy
    have := k2.2 ⟨y, hy, rfl⟩
    refine ⟨B⁻¹ * y * B⁻¹⁻¹, this, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

end Reindex

end NikolovSegal.MS.Forms
