module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OmegaFrame
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Groups

/-!
# Forms families: orthogonal groups `Ω(Q)` (corpus model `StatedOmega Q`), generic facts

`BLUEPRINT-MSForms.md` §4.  For a quadratic form `Q` on `ι → K` with nondegenerate polar form,
`Ŝ = StatedOmega Q = [O(Q), O(Q)]`; the scheme form is `B = polarBilin Q` (symmetric, `ε = 1`,
`σ = id`), the orbit group is the linear normaliser of `Ω`.  Irreducibility needs two orthogonal
hyperbolic pairs (`HasTwoHyp`; Siegel/Eichler transformations `x ↦ x + B(x,u) v - B(x,v) u - Q(v) B(x,u) u`,
`u` singular, `v ⊥ u`, lie in `Ω`).  Main results: `statedOmega_eq_commutator`, `statedOmega_irred`,
`statedOmega_scalarComm`.

**References.** Kleidman–Liebeck, §2.5 (orthogonal groups), Prop. 2.5.x; Taylor, *The geometry of the classical groups*, Ch. 11.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- The linear normaliser of `Ω(Q)` (orbit group). -/
def omegaNorm (Q : QuadraticForm K (ι → K)) : Subgroup (GL ι K) :=
  Subgroup.normalizer (StatedOmega (⇑Q) : Set (GL ι K))

/-- `Q` has two mutually orthogonal hyperbolic pairs. -/
def HasTwoHyp (Q : QuadraticForm K (ι → K)) : Prop :=
  ∃ e₁ f₁ e₂ f₂ : ι → K, Q e₁ = 0 ∧ Q f₁ = 0 ∧ Q e₂ = 0 ∧ Q f₂ = 0 ∧
    QuadraticMap.polar Q e₁ f₁ = 1 ∧ QuadraticMap.polar Q e₂ f₂ = 1 ∧
    QuadraticMap.polar Q e₁ e₂ = 0 ∧ QuadraticMap.polar Q e₁ f₂ = 0 ∧
    QuadraticMap.polar Q f₁ e₂ = 0 ∧ QuadraticMap.polar Q f₁ f₂ = 0

variable (Q : QuadraticForm K (ι → K))

/-- The polar form of a quadratic form is `1`-hermitian (symmetric) with respect to `σ = id`. -/
theorem polarBilin_herm : IsEpsHermitian (RingHom.id K) 1 (QuadraticMap.polarBilin Q) where
  invol _ := rfl
  symm u v := by
    simp only [QuadraticMap.polarBilin_apply_apply, one_mul, RingHom.id_apply]
    exact QuadraticMap.polar_comm _ _ _

/-- A nondegenerate polar form is nondegenerate on the whole space (`NondegOn … ⊤`). -/
theorem polarBilin_nondegOn (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
  fun u _ h => hnd.1 u fun w => h w trivial

/-- The corpus `isometryCore Q` is the isometry group `isomQ Q`. -/
theorem isometryCore_eq_isomQ : CFSG.MatrixModel.isometryCore (⇑Q) = isomQ Q :=
  Subgroup.closure_eq (isomQ Q)

/-- `Ω(Q)` is the commutator subgroup `[O(Q), O(Q)]` of the isometry group. -/
theorem statedOmega_eq_commutator : StatedOmega (⇑Q) = ⁅isomQ Q, isomQ Q⁆ := by
  change ⁅CFSG.MatrixModel.isometryCore (⇑Q), CFSG.MatrixModel.isometryCore (⇑Q)⁆ = _
  rw [isometryCore_eq_isomQ]

/-- Elements of \`Ω(Q)\` have determinant one (it is a commutator subgroup). -/
theorem statedOmega_det (g : GL ι K) (hg : g ∈ StatedOmega (⇑Q)) :
    (g : Matrix ι ι K).det = 1 := by
  have : StatedOmega (⇑Q) ≤ (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ).ker := by
    rw [statedOmega_eq_commutator]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have h : (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ) g = 1 := this hg
  rw [← Matrix.GeneralLinearGroup.val_det_apply, h, Units.val_one]

/-- `Ω(Q)` is contained in the isometry group `O(Q)`. -/
theorem statedOmega_le_isomQ : StatedOmega (⇑Q) ≤ isomQ Q := by
  rw [statedOmega_eq_commutator]
  refine Subgroup.commutator_le.2 fun a ha b hb => ?_
  rw [commutatorElement_def]
  exact (isomQ Q).mul_mem ((isomQ Q).mul_mem ((isomQ Q).mul_mem ha hb) ((isomQ Q).inv_mem ha))
    ((isomQ Q).inv_mem hb)

/-- Isometries of `Q` are isometries of its polar form. -/
theorem isomQ_le_isomGL : isomQ Q ≤ isomGL (QuadraticMap.polarBilin Q) := by
  intro g hg u v
  have h : ∀ v, Q ((g : Matrix ι ι K) *ᵥ v) = Q v := hg
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  rw [← Matrix.mulVec_add, h, h, h]

/-- If `g` rescales `Q` by `c ≠ 0`, it normalises `Ω(Q)`. -/
theorem omegaNorm_of_scale (g : GL ι K) (c : K) (hc : c ≠ 0)
    (hg : ∀ v, Q ((g : Matrix ι ι K) *ᵥ v) = c * Q v) : g ∈ omegaNorm Q := by
  have hO : ∀ x, x ∈ isomQ Q ↔ g * x * g⁻¹ ∈ isomQ Q := by
    intro x
    have key : ∀ v, Q ((g * x * g⁻¹ : GL ι K) *ᵥ v) = Q v ↔ Q ((x : Matrix ι ι K) *ᵥ
        ((g⁻¹ : GL ι K) *ᵥ v)) = Q ((g⁻¹ : GL ι K) *ᵥ v) := by
      intro v
      have h1 : Q v = c * Q ((g⁻¹ : GL ι K) *ᵥ v) := by
        have := hg ((g⁻¹ : GL ι K) *ᵥ v)
        rwa [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] at this
      have h2 : Q ((g * x * g⁻¹ : GL ι K) *ᵥ v) =
          c * Q ((x : Matrix ι ι K) *ᵥ ((g⁻¹ : GL ι K) *ᵥ v)) := by
        rw [← hg, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h2, h1]
      exact ⟨fun h => mul_left_cancel₀ hc h, fun h => by rw [h]⟩
    constructor
    · intro hx v
      exact (key v).2 (hx _)
    · intro hx v
      have := (key ((g : Matrix ι ι K) *ᵥ v)).1 (hx _)
      simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  have hmap : (isomQ Q).map (MulAut.conj g).toMonoidHom = isomQ Q := by
    ext y
    rw [Subgroup.mem_map_equiv]
    simp only [MulAut.conj_symm_apply]
    rw [hO (g⁻¹ * y * g)]
    simp [mul_assoc]
  have hmapΩ : (StatedOmega (⇑Q)).map (MulAut.conj g).toMonoidHom = StatedOmega (⇑Q) := by
    rw [statedOmega_eq_commutator, Subgroup.map_commutator, hmap]
  rw [omegaNorm, Subgroup.mem_normalizer_iff]
  intro y
  have : g * y * g⁻¹ ∈ (StatedOmega (⇑Q)).map (MulAut.conj g).toMonoidHom ↔ y ∈ StatedOmega (⇑Q) :=
    ⟨fun h => by
      obtain ⟨z, hz, hzy⟩ := h
      have : z = y := by simpa using hzy
      exact this ▸ hz, fun h => ⟨y, h, by simp⟩⟩
  rw [hmapΩ] at this
  exact this.symm

/-- Isometries normalise `Ω = [O, O]`. -/
theorem isomQ_le_omegaNorm : isomQ Q ≤ omegaNorm Q := fun g hg =>
  omegaNorm_of_scale Q g 1 one_ne_zero fun v => by rw [one_mul]; exact hg v

/-- A `HasTwoHyp` form has an `OFrame`. -/
theorem hasTwoHyp_frame (hW : HasTwoHyp Q) :
    ∃ e1 f1 e2 f2, OFrame Q e1 f1 e2 f2 := by
  obtain ⟨e1, f1, e2, f2, q1, q2, q3, q4, b1, b2, c1, c2, c3, c4⟩ := hW
  exact ⟨e1, f1, e2, f2, ⟨q1, q2, q3, q4, by simpa using b1, by simpa using b2, by simpa using c1,
    by simpa using c2, by simpa using c3, by simpa using c4⟩⟩

/-- If the polar form is nondegenerate, `Q` contains two orthogonal hyperbolic pairs and `dim ≥ 6`, then `Ω(Q)` acts irreducibly. -/
theorem statedOmega_irred (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (hW : HasTwoHyp Q)
    (hdim : 6 ≤ Fintype.card ι) :
    IsIrred (StatedOmega (⇑Q)) := by
  obtain ⟨e1, f1, e2, f2, F⟩ := hasTwoHyp_frame Q hW
  have d := uData_of_frame hnd F hdim
  have R := allRoots F d
  intro W hWinv
  by_cases hb : W = ⊥
  · exact Or.inl hb
  refine Or.inr (eq_top_of_roots (fun x w h v hv => ?_) F d R hb)
  refine h.eichFun_mem (fun g hg v hv => ?_) hv
  rw [← statedOmega_eq_commutator] at hg
  exact hWinv g hg v hv

/-- Under the same hypotheses as `statedOmega_irred`, the commutant of `Ω(Q)` consists of scalars. -/
theorem statedOmega_scalarComm (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (hW : HasTwoHyp Q)
    (hdim : 6 ≤ Fintype.card ι) :
    IsScalarCommutant (StatedOmega (⇑Q)) := by
  obtain ⟨e1, f1, e2, f2, F⟩ := hasTwoHyp_frame Q hW
  have d := uData_of_frame hnd F hdim
  have R := allRoots F d
  intro X hX
  refine scalar_of_roots (fun x w h v => ?_) F d R
  refine h.comm (fun g hg => ?_) v
  rw [← statedOmega_eq_commutator] at hg
  exact hX g hg

/-- **Schur for quadratic forms**: `GL`-conjugate absolutely irreducible subgroups of `Ω(Q)` are
conjugate by a similitude of `Q` (polar part: `isSimilitude_of_conj`; the difference `Q∘g - c Q`
has zero polar form, so in characteristic 2 it is `ℓ²` for an `H`-invariant linear form `ℓ`, hence
`0`), and similitudes of `Q` normalise `Ω(Q)`. -/
theorem omegaNorm_of_conj (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (hι : 2 ≤ Fintype.card ι)
    (H : Subgroup (GL ι K)) (g : GL ι K) (hH : H ≤ StatedOmega (⇑Q))
    (hgH : H.map (MulAut.conj g).toMonoidHom ≤ StatedOmega (⇑Q)) (hirr : IsIrred H)
    (hsc : IsScalarCommutant H) : g ∈ omegaNorm Q := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hι
  haveI : Nonempty ι := ⟨i⟩
  have hHO : H ≤ isomQ Q := hH.trans (statedOmega_le_isomQ Q)
  obtain ⟨c, hc, hcB⟩ := isSimilitude_of_conj (polarBilin_herm Q) (polarBilin_nondegOn Q hnd) g
    (hHO.trans (isomQ_le_isomGL Q)) (hgH.trans ((statedOmega_le_isomQ Q).trans (isomQ_le_isomGL Q)))
    hsc ⟨i⟩
  set D : (ι → K) → K := fun v => Q ((g : Matrix ι ι K) *ᵥ v) - c * Q v with hD
  have hDadd : ∀ x y, D (x + y) = D x + D y := by
    intro x y
    have h1 := hcB x y
    simp only [QuadraticMap.polarBilin_apply_apply] at h1
    simp only [hD]
    rw [Matrix.mulVec_add, QuadraticMap.map_add Q ((g : Matrix ι ι K) *ᵥ x), h1,
      QuadraticMap.map_add Q x y]
    ring
  have hDsmul : ∀ (a : K) v, D (a • v) = a * a * D v := by
    intro a v
    simp only [hD]
    rw [Matrix.mulVec_smul, QuadraticMap.map_smul, QuadraticMap.map_smul]
    simp only [smul_eq_mul]
    ring
  have hDinv : ∀ h ∈ H, ∀ v, D ((h : Matrix ι ι K) *ᵥ v) = D v := by
    intro h hh v
    have h' : g * h * g⁻¹ ∈ isomQ Q := by
      have := hgH ⟨h, hh, rfl⟩
      exact (statedOmega_le_isomQ Q) this
    have hq : ∀ w, Q (((g * h * g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) = Q w := h'
    have e : ((g * h * g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ ((g : Matrix ι ι K) *ᵥ v) =
        (g : Matrix ι ι K) *ᵥ ((h : Matrix ι ι K) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      simp only [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        mul_one]
    simp only [hD]
    rw [← e, hq, show Q ((h : Matrix ι ι K) *ᵥ v) = Q v from hHO hh v]
  let W : Submodule K (ι → K) :=
    { carrier := {v | D v = 0}
      add_mem' := fun {x y} hx hy => by simp only [Set.mem_setOf_eq] at *; rw [hDadd, hx, hy, add_zero]
      zero_mem' := by
        have := hDadd 0 0
        simp only [add_zero] at this
        show D 0 = 0
        linear_combination -this
      smul_mem' := fun a v hv => by simp only [Set.mem_setOf_eq] at *; rw [hDsmul, hv, mul_zero] }
  have hWinv : IsInvSub H W := fun h hh v hv => by
    show D _ = 0
    rw [hDinv h hh]; exact hv
  rcases hirr W hWinv with hbot | htop
  · exfalso
    have hone : ∀ h ∈ H, h = 1 := by
      intro h hh
      ext1
      ext a b
      have key : ∀ v, (h : Matrix ι ι K) *ᵥ v = v := by
        intro v
        have h0 : D ((h : Matrix ι ι K) *ᵥ v - v) = 0 := by
          have := hDadd ((h : Matrix ι ι K) *ᵥ v - v) v
          rw [sub_add_cancel, hDinv h hh] at this
          linear_combination -this
        have : ((h : Matrix ι ι K) *ᵥ v - v) ∈ W := h0
        rw [hbot] at this
        exact sub_eq_zero.1 ((Submodule.mem_bot K).1 this)
      have := congrFun (key (Pi.single b 1)) a
      simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using this
    have hX : ∀ h ∈ H, (Matrix.single i i (1 : K)) * (h : Matrix ι ι K) =
        (h : Matrix ι ι K) * Matrix.single i i (1 : K) := by
      intro h hh; rw [hone h hh]; simp
    obtain ⟨d, hd⟩ := hsc _ hX
    have e1 := congrFun (congrFun hd i) i
    have e2 := congrFun (congrFun hd j) j
    simp [Matrix.single_apply, hij, hij.symm] at e1 e2
    exact one_ne_zero (e1.trans e2.symm)
  · apply omegaNorm_of_scale Q g c hc
    intro v
    have : v ∈ W := by rw [htop]; trivial
    have h0 : D v = 0 := this
    simpa [hD, sub_eq_zero] using h0

end NikolovSegal.MS.Forms
