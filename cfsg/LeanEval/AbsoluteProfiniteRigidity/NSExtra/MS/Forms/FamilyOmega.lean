module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilyOmegaAut
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilyOmegaLarge
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrrDeep
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit1
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c

/-!
# Forms families: natural schemes for `PΩ` (odd, plus, minus models)

`BLUEPRINT-MSForms.md` §4.  `ClassNum.oddForm`, `plusForm`, `minusForm` (`NSExtra/T1/ClassNum/Groups.lean`) are the
corpus quadratic forms as `QuadraticForm`s (`oddForm_apply` etc.), with nondegenerate polar forms
(`nondegOn_oddForm`, …).  `HasTwoHyp` holds since the Witt index is `≥ 2`
(`oddForm_hasTwoHyp`, `plusForm_hasTwoHyp`, `minusForm_hasTwoHyp`).  Combined with
`FamilyOmegaBasic`, `FamilyOmegaAut`, `FamilyOmegaLarge` this yields the natural schemes
`statedOmega*_hasScheme` for the orthogonal families (Kleidman–Liebeck, ch. 2 and 4).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum


/-- The odd-dimensional quadratic form `oddForm n K` contains two orthogonal hyperbolic pairs when `n ≥ 2`. -/
theorem oddForm_hasTwoHyp (n : ℕ) (K : Type) [Field K] (hn : 2 ≤ n) : HasTwoHyp (oddForm n K) := by
  refine ⟨Pi.single (Sum.inl ⟨0, by omega⟩) 1, Pi.single (Sum.inr (Sum.inl ⟨0, by omega⟩)) 1,
    Pi.single (Sum.inl ⟨1, by omega⟩) 1, Pi.single (Sum.inr (Sum.inl ⟨1, by omega⟩)) 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [QuadraticMap.polar, oddForm_apply, StatedQuadOdd, Pi.single_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq]

/-- The plus-type quadratic form `plusForm n K` contains two orthogonal hyperbolic pairs when `n ≥ 2`. -/
theorem plusForm_hasTwoHyp (n : ℕ) (K : Type) [Field K] (hn : 2 ≤ n) : HasTwoHyp (plusForm n K) := by
  refine ⟨Pi.single (Sum.inl ⟨0, by omega⟩) 1, Pi.single (Sum.inr ⟨0, by omega⟩) 1,
    Pi.single (Sum.inl ⟨1, by omega⟩) 1, Pi.single (Sum.inr ⟨1, by omega⟩) 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [QuadraticMap.polar, plusForm_apply, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore,
    Pi.single_apply, Finset.sum_add_distrib]

/-- The minus-type quadratic form `minusForm K m b c` contains two orthogonal hyperbolic pairs when `m ≥ 2`. -/
theorem minusForm_hasTwoHyp (m : ℕ) (K : Type) [Field K] [Finite K] (b c : K) (hm : 2 ≤ m) :
    HasTwoHyp (minusForm K m b c) := by
  have e : ∀ v, minusForm K m b c v = ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) +
      (v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 0)) +
        b * (v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1))) +
        c * (v (Sum.inr (Sum.inr 1)) * v (Sum.inr (Sum.inr 1)))) := by
    intro v
    simp [minusForm, QuadraticMap.sum_apply, add_assoc]
  refine ⟨Pi.single (Sum.inl ⟨0, by omega⟩) 1, Pi.single (Sum.inr (Sum.inl ⟨0, by omega⟩)) 1,
    Pi.single (Sum.inl ⟨1, by omega⟩) 1, Pi.single (Sum.inr (Sum.inl ⟨1, by omega⟩)) 1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [QuadraticMap.polar, e, Pi.single_apply, Finset.sum_add_distrib]

/-- Arithmetic for the assembly: the sum of the five orbit bounds is `≤ q ^ ((c₃ + 8) N)`. -/
theorem omega_orbit_sum_le (q N c₃ : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) :
    2 * (N + 1) + 64 ^ N + 8 * (N + 1) + 16 * (N + 1) + q ^ (c₃ * N) ≤ q ^ ((c₃ + 8) * N) := by
  have hq0 : 0 < q := by omega
  have h64 : 64 ^ N ≤ q ^ (6 * N) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by calc 64 = 2 ^ 6 := by norm_num
      _ ≤ q ^ 6 := Nat.pow_le_pow_left hq 6) N
  have hlin : 26 * (N + 1) ≤ 64 ^ N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have : M < 64 ^ M := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    omega
  have h1 : q ^ (6 * N) ≤ q ^ ((c₃ + 6) * N) :=
    Nat.pow_le_pow_right hq0 (Nat.mul_le_mul_right _ (by omega))
  have h2 : q ^ (c₃ * N) ≤ q ^ ((c₃ + 6) * N) :=
    Nat.pow_le_pow_right hq0 (Nat.mul_le_mul_right _ (by omega))
  have h3 : 3 ≤ q ^ (2 * N) := by
    calc 3 ≤ q ^ 2 := by nlinarith
      _ ≤ q ^ (2 * N) := Nat.pow_le_pow_right hq0 (by omega)
  have h4 : q ^ ((c₃ + 8) * N) = q ^ ((c₃ + 6) * N) * q ^ (2 * N) := by
    rw [← pow_add]; congr 1; ring
  rw [h4]
  have h5 : 3 * q ^ ((c₃ + 6) * N) ≤ q ^ ((c₃ + 6) * N) * q ^ (2 * N) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ h3
  nlinarith

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- The assembly of the five schemes for `Ω(Q)`, with explicit case-3 orbit bound. -/
theorem omega_hasScheme_of_orbits (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (hW : HasTwoHyp Q)
    (hι : 6 ≤ Fintype.card ι) (hS : LargeSimple (StatedOmega (⇑Q)))
    (hA : AutSemilinear (StatedOmega (⇑Q))) {b₅ : ℕ}
    (h₅ : SubgroupOrbitBound (omegaNorm Q) (abs3 (StatedOmega (⇑Q))) b₅) :
    HasScheme {L : Subgroup (StatedProj (StatedOmega (⇑Q))) | IsCharSimpleSub L ∧ L ≠ ⊤}
      (2 * (Fintype.card ι + 1) + 64 ^ Fintype.card ι + 8 * (Fintype.card ι + 1) +
        16 * (Fintype.card ι + 1) + b₅) := by
  have hirr := statedOmega_irred Q hnd hW hι
  have hsc := statedOmega_scalarComm Q hnd hW hι
  have hF : FormFamilyData (StatedOmega (⇑Q)) (omegaNorm Q) (RingHom.id K) 1
      (QuadraticMap.polarBilin Q) :=
    { herm := polarBilin_herm Q
      nondeg := polarBilin_nondegOn Q hnd
      le_isom := (statedOmega_le_isomQ Q).trans (isomQ_le_isomGL Q)
      irred := hirr
      scalarComm := hsc
      autSemilinear := hA
      semiSim := fun A φ h => semiSim_of_scalarComm (polarBilin_herm Q) (polarBilin_nondegOn Q hnd)
        ((statedOmega_le_isomQ Q).trans (isomQ_le_isomGL Q)) hsc A φ h
      normalizes := fun g hg => by
        have h := (Subgroup.mem_normalizer_iff.1 hg)
        unfold SemiNormalizes
        rw [semiConj_refl]
        ext y
        rw [Subgroup.mem_map_equiv]
        simp only [MulAut.conj_symm_apply]
        have := h (g⁻¹ * y * g)
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
        simpa [mul_assoc] using this }
  have hle := (isomQ_le_omegaNorm Q)
  have hle' := statedOmega_le_isomQ Q
  exact hasScheme_forms hF hS
    ((totIso_orbits_quad Q hnd).mono hle (fun _ h => h) le_rfl)
    (((ctr2a_orbits_quad Q hnd).mono hle (ctr2a_mono hle') le_rfl))
    (((ctr2b_orbits_quad Q hnd).mono hle (ctr2b_mono hle') le_rfl))
    (((comm2c_orbits_quad Q hnd).mono hle (comm2c_mono hle') (by omega)))
    h₅

end Generic

/-- `NondegOn ⊤` of a polar form is `Nondegenerate`. -/
theorem polarBilin_nondegenerate_of_nondegOn {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]
    (Q : QuadraticForm K (ι → K)) (h : NondegOn (QuadraticMap.polarBilin Q) ⊤) :
    (QuadraticMap.polarBilin Q).Nondegenerate := by
  refine nondegenerate_of_nondegOn h ?_
  intro u v huv
  simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q u v] using huv

section Final

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Assembly with the case-3 orbit bound from `abs3_orbits`, uniform in the constant. -/
theorem omega_hasScheme_pow (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c₃ : ℕ,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]
      (Q : QuadraticForm K (ι → K)) (Q' : (ι → K) → K), ⇑Q = Q' →
      (QuadraticMap.polarBilin Q).Nondegenerate → HasTwoHyp Q → 6 ≤ Fintype.card ι →
      LargeSimple (StatedOmega Q') → AutSemilinear (StatedOmega Q') →
      HasScheme {L : Subgroup (StatedProj (StatedOmega Q')) | IsCharSimpleSub L ∧ L ≠ ⊤}
        (Fintype.card K ^ ((c₃ + 8) * Fintype.card ι)) := by
  obtain ⟨c₃, h3⟩ := abs3_orbits hCFSG
  refine ⟨c₃, fun {ι} _ _ {K} _ _ Q Q' hQ hnd hW hι hS hA => ?_⟩
  subst hQ
  have h5 := h3 ι K (StatedOmega (⇑Q)) (statedOmega_det Q) (by omega) fun H g hH hgH hirr hsc =>
    omegaNorm_of_conj Q hnd (by omega) H g hH hgH hirr hsc
  have := omega_hasScheme_of_orbits Q hnd hW hι hS hA h5
  refine this.mono (fun L h => h) (omega_orbit_sum_le _ _ c₃ ?_ (by omega))
  exact Fintype.one_lt_card_iff_nontrivial.2 inferInstance

end Final

/-- **Natural schemes for `PΩ_{2n+1}(q)`**, `n ≥ 3`, `q` odd. -/
theorem statedOmegaOdd_hasScheme (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (n : ℕ) (K : Type) [Field K] [Fintype K], 3 ≤ n → (2 : K) ≠ 0 →
      IsSimpleGroup (StatedProj (StatedOmega (StatedQuadOdd n K))) →
      HasScheme {L : Subgroup (StatedProj (StatedOmega (StatedQuadOdd n K))) |
        IsCharSimpleSub L ∧ L ≠ ⊤} (Fintype.card K ^ (c * n)) := by
  obtain ⟨c₃, h⟩ := omega_hasScheme_pow hCFSG
  refine ⟨3 * (c₃ + 8), fun n K _ _ hn h2 hsimple => ?_⟩
  have e : ⇑(oddForm n K) = StatedQuadOdd n K := funext (oddForm_apply n K)
  have := h (oddForm n K) (StatedQuadOdd n K) e
    (by
      exact polarBilin_nondegenerate_of_nondegOn _ (nondegOn_oddForm n K h2))
    (oddForm_hasTwoHyp n K (by omega)) (by simp; omega)
    (statedOmegaOdd_largeSimple n K hn h2 hsimple) (statedOmegaOdd_autSemilinear n K hn h2)
  refine this.mono (fun L h => h) ?_
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ Fintype.card K ^ ((c₃ + 8) * (3 * n)) :=
        Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [← mul_assoc, mul_comm (c₃ + 8) 3]

/-- **Natural schemes for `PΩ⁺_{2n}(q)`**, `n ≥ 5`. -/
theorem statedOmegaPlus_hasScheme (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (n : ℕ) (K : Type) [Field K] [Fintype K], 5 ≤ n →
      IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K))) →
      HasScheme {L : Subgroup (StatedProj (StatedOmega (StatedQuadPlus n K))) |
        IsCharSimpleSub L ∧ L ≠ ⊤} (Fintype.card K ^ (c * n)) := by
  obtain ⟨c₃, h⟩ := omega_hasScheme_pow hCFSG
  refine ⟨3 * (c₃ + 8), fun n K _ _ hn hsimple => ?_⟩
  have e : ⇑(plusForm n K) = StatedQuadPlus n K := funext (plusForm_apply n K)
  have := h (plusForm n K) (StatedQuadPlus n K) e
    (polarBilin_nondegenerate_of_nondegOn _ (nondegOn_plusForm n K))
    (plusForm_hasTwoHyp n K (by omega)) (by simp; omega)
    (statedOmegaPlus_largeSimple n K hn hsimple) (statedOmegaPlus_autSemilinear n K hn)
  refine this.mono (fun L h => h) ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  calc _ ≤ Fintype.card K ^ ((c₃ + 8) * (3 * n)) :=
        Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [← mul_assoc, mul_comm (c₃ + 8) 3]

/-- **Natural schemes for `PΩ⁻_{2n}(q)`**, `n ≥ 4`. -/
theorem statedOmegaMinus_hasScheme (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (n : ℕ) (K : Type) [Field K] [Fintype K] (b c' : K), 4 ≤ n →
      (∀ s : K, s ^ 2 + b * s + c' ≠ 0) →
      IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c'))) →
      HasScheme {L : Subgroup (StatedProj (StatedOmega (StatedQuadMinus n K b c'))) |
        IsCharSimpleSub L ∧ L ≠ ⊤} (Fintype.card K ^ (c * n)) := by
  obtain ⟨c₃, h⟩ := omega_hasScheme_pow hCFSG
  refine ⟨3 * (c₃ + 8), fun n K _ _ b c' hn hirr hsimple => ?_⟩
  have e : ⇑(minusForm K (n - 1) b c') = StatedQuadMinus n K b c' :=
    funext (minusForm_apply n K b c')
  have := h (minusForm K (n - 1) b c') (StatedQuadMinus n K b c') e
    (polarBilin_nondegenerate_of_nondegOn _ (nondegOn_minusForm K (n - 1) b c' hirr))
    (minusForm_hasTwoHyp (n - 1) K b c' (by omega)) (by simp; omega)
    (statedOmegaMinus_largeSimple n K hn b c' hirr hsimple)
    (by convert statedOmegaMinus_autSemilinear n K hn b c' hirr)
  refine this.mono (fun L h => h) ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  calc _ ≤ Fintype.card K ^ ((c₃ + 8) * (3 * n)) :=
        Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by rw [← mul_assoc, mul_comm (c₃ + 8) 3]

end NikolovSegal.MS.Forms
