module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrrDeep
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit1
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2b
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c

/-!
# Forms families: generic assembly of the natural schemes for the sesquilinear kind

`BLUEPRINT-MSForms.md` §§2–4.  For a family `Ŝ` with `FormFamilyData Ŝ (N(Ŝ)) σ ε B`, `B` alternating or hermitian, and every
similitude of `B` normalising `Ŝ`, the five orbit counts (`Orbit1`, `Orbit2a`, `Orbit2b`, `Orbit2c`,
`AbsIrrDeep`; one for each of the cases in the Aschbacher-style analysis of Kleidman–Liebeck, ch. 4)
combine to `≤ |K|^(c |ι|)` orbits, as needed for `hasScheme_of_linear` (`Transfer.lean`).
Shared by the `Sp` and `SU` families.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

/-- Numerical combination of the five orbit bounds. -/
theorem forms_bound_aux (q N c : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) :
    (N + 1) + 64 ^ N + 8 * (N + 1) + 16 * (N + 1) + q ^ (c * N) ≤ q ^ ((c + 10) * N) := by
  have hq1 : 1 ≤ q := by omega
  have h1 : N + 1 ≤ q ^ N :=
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N))).trans (Nat.pow_le_pow_left hq N)
  have h5 : 32 ≤ q ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ q ^ 5 := Nat.pow_le_pow_left hq 5
  have h6 : 64 ≤ q ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ q ^ 6 := Nat.pow_le_pow_left hq 6
  have hA : 25 * (N + 1) ≤ q ^ (6 * N) := by
    calc 25 * (N + 1) ≤ q ^ 5 * q ^ N := by nlinarith
      _ = q ^ (5 + N) := (pow_add _ _ _).symm
      _ ≤ q ^ (6 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : 64 ^ N ≤ q ^ (6 * N) := by
    calc 64 ^ N ≤ (q ^ 6) ^ N := Nat.pow_le_pow_left h6 N
      _ = q ^ (6 * N) := (pow_mul _ _ _).symm
  have hT1 : q ^ (6 * N) ≤ q ^ ((c + 6) * N) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hT2 : q ^ (c * N) ≤ q ^ ((c + 6) * N) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have h3 : 3 ≤ q ^ (3 * N) := by
    calc 3 ≤ 2 ^ 3 := by norm_num
      _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
      _ ≤ q ^ (3 * N) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (N + 1) + 64 ^ N + 8 * (N + 1) + 16 * (N + 1) + q ^ (c * N)
      ≤ 3 * q ^ ((c + 6) * N) := by omega
    _ ≤ q ^ (3 * N) * q ^ ((c + 6) * N) := Nat.mul_le_mul_right _ h3
    _ = q ^ (3 * N + (c + 6) * N) := (pow_add _ _ _).symm
    _ ≤ q ^ ((c + 10) * N) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- A normalising semilinear conjugation with trivial field part is a conjugation. -/
theorem semiNormalizes_refl_of_mem_normalizer {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [Field K] {Ŝ : Subgroup (GL ι K)} {g : GL ι K}
    (hg : g ∈ Subgroup.normalizer (Ŝ : Set (GL ι K))) :
    SemiNormalizes Ŝ g (RingEquiv.refl K) := by
  have hc : (semiConj g (RingEquiv.refl K) : GL ι K ≃* GL ι K) = MulAut.conj g := by
    ext1 x
    simp only [semiConj, MulEquiv.trans_apply]
    have : fieldAutGL (ι := ι) (RingEquiv.refl K) x = x := by
      ext; simp [fieldAutGL]
    rw [this]
  unfold SemiNormalizes
  rw [hc]
  ext y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((Subgroup.mem_normalizer_iff.1 hg) x).1 hx
  · intro hy
    refine ⟨g⁻¹ * y * g, ?_, by group⟩
    have := ((Subgroup.mem_normalizer_iff.1 hg) (g⁻¹ * y * g)).2 (by simpa [mul_assoc] using hy)
    exact this

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- **Generic assembly (sesquilinear kind).** -/
theorem hasScheme_forms_sesq (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] [Fintype K]
      (Ŝ : Subgroup (GL ι K)) (σ : K →+* K) (ε : K) (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K),
      FormFamilyData Ŝ (Subgroup.normalizer (Ŝ : Set (GL ι K))) σ ε B → LargeSimple Ŝ →
      IsAltOrHerm σ B →
      (∀ g : GL ι K, IsSimilitude B g → g ∈ Subgroup.normalizer (Ŝ : Set (GL ι K))) →
      (∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) → 3 ≤ Fintype.card ι →
      Nonempty ι →
      HasScheme {L : Subgroup (StatedProj Ŝ) | IsCharSimpleSub L ∧ L ≠ ⊤}
        (Fintype.card K ^ (c * Fintype.card ι)) := by
  obtain ⟨c₃, hc₃⟩ := abs3_orbits hCFSG
  refine ⟨c₃ + 10, fun ι _ _ K _ _ Ŝ σ ε B hF hS hB hsim hdet h3 hne => ?_⟩
  have hiso : isomGL B ≤ Subgroup.normalizer (Ŝ : Set (GL ι K)) := fun g hg =>
    hsim g ⟨1, one_ne_zero, fun u v => by rw [one_mul]; exact hg u v⟩
  have h₅ := hc₃ ι K Ŝ hdet h3 (fun H g hH hHg hirr hsc =>
    hsim g (isSimilitude_of_conj hF.herm hF.nondeg g (hH.trans hF.le_isom)
      (hHg.trans hF.le_isom) hsc hne))
  have h₁ := (totIso_orbits_sesq hB hF.nondeg).mono hiso le_rfl le_rfl
  have h₂ := (ctr2a_orbits_sesq hB hF.nondeg).mono hiso (ctr2a_mono hF.le_isom) le_rfl
  have h₃ := (ctr2b_orbits_sesq hB hF.nondeg).mono hiso (ctr2b_mono hF.le_isom) le_rfl
  have h₄ := (comm2c_orbits_sesq hB hF.nondeg).mono hiso (comm2c_mono hF.le_isom) le_rfl
  have := hasScheme_forms hF hS h₁ h₂ h₃ h₄ h₅
  refine this.mono (fun _ h => h) ?_
  have hq : 2 ≤ Fintype.card K := by
    have := Fintype.one_lt_card (α := K); omega
  have hN : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 hne
  exact forms_bound_aux _ _ c₃ hq hN

end NikolovSegal.MS.Forms
