module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Abstract
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Psd
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.PsdAux
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivDelta
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.EquivHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Orth
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Shim
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Shim
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeMomentSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassCentralReality

set_option maxSynthPendingDepth 3

/-!
# POS skeleton: assembly of `CubeFreeMomentSigns.EvenNonzeroSign`

Node DAG (BLUEPRINT-POS.md; one file each, all statements sorried except the assembly):

* `POS/Operator.lean`: kernel data, `shintani`, `Mvec`, `Mop`, `twistL2`; affine-through-vector lemmas.
* `POS/Psd.lean`: `maff_psd`, `maff_psd_twist`, `mop_psd`.
* `POS/EquivDelta.lean`, `EquivReflection.lean`, `EquivHecke.lean`: `Mop` commutes with Δ, reflection, `T_p` (`p ∤ 2q`).
* `POS/Eigenspace.lean`: `jointEigenspace`, `Mop_preserves`, `ell`, the twist `twistVec`.
* `POS/Orth.lean`: `orth`.
* `POS/Shim.lean`: `split_*` (proved).  `POS/Unit/*`: `MopU = θ∘projectU∘θ*`, `mopU_psd`, `MopU_mem_V`, `shim1U_pos`, `sign_constantU` (BLUEPRINT-POS-R7).
* `POS/Abstract.lean`: the abstract positivity lemma (proved).

The assembly below is proved from these node lemmas, for both character parities `χ(-1) = ±1`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex
open scoped InnerProductSpace

variable {q : ℕ} [NeZero q]

/-- A primitive (indeed any) Dirichlet character has `χ(-1) = ±1`. -/
theorem neg_one_cases (χ : DirichletCharacter ℂ q) : ∃ b : Bool, χ (-1) = (sgn b : ℂ) := by
  have h : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul]; simp
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact ⟨false, by simpa [sgn] using h⟩
  · exact ⟨true, by simpa [sgn] using h⟩

/-- Assembly for a fixed parity `b`. -/
theorem nonneg_of_parity {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k = 1) (b : Bool)
    (hb : χ (-1) = (sgn b : ℂ))
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0) :
    0 ≤ (B.central k).re := by
  obtain ⟨y, hy, hW, c, hc, hrel⟩ :=
    Unit.sign_constantU hχ B k hk b hb hρ
  have hx : B.central k = (((B.central k).re : ℝ) : ℂ) :=
    OriginalMaassCentralReality.central_eq_real hχ B k
  obtain ⟨F, hF, hFrep⟩ := twistVec_regular B k
  have hev : DeltaEigenAE q F :=
    deltaEigenAE_of_mem_V (B.positive k).ne' (twist_mem_V hχ B k) hF hFrep
  obtain ⟨r, hr, hpsd⟩ := Unit.mopU_psd b (twistVec B k) (twistVec_mem_cusp B k) F hF hev hFrep
  refine POS.nonneg_of_firstCoefficient_relation
    (jointEigenspace (q := q) (B.lam k) (twistPar B k) (fun p => B.μ p k))
    (Unit.MopU b) (ell y) (twist_mem_V hχ B k)
    (Unit.MopU_mem_V b _ _ (B.positive k).ne' _ (twist_mem_V hχ B k) hF hFrep) ?_ (fun v hv h0 => orth hχ B k hy hW v hv h0) hr hpsd hc ?_
  · rw [ell_twist hχ B k hy]
    exact mul_ne_zero hρ hW
  · rw [← hx]; exact hrel

/-- **Assembly.**  `EvenNonzeroSign` from the nodes (A)–(E) and the abstract positivity theorem, both parities. -/
theorem evenNonzeroSign' : CubeFreeMomentSigns.EvenNonzeroSign := by
  intro q _ _hq χ hχ B k hk hρ
  obtain ⟨b, hb⟩ := neg_one_cases χ
  exact nonneg_of_parity hχ B k hk b hb hρ

end DirichletWeylBound.POS
