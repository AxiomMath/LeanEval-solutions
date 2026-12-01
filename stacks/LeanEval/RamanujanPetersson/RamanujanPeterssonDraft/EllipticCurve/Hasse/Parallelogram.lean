module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.Twist
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.SymHeight
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.Doubling
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.ShortGroupLaw
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

set_option maxSynthPendingDepth 3

/-!
# The exact parallelogram law for `ht`

`ht (A + B) + ht (A - B) = 2 ht A + 2 ht B` for all `A, B` in the twist.
Proof (assembly of leaves SH, D, GL, PH): put `Θ = diag(1, d, d²)`,
`S(A,B) = sym2 (xrepD A) (xrepD B)`. Then `projHeight S(A,B) = ht A + ht B` (SH),
`σ₀ (S(A,B)) = c • S(A+B, A-B)` with `σ₀ = shortSigma (a) (b)` over `F(T)` (GL for the twist
`shortSigma (a d²) (b d³)`, plus `σ₀ ∘ Θ = Θ ∘ σ_d` — a direct computation — `σ_d (sym2x P Q) =
Θ⁻¹-twist of S`), and `projHeight (σ₀ v) = 2 projHeight v` (D).
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F] (a b : F) [DecidableEq (RatFunc F)]

/-- `S(A,B)` computed from the twist-representatives equals `Θ · sym2x A B`, with
`Θ = diag(1, d, d²)`. -/
theorem sym2_xrepD_eq (A B : (twist a b).toAffine.Point) :
    sym2 (xrepD a b A) (xrepD a b B) =
      ![(A.sym2x B) 0, dT a b * (A.sym2x B) 1, dT a b ^ 2 * (A.sym2x B) 2] := by
  ext i
  fin_cases i <;> simp [sym2, xrepD, Point.sym2x] <;> ring

/-- `σ₀ ∘ Θ = Θ ∘ σ_d` for the twisted coefficients. -/
theorem shortSigma_theta (v : Fin 3 → RatFunc F) :
    shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b)
        ![v 0, dT a b * v 1, dT a b ^ 2 * v 2] =
      ![(shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 0,
        dT a b * (shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 1,
        dT a b ^ 2 * (shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 2] := by
  ext i
  fin_cases i <;> simp [shortSigma] <;> ring

variable [(twist a b).IsElliptic]

/-- **Leaf PL.** The parallelogram law. -/
theorem ht_add_add_sub (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (A B : (twist a b).toAffine.Point) :
    ht a b (A + B) + ht a b (A - B) = 2 * ht a b A + 2 * ht a b B := by
  have hu : ∀ P : (twist a b).toAffine.Point, xrepD a b P ≠ 0 := xrepD_ne_zero a b
  have hS : sym2 (xrepD a b A) (xrepD a b B) ≠ 0 := sym2_ne_zero _ _ (hu A) (hu B)
  haveI : (shortCurve (algebraMap F (RatFunc F) a * dT a b ^ 2)
    (algebraMap F (RatFunc F) b * dT a b ^ 3)).IsElliptic := inferInstanceAs (twist a b).IsElliptic
  obtain ⟨c, hc, hcσ⟩ := shortSigma_sym2x (algebraMap F (RatFunc F) a * dT a b ^ 2)
    (algebraMap F (RatFunc F) b * dT a b ^ 3) A B
  have hcσ' : shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
      (algebraMap F (RatFunc F) b * dT a b ^ 3) (Point.sym2x A B) =
      c • Point.sym2x (A + B) (A - B) := hcσ
  have e : shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b)
      (sym2 (xrepD a b A) (xrepD a b B)) = c • sym2 (xrepD a b (A + B)) (xrepD a b (A - B)) := by
    rw [sym2_xrepD_eq, shortSigma_theta, hcσ', sym2_xrepD_eq]
    ext i
    fin_cases i <;> simp <;> ring
  have h1 := projHeight_shortSigma a b h2 hΔ _ hS
  rw [e, projHeight_smul c hc, projHeight_sym2 _ _ (hu _) (hu _),
    projHeight_sym2 _ _ (hu _) (hu _)] at h1
  simp only [ht]
  omega

end RamanujanPetersson.Hasse
