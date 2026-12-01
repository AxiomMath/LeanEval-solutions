module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreForm
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Norm.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Lifted characters and the lifted fibre-form sums over `𝔽_{p^n}` (BLUEPRINT-CS.md)

* `liftChar χ n = χ ∘ Nm_{𝔽_{p^n}/𝔽_p}` (Hasse–Davenport lift);
* `liftedSum χ ψ n`: the fibre-form sum of `CharSum/FibreForm.lean` over `𝔽_{p^n}` for the lifted
characters;
* `kummerSum cs n = Σ_{(r,w) ∈ 𝔽_{p^n}²} Π_i (cs i)_n (u_i(r,w))` for a tuple `cs` of five
characters and the five units `u = (r, 1-r, w, w-1, rw-1)` of `X'` (notes/CS-E3.md §2.1): the trace
sums of all Kummer sheaves on `X'`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime]

/-- The lift of a character of `𝔽_p^×` to `𝔽_{p^n}^×` by the norm (Hasse–Davenport lift): the
character
through which `Frob_{𝔽_{p^n}}` acts on the Kummer torsor `z^{p-1} = f`. -/
def liftChar (χ : MulChar (ZMod p) ℂ) (n : ℕ) : MulChar (GaloisField p n) ℂ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm (ZMod p) (S := GaloisField p n))))

theorem liftChar_apply_unit (χ : MulChar (ZMod p) ℂ) (n : ℕ) (u : (GaloisField p n)ˣ) :
    liftChar χ n u = χ (Algebra.norm (ZMod p) (u : GaloisField p n)) := by
  unfold liftChar
  rw [MulChar.ofUnitHom_coe]
  simp [MulChar.coe_toUnitHom]

/-- The norm lift commutes with inversion of characters. -/
theorem liftChar_inv (χ : MulChar (ZMod p) ℂ) (n : ℕ) : liftChar χ⁻¹ n = (liftChar χ n)⁻¹ := by
  ext u
  rw [liftChar_apply_unit, MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv',
      liftChar_apply_unit]

/-- `𝔽_{p^n}` as a `Fintype` (from `Finite`). -/
instance (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- The fibre-form sum `S_n = Σ_{r ∈ 𝔽_{p^n}} ψ_n(r) χ_n(1-r) I_{χ_n}(r)` for the lifted characters
`χ_n = χ ∘ Nm`, `ψ_n = ψ ∘ Nm`.  It is the sum of the trace function of the Kummer sheaf
`L'(r,w) = ψ(r) χ(1-r) χ(w) χ̄(w-1) χ̄(rw-1)` over `X'(𝔽_{p^n})` (all characters vanish at `0`). -/
def liftedSum (χ ψ : MulChar (ZMod p) ℂ) (n : ℕ) : ℂ :=
  ∑ r : GaloisField p n, liftChar ψ n r * liftChar χ n (1 - r) * fibreSum (liftChar χ n) r

/-- The five units `r, 1-r, w, w-1, rw-1` of the arrangement complement `X'`. -/
def unitFactor {K : Type*} [Field K] (x : K × K) : Fin 5 → K :=
  ![x.1, 1 - x.1, x.2, x.2 - 1, x.1 * x.2 - 1]

/-- The trace sum over `𝔽_{p^n}` of the Kummer sheaf attached to a tuple `cs` of characters of
`𝔽_p^×`:
`Σ_{(r,w)} λ₀(r) λ₁(1-r) λ₂(w) λ₃(w-1) λ₄(rw-1)` (lifted to `𝔽_{p^n}` by the norm).  Since every
multiplicative character vanishes at `0`, this is a sum over `X'(𝔽_{p^n})`. -/
def kummerSum (cs : Fin 5 → MulChar (ZMod p) ℂ) (n : ℕ) : ℂ :=
  ∑ x : GaloisField p n × GaloisField p n, ∏ i, liftChar (cs i) n (unitFactor x i)

/-- The tuple of the Petrow–Young sum: `L' = ψ(r) χ(1-r) χ(w) χ̄(w-1) χ̄(rw-1)`. -/
def pyTuple (χ ψ : MulChar (ZMod p) ℂ) : Fin 5 → MulChar (ZMod p) ℂ :=
  ![ψ, χ, χ, χ⁻¹, χ⁻¹]

end DirichletWeylBound.CharSum.Assembly
