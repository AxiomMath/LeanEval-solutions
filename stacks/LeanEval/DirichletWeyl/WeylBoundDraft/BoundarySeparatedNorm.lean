module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFiniteNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowScalarGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundarySeparatedNorm
open Classical Complex BoundarySeparatedRow BoundaryPartialFourierDecomposition
open scoped ComplexConjugate
variable {a b : ℕ} [NeZero a] [NeZero b]

/-- The actual inverse-coordinate row has mass b phi(b), including the level-one factor. -/
lemma inverse_coordinate (η : DirichletCharacter ℂ b) :
    FiniteRowScalarGram.value (fun c _d=>η⁻¹ c) (fun c _d=>η⁻¹ c)=
      (b:ℂ)*(Nat.totient b:ℂ) := by
  simp only [FiniteRowScalarGram.value,Finset.sum_const,Finset.card_univ,ZMod.card,
    nsmul_eq_mul,←Finset.mul_sum,FiniteRowScalarGram.character_square_sum]

lemma gram_self (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) :
    FiniteRowScalarGram.value (row h κ η) (row h κ η)=(b:ℂ)*(Nat.totient (a*b):ℂ) := by
  unfold row
  rw [FiniteRowScalarGram.tensor h (axis κ) (axis κ) (fun c _=>η⁻¹ c) (fun c _=>η⁻¹ c),
    FiniteRowScalarGram.axis_square,inverse_coordinate,Nat.totient_mul h,Nat.cast_mul]
  ring

/-- The exact finite norm of every separated row, with no nontrivial-factor restriction. -/
lemma sum_norm_sq (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) :
    (∑ cd : ZMod (a*b)×ZMod (a*b),‖row h κ η cd.1 cd.2‖^2)=
      (b:ℝ)*(Nat.totient (a*b):ℝ) := by
  apply Complex.ofReal_injective
  have he := BoundaryFiniteNorm.gram_self (fun cd : ZMod (a*b)×ZMod (a*b)=>row h κ η cd.1 cd.2)
  change _=(((∑ cd : ZMod (a*b)×ZMod (a*b),‖row h κ η cd.1 cd.2‖^2):ℝ):ℂ) at he
  rw [←he,gram_self,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]

lemma squared (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) :
    BoundaryFiniteNorm.squared (fun cd : ZMod (a*b)×ZMod (a*b)=>row h κ η cd.1 cd.2)=
      (b:ℝ)*(Nat.totient (a*b):ℝ) := sum_norm_sq h κ η

lemma positive (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) :
    0<BoundaryFiniteNorm.squared (fun cd : ZMod (a*b)×ZMod (a*b)=>row h κ η cd.1 cd.2) := by
  rw [squared]
  exact mul_pos (by exact_mod_cast NeZero.pos b)
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos (a*b)))

lemma normalized_squared (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) :
    BoundaryFiniteNorm.squared
      (BoundaryFiniteNorm.normalized (fun cd : ZMod (a*b)×ZMod (a*b)=>row h κ η cd.1 cd.2))=1 :=
  BoundaryFiniteNorm.normalized_squared _ (positive h κ η)

lemma normalized_norm (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) :
    ‖(WithLp.toLp 2 (BoundaryFiniteNorm.normalized (fun cd : ZMod (a*b)×ZMod (a*b)=>row h κ η cd.1 cd.2)) :
      EuclideanSpace ℂ (ZMod (a*b)×ZMod (a*b)))‖=1 :=
  BoundaryFiniteNorm.normalized_norm _ (positive h κ η)

end DirichletWeylBound.BoundarySeparatedNorm
