module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinarySymplecticAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PeriodicBoundaryFunction
open Classical Complex Matrix Matrix.SpecialLinearGroup KloostermanCosets AllCuspLogPackets
open AllCuspFiniteRowKernel BinaryLatticeAction
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual reduced integral bottom row in the fixed (d,c) order. -/
def bottom (g : SL(2,ℤ)) : Fin 2→ZMod q := ![(g 1 1:ZMod q),(g 1 0:ZMod q)]

def scalar (d : ZMod q) (v : Fin 2→ZMod q) : Fin 2→ZMod q := fun k=>d*v k

lemma bottom_mul (g h : SL(2,ℤ)) : bottom (q:=q) (g*h)=act (reduce q h) (bottom (q:=q) g) := by
  funext k
  fin_cases k <;> simp [bottom,act,BinaryPrimitiveAction.mul_entry,reduce_entry] <;> ring

lemma scalar_act (d : ZMod q) (g : SL(2,ZMod q)) (v : Fin 2→ZMod q) :
    scalar d (act g v)=act g (scalar d v) := by
  funext k
  fin_cases k <;> simp [scalar,act] <;> ring

lemma bottom_translate (n : ℤ) (g : SL(2,ℤ)) : bottom (q:=q) (translation n*g)=bottom (q:=q) g := by
  have he (k : Fin 2) : (translation n*g) 1 k=g 1 k := by
    rw [BinaryPrimitiveAction.mul_entry]
    simp [translation]
  simp only [bottom,he]

lemma bottom_neg (g : SL(2,ℤ)) : bottom (q:=q) (-g)= -(bottom (q:=q) g) := by
  funext k
  fin_cases k <;> simp [bottom]

lemma scalar_neg (d : ZMod q) (v : Fin 2→ZMod q) : scalar d (-v)= -(scalar d v) := by
  funext k
  simp [scalar]

/-- The genuine continued periodic gcd coefficient at a specified primitive matrix row. -/
def value (B : (Fin 2→ZMod q)→ℂ) (s : ℂ) (g : SL(2,ℤ)) : ℂ :=
  ZMod.LFunction (fun d=>B (scalar d (bottom (q:=q) g))) (2*s)

lemma LFunction_mul (f : ZMod q→ℂ) (c s : ℂ) :
    ZMod.LFunction (fun d=>f d*c) s=ZMod.LFunction f s*c := by
  unfold ZMod.LFunction
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma value_translate (B : (Fin 2→ZMod q)→ℂ) (s : ℂ) (n : ℤ) (g : SL(2,ℤ)) :
    value B s (translation n*g)=value B s g := by simp only [value,bottom_translate]

lemma value_neg (B : (Fin 2→ZMod q)→ℂ) (hB : ∀ v,B (-v)=B v) (s : ℂ) (g : SL(2,ℤ)) :
    value B s (-g)=value B s g := by simp only [value,bottom_neg,scalar_neg,hB]

lemma value_right (B : (Fin 2→ZMod q)→ℂ)
    (hB : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,B (act (reduce q γ.val) v)=B v*nebentypus χ γ)
    (s : ℂ) (g : SL(2,ℤ)) (γ : CongruenceSubgroup.Gamma0 q) :
    value B s (g*γ.val)=value B s g*nebentypus χ γ := by
  simp only [value,bottom_mul,scalar_act,hB,LFunction_mul]

/-- The actual periodic L-coefficients are boundary functions, with no convergence-range assumption. -/
def data (B : (Fin 2→ZMod q)→ℂ) (heven : ∀ v,B (-v)=B v)
    (hB : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,B (act (reduce q γ.val) v)=B v*nebentypus χ γ)
    (s : ℂ) : CuspBoundaryDetermination.Data χ where
  toFun := value B s
  translate := value_translate B s
  neg := value_neg B heven s
  right := value_right χ B hB s

/-- Actual finite cusp expansion of the genuine periodic gcd L-function coefficient. -/
lemma expansion (B : (Fin 2→ZMod q)→ℂ) (heven : ∀ v,B (-v)=B v)
    (hB : ∀ (γ : CongruenceSubgroup.Gamma0 q) v,B (act (reduce q γ.val) v)=B v*nebentypus χ γ)
    (s : ℂ) (g : SL(2,ℤ)) :
    value B s g=∑ j : SingularCusp χ,value B s (RationalCuspAtlas.matrix j.val)⁻¹*
      AllCuspBoundaryBasis.value χ j g :=
  AllCuspBoundaryBasis.expansion χ (data χ B heven hB s) g

end DirichletWeylBound.PeriodicBoundaryFunction
