module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Defs

/-! # `tensor_split`: vocabulary (similarity of subgroups, Kronecker embeddings)

Node 9 of `BLUEPRINT-AbsIrr.md` (B3).  We define:

* `SpanTop H` : the matrices of `H ≤ GL ι F` span `M_ι(F)` (Burnside form of absolute irreducibility);
* `simHom P Q h1 h2` and `Sim D D'` : similarity of subgroups of `GL ι F` and `GL κ F` along an
  invertible rectangular matrix pair `P : κ × ι`, `Q : ι × κ` (so `D` is the image of `D'` under
  `y ↦ Q y P`);
* `kronLeft`, `kronRight` : the embeddings `y ↦ y ⊗ 1` and `y ↦ 1 ⊗ y` into `GL (ι × κ) F`.

Their basic properties (transitivity of `Sim`, injectivity of the Kronecker embeddings) are proved
here and used throughout `TensorSplit*.lean` and `TensorClassCount*.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Type} [Field F]

/-- The span of the matrices of `H` is all of `M_ι(F)` (Burnside form of absolute irreducibility). -/
def SpanTop (H : Subgroup (GL ι F)) : Prop :=
  Submodule.span F (Set.range fun h : H => ((h : GL ι F) : Matrix ι ι F)) = ⊤

/-- Conjugation `y ↦ Q y P` from `GL κ F` to `GL ι F` along an invertible matrix pair. -/
def simHom (P : Matrix κ ι F) (Q : Matrix ι κ F) (h1 : P * Q = 1) (h2 : Q * P = 1) :
    GL κ F →* GL ι F :=
  Units.map
    (show Matrix κ κ F →* Matrix ι ι F from
    { toFun := fun M => Q * M * P
      map_one' := by show Q * 1 * P = 1; rw [Matrix.mul_one, h2]
      map_mul' := fun x y => by
        show Q * (x * y) * P = (Q * x * P) * (Q * y * P)
        calc Q * (x * y) * P = Q * x * (P * Q) * y * P := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc] })

/-- Similarity of subgroups of `GL ι F` and `GL κ F` along an invertible matrix pair. -/
def Sim (D : Subgroup (GL ι F)) (D' : Subgroup (GL κ F)) : Prop :=
  ∃ (P : Matrix κ ι F) (Q : Matrix ι κ F) (h1 : P * Q = 1) (h2 : Q * P = 1),
    D = D'.map (simHom P Q h1 h2)

/-- `y ↦ y ⊗ 1`. -/
noncomputable def kronLeft (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Type) [Field F] : GL ι F →* GL (ι × κ) F :=
  Units.map
    (show Matrix ι ι F →* Matrix (ι × κ) (ι × κ) F from
    { toFun := fun y => y ⊗ₖ (1 : Matrix κ κ F)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun x y => by
        show (x * y) ⊗ₖ (1 : Matrix κ κ F) = (x ⊗ₖ (1 : Matrix κ κ F)) * (y ⊗ₖ (1 : Matrix κ κ F))
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one] })

/-- `y ↦ 1 ⊗ y`. -/
noncomputable def kronRight (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : Type) [Field F] : GL κ F →* GL (ι × κ) F :=
  Units.map
    (show Matrix κ κ F →* Matrix (ι × κ) (ι × κ) F from
    { toFun := fun y => (1 : Matrix ι ι F) ⊗ₖ y
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun x y => by
        show (1 : Matrix ι ι F) ⊗ₖ (x * y) = ((1 : Matrix ι ι F) ⊗ₖ x) * ((1 : Matrix ι ι F) ⊗ₖ y)
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one] })


/-- The matrix of `simHom P Q h1 h2 y` is `Q * y * P`. -/
theorem simHom_apply_val (P : Matrix κ ι F) (Q : Matrix ι κ F) (h1 : P * Q = 1) (h2 : Q * P = 1)
    (y : GL κ F) : ((simHom P Q h1 h2 y : GL ι F) : Matrix ι ι F) = Q * (y : Matrix κ κ F) * P :=
  rfl

/-- `simHom P Q h1 h2` is injective (it has the left inverse conjugation by `P, Q`). -/
theorem simHom_injective (P : Matrix κ ι F) (Q : Matrix ι κ F) (h1 : P * Q = 1) (h2 : Q * P = 1) :
    Function.Injective (simHom P Q h1 h2) := by
  intro x y hxy
  have h := congrArg (fun z : GL ι F => P * (z : Matrix ι ι F) * Q) hxy
  simp only [simHom_apply_val] at h
  have key : ∀ z : GL κ F, P * (Q * (z : Matrix κ κ F) * P) * Q = (z : Matrix κ κ F) := by
    intro z
    calc P * (Q * (z : Matrix κ κ F) * P) * Q = (P * Q) * (z : Matrix κ κ F) * (P * Q) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [key, key] at h
  exact Units.ext h

/-- Transitivity: a subgroup that is the `simHom`-image of one similar to `E` is similar to `E`. -/
theorem sim_trans {μ : Type} [Fintype μ] [DecidableEq μ] {D : Subgroup (GL ι F)}
    {S : Subgroup (GL κ F)} {E : Subgroup (GL μ F)} (P : Matrix κ ι F) (Q : Matrix ι κ F)
    (h1 : P * Q = 1) (h2 : Q * P = 1) (hD : D = S.map (simHom P Q h1 h2)) (hS : Sim S E) :
    Sim D E := by
  obtain ⟨P', Q', h1', h2', rfl⟩ := hS
  refine ⟨P' * P, Q * Q', ?_, ?_, ?_⟩
  · calc P' * P * (Q * Q') = P' * (P * Q) * Q' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, h1']
  · calc Q * Q' * (P' * P) = Q * (Q' * P') * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2', Matrix.mul_one, h2]
  · rw [hD, Subgroup.map_map]
    congr 1
    ext x : 1
    apply Units.ext
    simp only [MonoidHom.comp_apply, simHom_apply_val, Matrix.mul_assoc]

/-- If `Q * P = 1` for matrices of shapes `ι × κ` and `κ × ι` and `ι` is nonempty, then `κ` is nonempty. -/
theorem nonempty_of_left_inv [Nonempty ι] {P : Matrix κ ι F} {Q : Matrix ι κ F} (h2 : Q * P = 1) :
    Nonempty κ := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrFun (congrFun h2 i) i
  simp [Matrix.mul_apply] at this

/-- If `ι` is nonempty then `y ↦ 1 ⊗ y` is injective on `GL κ F`. -/
theorem kronRight_injective [Nonempty ι] : Function.Injective (kronRight ι κ F) := by
  intro x y hxy
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply Units.ext
  ext k l
  have h := congrFun (congrFun (congrArg (fun z : GL (ι × κ) F => (z : Matrix _ _ F)) hxy)
    (i, k)) (i, l)
  simpa [kronRight, Matrix.kroneckerMap_apply, Matrix.one_apply] using h

/-- If `κ` is nonempty then `y ↦ y ⊗ 1` is injective on `GL ι F`. -/
theorem kronLeft_injective [Nonempty κ] : Function.Injective (kronLeft ι κ F) := by
  intro x y hxy
  obtain ⟨j⟩ := ‹Nonempty κ›
  apply Units.ext
  ext k l
  have h := congrFun (congrFun (congrArg (fun z : GL (ι × κ) F => (z : Matrix _ _ F)) hxy)
    (k, j)) (l, j)
  simpa [kronLeft, Matrix.kroneckerMap_apply, Matrix.one_apply] using h

end NikolovSegal.MS.Forms.AbsIrr
