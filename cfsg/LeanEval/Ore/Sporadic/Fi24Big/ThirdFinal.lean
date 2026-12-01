module

public import LeanEval.Ore.Sporadic.Fi24Big.ThChk.All

/-!
# Fi24' third point: unconditional statements

`thirdC p q` (relabelled coordinates) is the point `r` with `cl r = cl p * cl q * cl p` (the reflection of `q`
in `p`).  `thirdC_equiv`: `GpR`-equivariance.  All proved from the kernel checks `thirdChk`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native
  CFSG.Sporadic.Fi24.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem thirdC_lt' {p q : ℕ} (hp : p < 306936) (hq : q < 306936) : thirdC p q < 306936 :=
  thirdC_lt thirdChk hp hq

/-- **semantic spec**: with `piF` the relabelling to corpus coordinates -/
theorem cl_thirdC' {p q : ℕ} (hp : p < 306936) (hq : q < 306936) :
    cl (piF (thirdC p q)) = cl (piF p) * cl (piF q) * cl (piF p) := by
  rw [piF_eq, piF_eq, piF_eq]; exact cl_thirdC thirdChk hp hq

/-- **equivariance** under `GpR fi24T0.π` -/
theorem thirdC_equiv' {σ : Perm (Fin 306936)} (hσ : σ ∈ GpR fi24T0.π) {p q : ℕ} (hp : p < 306936)
    (hq : q < 306936) : thirdC (app σ p) (app σ q) = app σ (thirdC p q) :=
  thirdC_equiv thirdChk hσ hp hq

theorem cl_mul_cl_self {p : ℕ} (hp : p < 306936) : cl (piI p) * cl (piI p) = 1 := by
  unfold cl
  rw [dif_pos (piI_lt hp)]
  exact cls_mul_cls _

theorem thirdC_self {p : ℕ} (hp : p < 306936) : thirdC p p = p := by
  refine cl_piI_inj (thirdC_lt' hp hp) hp ?_
  rw [cl_thirdC thirdChk hp hp]
  have := cl_mul_cl_self hp
  calc cl (piI p) * cl (piI p) * cl (piI p) = (cl (piI p) * cl (piI p)) * cl (piI p) := rfl
    _ = cl (piI p) := by rw [this, one_mul]

/-- commuting points: the reflection of `q` in `p` is `q` -/
theorem thirdC_of_comm {p q : ℕ} (hp : p < 306936) (hq : q < 306936)
    (h : cl (piI p) * cl (piI q) = cl (piI q) * cl (piI p)) : thirdC p q = q := by
  refine cl_piI_inj (thirdC_lt' hp hq) hq ?_
  rw [cl_thirdC thirdChk hp hq, h, mul_assoc, cl_mul_cl_self hp, mul_one]

end CFSG.LeanEval.Ore.Fi24S
