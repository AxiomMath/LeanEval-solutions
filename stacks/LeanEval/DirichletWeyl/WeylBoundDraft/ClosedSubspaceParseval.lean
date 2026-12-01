module
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ClosedSubspaceParseval
open Complex
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (S : ClosedSubmodule ℂ E)

/-- The actual orthogonal projection into the given closed Hilbert subspace. -/
def project (x : E) : S := S.toSubmodule.orthogonalProjectionOnto x

/-- The genuine complementary component, retained in all identities below. -/
def remainder (x : E) : E := x-(project S x).val

lemma remainder_mem (x : E) : remainder S x∈S.toSubmoduleᗮ :=
  S.toSubmodule.sub_starProjection_mem_orthogonal x

lemma decompose (x : E) : (project S x).val+remainder S x=x := by
  simp [remainder]

lemma inner_remainder_project (x y : E) : inner ℂ (remainder S x) (project S y).val=0 :=
  S.toSubmodule.starProjection_inner_eq_zero x _ (project S y).property

/-- Linear-first coefficients are conjugate-linear in the basis vector. -/
def coefficient {ι : Type*} (b : HilbertBasis ι ℂ S) (x : E) (i : ι) : ℂ := inner ℂ (b i).val x

lemma coefficient_eq {ι : Type*} (b : HilbertBasis ι ℂ S) (x : E) (i : ι) :
    coefficient S b x i=inner ℂ (b i) (project S x) := by
  symm
  exact S.toSubmodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) x

lemma summable_coefficients {ι : Type*} (b : HilbertBasis ι ℂ S) (x y : E) :
    Summable (fun i => ‖coefficient S b x i*conj (coefficient S b y i)‖) := by
  have h := b.summable_inner_mul_inner (project S y) (project S x)
  apply (h.congr ?_).norm
  intro i
  rw [coefficient_eq,coefficient_eq,inner_conj_symm]
  exact mul_comm _ _

lemma inner_split (x y : E) :
    inner ℂ y x=inner ℂ (project S y) (project S x)+inner ℂ (remainder S y) (remainder S x) := by
  have hx := decompose S x
  have hy := decompose S y
  calc
    _ = inner ℂ ((project S y).val+remainder S y) ((project S x).val+remainder S x) := by rw [hx,hy]
    _ = _ := by
      rw [inner_add_left,inner_add_right,inner_add_right,inner_remainder_project]
      have hz : inner ℂ (project S y).val (remainder S x)=0 :=
        inner_eq_zero_symm.mp (inner_remainder_project S x y)
      rw [hz,add_zero,zero_add]
      rfl

/-- Parseval in the closed subspace, plus the exact remaining orthogonal pairing. -/
theorem gram_identity {ι : Type*} (b : HilbertBasis ι ℂ S) (x y : E) :
    inner ℂ y x=(∑'i,coefficient S b x i*conj (coefficient S b y i))+
      inner ℂ (remainder S y) (remainder S x) := by
  rw [inner_split]
  congr 1
  have h := b.tsum_inner_mul_inner (project S y) (project S x)
  simpa only [coefficient_eq,inner_conj_symm,mul_comm] using h.symm

end DirichletWeylBound.ClosedSubspaceParseval
