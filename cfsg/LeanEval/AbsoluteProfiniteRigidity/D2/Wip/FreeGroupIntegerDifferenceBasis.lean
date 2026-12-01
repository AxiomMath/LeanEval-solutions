module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Group
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The difference basis along each copy of the integer line. -/

namespace Submission.FreeGroupIntegerDifferenceBasis

variable {G H : Type*} [Group G] [Group H]

def positivePath (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => (f n)⁻¹ * positivePath f n

def negativePath (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => f (Int.negSucc n) * negativePath f n

def path (f : ℤ → G) : ℤ → G
  | .ofNat n => positivePath f n
  | .negSucc n => negativePath f (n + 1)

@[simp] theorem path_zero (f : ℤ → G) : path f 0 = 1 := rfl

theorem path_step (f : ℤ → G) (n : ℤ) : path f (n+1) = (f n)⁻¹ * path f n := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => simp [path, negativePath, positivePath]
    | succ n =>
      have h : Int.negSucc (n+1) + 1 = Int.negSucc n := by omega
      rw [h]
      change negativePath f (n+1) = (f (Int.negSucc (n+1)))⁻¹ *
        (f (Int.negSucc (n+1)) * negativePath f (n+1))
      group

theorem path_pred (f : ℤ → G) (n : ℤ) : path f (n-1) = f (n-1) * path f n := by
  have h := path_step f (n-1)
  have hn : n-1+1=n := by omega
  rw [hn] at h
  rw [h]
  group

/-- Integer recursion is uniquely determined by its value at zero and successor relation. -/
theorem path_unique (f h : ℤ → G) (hzero : h 0 = 1)
    (hstep : ∀ n, h (n+1) = (f n)⁻¹ * h n) (n : ℤ) : path f n = h n := by
  refine Int.induction_on n ?_ ?_ ?_
  · simp [hzero]
  · intro i ih
    rw [path_step, hstep, ih]
  · intro i ih
    rw [path_pred, ih]
    have hh := hstep (-(i:ℤ)-1)
    have he : -(i:ℤ)-1+1 = -(i:ℤ) := by omega
    rw [he] at hh
    rw [hh]
    group

theorem map_path (F : G →* H) (f : ℤ → G) (n : ℤ) :
    F (path f n) = path (fun i => F (f i)) n := by
  apply Eq.symm
  apply path_unique
  · simp
  · intro i
    rw [path_step, F.map_mul, F.map_inv]

theorem path_reconstruct (h : ℤ → G) (hzero : h 0 = 1) (n : ℤ) :
    path (fun i => h i * (h (i+1))⁻¹) n = h n := by
  apply path_unique _ _ hzero
  intro i
  group

theorem path_difference (f : ℤ → G) (n : ℤ) :
    path f n * (path f (n+1))⁻¹ = f n := by
  rw [path_step]
  group

variable (ι : Type*)

abbrev NonzeroInt := {n : ℤ // n ≠ 0}
abbrev VertexGroup := FreeGroup (ι × NonzeroInt)
abbrev EdgeGroup := FreeGroup (ι × ℤ)

def vertex (i : ι) (n : ℤ) : VertexGroup ι :=
  if h : n=0 then 1 else FreeGroup.of (i, ⟨n,h⟩)

@[simp] theorem vertex_zero (i : ι) : vertex ι i 0 = 1 := by simp [vertex]

def differenceHom : EdgeGroup ι →* VertexGroup ι :=
  FreeGroup.lift (fun p => vertex ι p.1 p.2 * (vertex ι p.1 (p.2+1))⁻¹)

def pathHom : VertexGroup ι →* EdgeGroup ι :=
  FreeGroup.lift (fun p => path (fun n => FreeGroup.of (p.1,n)) p.2.1)

@[simp] theorem pathHom_vertex (i : ι) (n : ℤ) :
    pathHom ι (vertex ι i n) = path (fun n => FreeGroup.of (i,n)) n := by
  by_cases h : n=0
  · subst n; simp [vertex]
  · simp [vertex, h, pathHom]

theorem path_comp_difference : (pathHom ι).comp (differenceHom ι) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro ⟨i,n⟩
  change pathHom ι (differenceHom ι (FreeGroup.of (i,n))) = FreeGroup.of (i,n)
  rw [differenceHom, FreeGroup.lift_apply_of, (pathHom ι).map_mul,
    (pathHom ι).map_inv, pathHom_vertex, pathHom_vertex]
  exact path_difference _ n

theorem difference_comp_path : (differenceHom ι).comp (pathHom ι) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  rintro ⟨i,n⟩
  change differenceHom ι (pathHom ι (FreeGroup.of (i,n))) = FreeGroup.of (i,n)
  rw [pathHom, FreeGroup.lift_apply_of, map_path]
  simp only [differenceHom, FreeGroup.lift_apply_of]
  change path (fun m => vertex ι i m * (vertex ι i (m+1))⁻¹) n.1 = _
  rw [path_reconstruct _ (vertex_zero ι i)]
  simp [vertex, n.property]

/-- Edge differences form a free basis when the zero vertex is set equal to one. -/
def differenceEquiv : EdgeGroup ι ≃* VertexGroup ι where
  toFun := differenceHom ι
  invFun := pathHom ι
  left_inv x := DFunLike.congr_fun (path_comp_difference ι) x
  right_inv x := DFunLike.congr_fun (difference_comp_path ι) x
  map_mul' := (differenceHom ι).map_mul

@[simp] theorem differenceEquiv_of (i : ι) (n : ℤ) :
    differenceEquiv ι (FreeGroup.of (i,n)) =
      vertex ι i n * (vertex ι i (n+1))⁻¹ := FreeGroup.lift_apply_of

end Submission.FreeGroupIntegerDifferenceBasis
