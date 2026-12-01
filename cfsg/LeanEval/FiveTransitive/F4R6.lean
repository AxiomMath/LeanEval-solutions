module

public import LeanEval.FiveTransitive.F4R5

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement
open CFSG.Applications.LeanEval.FiveTransitive.F4C (commList)

variable {K : Type} [Field K] [CharP K 2] {a : ℕ}

theorem blk_add (p q : ℕ) (h : ∀ x y : K, Commute (Xr p x) (Xr q y)) (s t : K) :
    Xr p (s + t) * Xr q (sg a (s + t)) = (Xr p s * Xr q (sg a s)) * (Xr p t * Xr q (sg a t)) := by
  rw [Xr_add, sg_add, Xr_add]
  exact Commute.mul_mul_mul_comm (h t (sg a s)) _ _

theorem E1d_add (s t : K) : E1d (a := a) (s + t) = E1d (a := a) s * E1d (a := a) t :=
  blk_add 36 39 (fun x y => cn' 36 39 x y) s t

theorem E1d_zero : E1d (a := a) (0 : K) = 1 := by
  unfold E1d; rw [Xr_zero, sg_zero, Xr_zero, one_mul]

theorem E2d_add (s t : K) : E2d (a := a) (s + t) = E2d (a := a) s * E2d (a := a) t :=
  blk_add 43 46 (fun x y => cn' 43 46 x y) s t

theorem E2d_zero : E2d (a := a) (0 : K) = 1 := by
  unfold E2d; rw [Xr_zero, sg_zero, Xr_zero, one_mul]

theorem Cb_add (s t : K) : Cb (a := a) (s + t) = Cb (a := a) s * Cb (a := a) t :=
  blk_add 38 42 (fun x y => cn' 38 42 x y) s t

theorem Cb_zero : Cb (a := a) (0 : K) = 1 := by
  unfold Cb; rw [Xr_zero, sg_zero, Xr_zero, one_mul]

theorem Db_add (s t : K) : Db (a := a) (s + t) = Db (a := a) s * Db (a := a) t :=
  blk_add 41 45 (fun x y => cn' 41 45 x y) s t

theorem Db_zero : Db (a := a) (0 : K) = 1 := by
  unfold Db; rw [Xr_zero, sg_zero, Xr_zero, one_mul]

theorem Zr_add (s t : K) : Zr (a := a) (s + t) = Zr (a := a) s * Zr (a := a) t :=
  blk_add 44 47 (fun x y => cn' 44 47 x y) s t

theorem Zr_zero : Zr (a := a) (0 : K) = 1 := by
  unfold Zr; rw [Xr_zero, sg_zero, Xr_zero, one_mul]

theorem comm_E1d_E2d (s t : K) : Commute (E1d (a := a) s) (E2d (a := a) t) := by
  unfold E1d E2d
  exact (Commute.mul_left (Commute.mul_right (cn' 36 43 _ _) (cn' 36 46 _ _)) (Commute.mul_right (cn' 39 43 _ _) (cn' 39 46 _ _)))

theorem comm_E1d_Cb (s t : K) : Commute (E1d (a := a) s) (Cb (a := a) t) := by
  unfold E1d Cb
  exact (Commute.mul_left (Commute.mul_right (cn' 36 38 _ _) (cn' 36 42 _ _)) (Commute.mul_right (cn' 39 38 _ _) (cn' 39 42 _ _)))

theorem comm_E1d_Db (s t : K) : Commute (E1d (a := a) s) (Db (a := a) t) := by
  unfold E1d Db
  exact (Commute.mul_left (Commute.mul_right (cn' 36 41 _ _) (cn' 36 45 _ _)) (Commute.mul_right (cn' 39 41 _ _) (cn' 39 45 _ _)))

theorem comm_E1d_Zr (s t : K) : Commute (E1d (a := a) s) (Zr (a := a) t) := by
  unfold E1d Zr
  exact (Commute.mul_left (Commute.mul_right (cn' 36 44 _ _) (cn' 36 47 _ _)) (Commute.mul_right (cn' 39 44 _ _) (cn' 39 47 _ _)))

theorem comm_E2d_Cb (s t : K) : Commute (E2d (a := a) s) (Cb (a := a) t) := by
  unfold E2d Cb
  exact (Commute.mul_left (Commute.mul_right (cn' 43 38 _ _) (cn' 43 42 _ _)) (Commute.mul_right (cn' 46 38 _ _) (cn' 46 42 _ _)))

theorem comm_E2d_Db (s t : K) : Commute (E2d (a := a) s) (Db (a := a) t) := by
  unfold E2d Db
  exact (Commute.mul_left (Commute.mul_right (cn' 43 41 _ _) (cn' 43 45 _ _)) (Commute.mul_right (cn' 46 41 _ _) (cn' 46 45 _ _)))

theorem comm_E2d_Zr (s t : K) : Commute (E2d (a := a) s) (Zr (a := a) t) := by
  unfold E2d Zr
  exact (Commute.mul_left (Commute.mul_right (cn' 43 44 _ _) (cn' 43 47 _ _)) (Commute.mul_right (cn' 46 44 _ _) (cn' 46 47 _ _)))

theorem comm_Cb_Db (s t : K) : Commute (Cb (a := a) s) (Db (a := a) t) := by
  unfold Cb Db
  exact (Commute.mul_left (Commute.mul_right (cn' 38 41 _ _) (cn' 38 45 _ _)) (Commute.mul_right (cn' 42 41 _ _) (cn' 42 45 _ _)))

theorem comm_Cb_Zr (s t : K) : Commute (Cb (a := a) s) (Zr (a := a) t) := by
  unfold Cb Zr
  exact (Commute.mul_left (Commute.mul_right (cn' 38 44 _ _) (cn' 38 47 _ _)) (Commute.mul_right (cn' 42 44 _ _) (cn' 42 47 _ _)))

theorem comm_Db_Zr (s t : K) : Commute (Db (a := a) s) (Zr (a := a) t) := by
  unfold Db Zr
  exact (Commute.mul_left (Commute.mul_right (cn' 41 44 _ _) (cn' 41 47 _ _)) (Commute.mul_right (cn' 45 44 _ _) (cn' 45 47 _ _)))

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
