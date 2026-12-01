module

public import LeanEval.FiveTransitive.F4R4

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement
open CFSG.Applications.LeanEval.FiveTransitive.F4C (commList)

variable {K : Type} [Field K] [CharP K 2] {a : ℕ}

theorem conj_nil {i j : ℕ} (hi : 24 ≤ i) (hi' : i ≤ 47) (hj : 24 ≤ j) (hj' : j ≤ 47)
    (hl : commList i j = []) (s t : K) : Xr i s * Xr j t * (Xr i s)⁻¹ = Xr j t :=
  by rw [(commute_of_nil hi hi' hj hj' hl s t).eq, mul_inv_cancel_right]

theorem conj_single {i j k : ℕ} (hi : 24 ≤ i) (hi' : i ≤ 47) (hj : 24 ≤ j) (hj' : j ≤ 47)
    (hij : i ≠ j) (hl : commList i j = [(1, 1, k)]) (s t : K) :
    Xr i s * Xr j t * (Xr i s)⁻¹ = Xr k (s * t) * Xr j t := by
  have := conj_of_single hi hi' hj hj' hij hl s t
  rw [commutatorElement_def] at this
  rw [← this]; group

theorem shuffle4 {M : Type} [Monoid M] (A B C D : M) (hAB : A * B = B * A) (hAD : A * D = D * A)
    (hCD : C * D = D * C) : A * B * C * D = B * D * (A * C) := by
  calc A * B * C * D = (A * B) * C * D := rfl
    _ = (B * A) * C * D := by rw [hAB]
    _ = B * A * (C * D) := by simp only [mul_assoc]
    _ = B * A * (D * C) := by rw [hCD]
    _ = B * (A * D) * C := by simp only [mul_assoc]
    _ = B * (D * A) * C := by rw [hAD]
    _ = B * D * (A * C) := by simp only [mul_assoc]

/-- The pairing template. -/
theorem pair_template {p q r u : ℕ} (hp : 24 ≤ p) (hp' : p ≤ 47) (hq : 24 ≤ q) (hq' : q ≤ 47)
    (hr : 24 ≤ r) (hr' : r ≤ 47) (hu : 24 ≤ u) (hu' : u ≤ 47)
    (hqr : commList q r = []) (hqu : commList q u = [(1, 1, 47)])
    (hpr : commList p r = [(1, 1, 44)]) (hpu : commList p u = [])
    (hne_qu : q ≠ u) (hne_pr : p ≠ r) (s d : K) :
    (Xr p s * Xr q (sg a s)) * (Xr r d * Xr u (sg a d)) * (Xr p s * Xr q (sg a s))⁻¹ =
      (Xr r d * Xr u (sg a d)) * (Xr 44 (s * d) * Xr 47 (sg a (s * d))) := by
  have e : ∀ g x y : ModGL Tag.F4 K, g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) :=
    fun _ _ _ => by group
  have h1 : Xr q (sg a s) * (Xr r d * Xr u (sg a d)) * (Xr q (sg a s))⁻¹ =
      Xr r d * (Xr 47 (sg a s * sg a d) * Xr u (sg a d)) := by
    rw [e, conj_nil hq hq' hr hr' hqr, conj_single hq hq' hu hu' hne_qu hqu]
  have c1 := conj_single hp hp' hr hr' hne_pr hpr s d
  have c2 := conj_nil (i := p) (j := 47) hp hp' (by norm_num) (by norm_num)
    (cl47' p (Finset.mem_Icc.2 ⟨hp, hp'⟩)) s (sg a s * sg a d)
  have c3 := conj_nil hp hp' hu hu' hpu s (sg a d)
  have hH : ∀ p t, 24 ≤ p → p ≤ 47 → Xr p t ∈ Hu K := fun p t h1 h2 => Xr_mem_Hu h1 h2 t
  calc Xr p s * Xr q (sg a s) * (Xr r d * Xr u (sg a d)) * (Xr p s * Xr q (sg a s))⁻¹
      = Xr p s * (Xr q (sg a s) * (Xr r d * Xr u (sg a d)) * (Xr q (sg a s))⁻¹) *
        (Xr p s)⁻¹ := by group
    _ = Xr p s * (Xr r d * (Xr 47 (sg a s * sg a d) * Xr u (sg a d))) * (Xr p s)⁻¹ := by
        rw [h1]
    _ = (Xr p s * Xr r d * (Xr p s)⁻¹) * (Xr p s * Xr 47 (sg a s * sg a d) * (Xr p s)⁻¹) *
        (Xr p s * Xr u (sg a d) * (Xr p s)⁻¹) := by group
    _ = Xr 44 (s * d) * Xr r d * Xr 47 (sg a s * sg a d) * Xr u (sg a d) := by
        rw [c1, c2, c3]
    _ = Xr r d * Xr u (sg a d) * (Xr 44 (s * d) * Xr 47 (sg a (s * d))) := by
        rw [sg_mul]
        exact shuffle4 _ _ _ _ (cen44 _ _ (hH r d hr hr'))
          (cen44 _ _ (hH u _ hu hu')) (cen47 _ _ (hH u _ hu hu'))

theorem Ab_E2d (s d : K) :
    Ab (a := a) s * E2d (a := a) d * (Ab (a := a) s)⁻¹ = E2d (a := a) d * Zr (a := a) (s * d) :=
  pair_template (p := 24) (q := 33) (r := 43) (u := 46) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) s d

theorem Bb_E1d (s d : K) :
    Bb (a := a) s * E1d (a := a) d * (Bb (a := a) s)⁻¹ = E1d (a := a) d * Zr (a := a) (s * d) :=
  pair_template (p := 31) (q := 40) (r := 36) (u := 39) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) s d

theorem with_extra {M : Type} [Group M] (n y t : M) (h : y * t = t * y) :
    (n * y) * t * (n * y)⁻¹ = n * t * n⁻¹ := by
  have : y * t * y⁻¹ = t := by rw [h, mul_inv_cancel_right]
  calc (n * y) * t * (n * y)⁻¹ = n * (y * t * y⁻¹) * n⁻¹ := by group
    _ = n * t * n⁻¹ := by rw [this]

theorem E1c_Db (s d : K) :
    E1c (a := a) s * Db (a := a) d * (E1c (a := a) s)⁻¹ = Db (a := a) d * Zr (a := a) (s * d) := by
  unfold E1c Db
  have hH : ∀ p t, 24 ≤ p → p ≤ 47 → Xr p t ∈ Hu K := fun p t h1 h2 => Xr_mem_Hu h1 h2 t
  rw [with_extra _ _ _ ((commute_of_nil (i := 39) (j := 41) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) _ _).mul_right
      (commute_of_nil (i := 39) (j := 45) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) _ _) |>.eq)]
  exact pair_template (p := 26) (q := 34) (r := 41) (u := 45) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) s d

theorem E2c_Cb (s d : K) :
    E2c (a := a) s * Cb (a := a) d * (E2c (a := a) s)⁻¹ = Cb (a := a) d * Zr (a := a) (s * d) := by
  unfold E2c Cb
  rw [with_extra _ _ _ ((commute_of_nil (i := 46) (j := 38) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) _ _).mul_right
      (commute_of_nil (i := 46) (j := 42) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel) _ _) |>.eq)]
  exact pair_template (p := 29) (q := 37) (r := 38) (u := 42) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) s d

theorem cn' (p q : ℕ) (s t : K) (hp : 24 ≤ p := by norm_num) (hp' : p ≤ 47 := by norm_num)
    (hq : 24 ≤ q := by norm_num) (hq' : q ≤ 47 := by norm_num)
    (hl : commList p q = [] := by decide +kernel) : Commute (Xr p s) (Xr q t) :=
  commute_of_nil hp hp' hq hq' hl s t

theorem comm_Ab_E1d (s t : K) : Commute (Ab (a := a) s) (E1d (a := a) t) := by
  unfold Ab E1d
  exact (Commute.mul_left (Commute.mul_right (cn' 24 36 _ _) (cn' 24 39 _ _)) (Commute.mul_right (cn' 33 36 _ _) (cn' 33 39 _ _)))

theorem comm_Ab_Cb (s t : K) : Commute (Ab (a := a) s) (Cb (a := a) t) := by
  unfold Ab Cb
  exact (Commute.mul_left (Commute.mul_right (cn' 24 38 _ _) (cn' 24 42 _ _)) (Commute.mul_right (cn' 33 38 _ _) (cn' 33 42 _ _)))

theorem comm_Ab_Db (s t : K) : Commute (Ab (a := a) s) (Db (a := a) t) := by
  unfold Ab Db
  exact (Commute.mul_left (Commute.mul_right (cn' 24 41 _ _) (cn' 24 45 _ _)) (Commute.mul_right (cn' 33 41 _ _) (cn' 33 45 _ _)))

theorem comm_Ab_Zr (s t : K) : Commute (Ab (a := a) s) (Zr (a := a) t) := by
  unfold Ab Zr
  exact (Commute.mul_left (Commute.mul_right (cn' 24 44 _ _) (cn' 24 47 _ _)) (Commute.mul_right (cn' 33 44 _ _) (cn' 33 47 _ _)))

theorem comm_Bb_E2d (s t : K) : Commute (Bb (a := a) s) (E2d (a := a) t) := by
  unfold Bb E2d
  exact (Commute.mul_left (Commute.mul_right (cn' 31 43 _ _) (cn' 31 46 _ _)) (Commute.mul_right (cn' 40 43 _ _) (cn' 40 46 _ _)))

theorem comm_Bb_Cb (s t : K) : Commute (Bb (a := a) s) (Cb (a := a) t) := by
  unfold Bb Cb
  exact (Commute.mul_left (Commute.mul_right (cn' 31 38 _ _) (cn' 31 42 _ _)) (Commute.mul_right (cn' 40 38 _ _) (cn' 40 42 _ _)))

theorem comm_Bb_Db (s t : K) : Commute (Bb (a := a) s) (Db (a := a) t) := by
  unfold Bb Db
  exact (Commute.mul_left (Commute.mul_right (cn' 31 41 _ _) (cn' 31 45 _ _)) (Commute.mul_right (cn' 40 41 _ _) (cn' 40 45 _ _)))

theorem comm_Bb_Zr (s t : K) : Commute (Bb (a := a) s) (Zr (a := a) t) := by
  unfold Bb Zr
  exact (Commute.mul_left (Commute.mul_right (cn' 31 44 _ _) (cn' 31 47 _ _)) (Commute.mul_right (cn' 40 44 _ _) (cn' 40 47 _ _)))

theorem comm_E1c_E1d (s t : K) : Commute (E1c (a := a) s) (E1d (a := a) t) := by
  unfold E1c E1d
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 26 36 _ _) (cn' 26 39 _ _)) (Commute.mul_right (cn' 34 36 _ _) (cn' 34 39 _ _))) (Commute.mul_right (cn' 39 36 _ _) (cn' 39 39 _ _)))

theorem comm_E1c_E2d (s t : K) : Commute (E1c (a := a) s) (E2d (a := a) t) := by
  unfold E1c E2d
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 26 43 _ _) (cn' 26 46 _ _)) (Commute.mul_right (cn' 34 43 _ _) (cn' 34 46 _ _))) (Commute.mul_right (cn' 39 43 _ _) (cn' 39 46 _ _)))

theorem comm_E1c_Cb (s t : K) : Commute (E1c (a := a) s) (Cb (a := a) t) := by
  unfold E1c Cb
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 26 38 _ _) (cn' 26 42 _ _)) (Commute.mul_right (cn' 34 38 _ _) (cn' 34 42 _ _))) (Commute.mul_right (cn' 39 38 _ _) (cn' 39 42 _ _)))

theorem comm_E1c_Zr (s t : K) : Commute (E1c (a := a) s) (Zr (a := a) t) := by
  unfold E1c Zr
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 26 44 _ _) (cn' 26 47 _ _)) (Commute.mul_right (cn' 34 44 _ _) (cn' 34 47 _ _))) (Commute.mul_right (cn' 39 44 _ _) (cn' 39 47 _ _)))

theorem comm_E2c_E1d (s t : K) : Commute (E2c (a := a) s) (E1d (a := a) t) := by
  unfold E2c E1d
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 29 36 _ _) (cn' 29 39 _ _)) (Commute.mul_right (cn' 37 36 _ _) (cn' 37 39 _ _))) (Commute.mul_right (cn' 46 36 _ _) (cn' 46 39 _ _)))

theorem comm_E2c_E2d (s t : K) : Commute (E2c (a := a) s) (E2d (a := a) t) := by
  unfold E2c E2d
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 29 43 _ _) (cn' 29 46 _ _)) (Commute.mul_right (cn' 37 43 _ _) (cn' 37 46 _ _))) (Commute.mul_right (cn' 46 43 _ _) (cn' 46 46 _ _)))

theorem comm_E2c_Db (s t : K) : Commute (E2c (a := a) s) (Db (a := a) t) := by
  unfold E2c Db
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 29 41 _ _) (cn' 29 45 _ _)) (Commute.mul_right (cn' 37 41 _ _) (cn' 37 45 _ _))) (Commute.mul_right (cn' 46 41 _ _) (cn' 46 45 _ _)))

theorem comm_E2c_Zr (s t : K) : Commute (E2c (a := a) s) (Zr (a := a) t) := by
  unfold E2c Zr
  exact (Commute.mul_left (Commute.mul_left (Commute.mul_right (cn' 29 44 _ _) (cn' 29 47 _ _)) (Commute.mul_right (cn' 37 44 _ _) (cn' 37 47 _ _))) (Commute.mul_right (cn' 46 44 _ _) (cn' 46 47 _ _)))

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
