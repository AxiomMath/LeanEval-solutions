module

public import LeanEval.FiveTransitive.F4R6

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Ree

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
open scoped commutatorElement
open CFSG.Applications.LeanEval.FiveTransitive.F4C (commList)

variable {K : Type} [Field K] [CharP K 2] {a : ℕ}

theorem Zr_comm_Hu (x : K) {y : ModGL Tag.F4 K} (hy : y ∈ Hu K) : Zr (a := a) x * y = y * Zr (a := a) x := by
  unfold Zr
  have h1 := cen44 (K := K) x y hy
  have h2 := cen47 (K := K) (sg a x) y hy
  calc Xr 44 x * Xr 47 (sg a x) * y = Xr 44 x * (Xr 47 (sg a x) * y) := mul_assoc _ _ _
    _ = Xr 44 x * (y * Xr 47 (sg a x)) := by rw [h2]
    _ = (Xr 44 x * y) * Xr 47 (sg a x) := (mul_assoc _ _ _).symm
    _ = (y * Xr 44 x) * Xr 47 (sg a x) := by rw [h1]
    _ = y * (Xr 44 x * Xr 47 (sg a x)) := mul_assoc _ _ _

theorem Zr_mem_Hu (x : K) : Zr (a := a) x ∈ Hu K := by
  unfold Zr
  exact (Hu K).mul_mem (Xr_mem_Hu (by norm_num) (by norm_num) _) (Xr_mem_Hu (by norm_num) (by norm_num) _)

theorem blk2_mem_Hu {p q : ℕ} (hp : 24 ≤ p) (hp' : p ≤ 47) (hq : 24 ≤ q) (hq' : q ≤ 47) (s : K) :
    Xr p s * Xr q (sg a s) ∈ Hu K :=
  (Hu K).mul_mem (Xr_mem_Hu hp hp' _) (Xr_mem_Hu hq hq' _)

theorem E1d_mem_Hu (s : K) : E1d (a := a) s ∈ Hu K := blk2_mem_Hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
theorem E2d_mem_Hu (s : K) : E2d (a := a) s ∈ Hu K := blk2_mem_Hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
theorem Cb_mem_Hu (s : K) : Cb (a := a) s ∈ Hu K := blk2_mem_Hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) s
theorem Db_mem_Hu (s : K) : Db (a := a) s ∈ Hu K := blk2_mem_Hu (by norm_num) (by norm_num) (by norm_num) (by norm_num) s

/-- The abelian group `γ`: `(d, u) ↦ E1d d₁ E2d d₂ Cb d₃ Db d₄ Zr u`. -/
@[expose] noncomputable def Gel (d : K × K × K × K) (u : K) : ModGL Tag.F4 K :=
  E1d (a := a) d.1 * (E2d (a := a) d.2.1 * (Cb (a := a) d.2.2.1 * (Db (a := a) d.2.2.2 * Zr (a := a) u)))

theorem Gel_mem_Hu (d : K × K × K × K) (u : K) : Gel (a := a) d u ∈ Hu K := by
  unfold Gel
  exact (Hu K).mul_mem (E1d_mem_Hu _) ((Hu K).mul_mem (E2d_mem_Hu _) ((Hu K).mul_mem (Cb_mem_Hu _)
    ((Hu K).mul_mem (Db_mem_Hu _) (Zr_mem_Hu _))))

theorem Gel_add_u (d : K × K × K × K) (u x : K) :
    Gel (a := a) d (u + x) = Gel (a := a) d u * Zr (a := a) x := by
  unfold Gel
  rw [Zr_add]
  simp only [mul_assoc]

theorem mm {M : Type} [Monoid M] (x X y Y : M) (h : Commute X y) :
    (x * X) * (y * Y) = (x * y) * (X * Y) := by
  calc (x * X) * (y * Y) = x * (X * y) * Y := by simp only [mul_assoc]
    _ = x * (y * X) * Y := by rw [h.eq]
    _ = (x * y) * (X * Y) := by simp only [mul_assoc]

theorem Gel_mul (d d' : K × K × K × K) (u u' : K) :
    Gel (a := a) d u * Gel (a := a) d' u' = Gel (a := a) (d + d') (u + u') := by
  unfold Gel
  have c1 : Commute (E2d (a := a) d.2.1 * (Cb (a := a) d.2.2.1 * (Db (a := a) d.2.2.2 * Zr (a := a) u)))
      (E1d (a := a) d'.1) :=
    Commute.mul_left (comm_E1d_E2d _ _).symm (Commute.mul_left (comm_E1d_Cb _ _).symm
      (Commute.mul_left (comm_E1d_Db _ _).symm (comm_E1d_Zr _ _).symm))
  have c2 : Commute (Cb (a := a) d.2.2.1 * (Db (a := a) d.2.2.2 * Zr (a := a) u))
      (E2d (a := a) d'.2.1) :=
    Commute.mul_left (comm_E2d_Cb _ _).symm (Commute.mul_left (comm_E2d_Db _ _).symm
      (comm_E2d_Zr _ _).symm)
  have c3 : Commute (Db (a := a) d.2.2.2 * Zr (a := a) u) (Cb (a := a) d'.2.2.1) :=
    Commute.mul_left (comm_Cb_Db _ _).symm (comm_Cb_Zr _ _).symm
  have c4 : Commute (Zr (a := a) u) (Db (a := a) d'.2.2.2) := (comm_Db_Zr _ _).symm
  rw [mm _ _ _ _ c1, mm _ _ _ _ c2, mm _ _ _ _ c3, mm _ _ _ _ c4]
  simp only [Prod.fst_add, Prod.snd_add, E1d_add, E2d_add, Cb_add, Db_add, Zr_add]

theorem conj_mul_central {M : Type} [Group M] (n x y z1 z2 : M) (hx : n * x * n⁻¹ = x * z1)
    (hy : n * y * n⁻¹ = y * z2) (hz : z1 * y = y * z1) :
    n * (x * y) * n⁻¹ = (x * y) * (z1 * z2) := by
  calc n * (x * y) * n⁻¹ = (n * x * n⁻¹) * (n * y * n⁻¹) := by group
    _ = (x * z1) * (y * z2) := by rw [hx, hy]
    _ = x * (z1 * y) * z2 := by simp only [mul_assoc]
    _ = x * (y * z1) * z2 := by rw [hz]
    _ = (x * y) * (z1 * z2) := by simp only [mul_assoc]

theorem conj_Gel (N : ModGL Tag.F4 K) (d : K × K × K × K) (u x1 x2 x3 x4 : K)
    (h1 : N * E1d (a := a) d.1 * N⁻¹ = E1d (a := a) d.1 * Zr (a := a) x1)
    (h2 : N * E2d (a := a) d.2.1 * N⁻¹ = E2d (a := a) d.2.1 * Zr (a := a) x2)
    (h3 : N * Cb (a := a) d.2.2.1 * N⁻¹ = Cb (a := a) d.2.2.1 * Zr (a := a) x3)
    (h4 : N * Db (a := a) d.2.2.2 * N⁻¹ = Db (a := a) d.2.2.2 * Zr (a := a) x4)
    (h5 : N * Zr (a := a) u * N⁻¹ = Zr (a := a) u) :
    N * Gel (a := a) d u * N⁻¹ = Gel (a := a) d (u + (x1 + x2 + x3 + x4)) := by
  have h5' : N * Zr (a := a) u * N⁻¹ = Zr (a := a) u * Zr (a := a) 0 := by
    rw [h5, Zr_zero, mul_one]
  have s4 := conj_mul_central N _ _ _ _ h4 h5'
    (Zr_comm_Hu x4 (Zr_mem_Hu u))
  have s3 := conj_mul_central N _ _ _ _ h3 s4
    (Zr_comm_Hu x3 ((Hu K).mul_mem (Db_mem_Hu _) (Zr_mem_Hu u)))
  have s2 := conj_mul_central N _ _ _ _ h2 s3
    (Zr_comm_Hu x2 ((Hu K).mul_mem (Cb_mem_Hu _) ((Hu K).mul_mem (Db_mem_Hu _) (Zr_mem_Hu u))))
  have s1 := conj_mul_central N _ _ _ _ h1 s2
    (Zr_comm_Hu x1 ((Hu K).mul_mem (E2d_mem_Hu _) ((Hu K).mul_mem (Cb_mem_Hu _)
      ((Hu K).mul_mem (Db_mem_Hu _) (Zr_mem_Hu u)))))
  unfold Gel
  rw [s1]
  have : Zr (a := a) x1 * (Zr (a := a) x2 * (Zr (a := a) x3 * (Zr (a := a) x4 * Zr (a := a) 0))) =
      Zr (a := a) (x1 + (x2 + (x3 + (x4 + 0)))) := by
    rw [Zr_add, Zr_add, Zr_add, Zr_add]
  rw [this]
  have e : u + (x1 + x2 + x3 + x4) = u + (x1 + (x2 + (x3 + (x4 + 0)))) := by ring
  rw [e]
  have := Gel_add_u (a := a) d u (x1 + (x2 + (x3 + (x4 + 0))))
  unfold Gel at this
  rw [this]

theorem conj_of_commute {M : Type} [Group M] (N g : M) (h : Commute N g) : N * g * N⁻¹ = g * 1 := by
  rw [h.eq, mul_inv_cancel_right, mul_one]

theorem conj_of_commute_Zr (N g : ModGL Tag.F4 K) (h : Commute N g) :
    N * g * N⁻¹ = g * Zr (a := a) 0 := by
  rw [Zr_zero]; exact conj_of_commute N g h

theorem Ab_Gel (s : K) (d : K × K × K × K) (u : K) :
    Ab (a := a) s * Gel (a := a) d u * (Ab (a := a) s)⁻¹ =
      Gel (a := a) d (u + (0 + s * d.2.1 + 0 + 0)) := by
  refine conj_Gel _ d u 0 _ 0 0 ?_ (Ab_E2d s _) ?_ ?_ ?_
  · exact conj_of_commute_Zr _ _ (comm_Ab_E1d s _)
  · exact conj_of_commute_Zr _ _ (comm_Ab_Cb s _)
  · exact conj_of_commute_Zr _ _ (comm_Ab_Db s _)
  · rw [(comm_Ab_Zr s _).eq, mul_inv_cancel_right]

theorem Bb_Gel (s : K) (d : K × K × K × K) (u : K) :
    Bb (a := a) s * Gel (a := a) d u * (Bb (a := a) s)⁻¹ =
      Gel (a := a) d (u + (s * d.1 + 0 + 0 + 0)) := by
  refine conj_Gel _ d u _ 0 0 0 (Bb_E1d s _) ?_ ?_ ?_ ?_
  · exact conj_of_commute_Zr _ _ (comm_Bb_E2d s _)
  · exact conj_of_commute_Zr _ _ (comm_Bb_Cb s _)
  · exact conj_of_commute_Zr _ _ (comm_Bb_Db s _)
  · rw [(comm_Bb_Zr s _).eq, mul_inv_cancel_right]

theorem E1c_Gel (s : K) (d : K × K × K × K) (u : K) :
    E1c (a := a) s * Gel (a := a) d u * (E1c (a := a) s)⁻¹ =
      Gel (a := a) d (u + (0 + 0 + 0 + s * d.2.2.2)) := by
  refine conj_Gel _ d u 0 0 0 _ ?_ ?_ ?_ (E1c_Db s _) ?_
  · exact conj_of_commute_Zr _ _ (comm_E1c_E1d s _)
  · exact conj_of_commute_Zr _ _ (comm_E1c_E2d s _)
  · exact conj_of_commute_Zr _ _ (comm_E1c_Cb s _)
  · rw [(comm_E1c_Zr s _).eq, mul_inv_cancel_right]

theorem E2c_Gel (s : K) (d : K × K × K × K) (u : K) :
    E2c (a := a) s * Gel (a := a) d u * (E2c (a := a) s)⁻¹ =
      Gel (a := a) d (u + (0 + 0 + s * d.2.2.1 + 0)) := by
  refine conj_Gel _ d u 0 0 _ 0 ?_ ?_ (E2c_Cb s _) ?_ ?_
  · exact conj_of_commute_Zr _ _ (comm_E2c_E1d s _)
  · exact conj_of_commute_Zr _ _ (comm_E2c_E2d s _)
  · exact conj_of_commute_Zr _ _ (comm_E2c_Db s _)
  · rw [(comm_E2c_Zr s _).eq, mul_inv_cancel_right]

/-- The family `n c`. -/
@[expose] noncomputable def Nel (c : K × K × K × K) : ModGL Tag.F4 K :=
  Ab (a := a) c.1 * (Bb (a := a) c.2.1 * (E1c (a := a) c.2.2.1 * E2c (a := a) c.2.2.2))

/-- The pairing. -/
@[expose] def Bf (c d : K × K × K × K) : K :=
  c.1 * d.2.1 + c.2.1 * d.1 + c.2.2.1 * d.2.2.2 + c.2.2.2 * d.2.2.1

theorem Nel_conj (c d : K × K × K × K) (u : K) :
    Nel (a := a) c * Gel (a := a) d u * (Nel (a := a) c)⁻¹ = Gel (a := a) d (u + Bf c d) := by
  unfold Nel
  have e : ∀ A B C D G : ModGL Tag.F4 K, (A * (B * (C * D))) * G * (A * (B * (C * D)))⁻¹ =
      A * (B * (C * (D * G * D⁻¹) * C⁻¹) * B⁻¹) * A⁻¹ := fun _ _ _ _ _ => by group
  rw [e, E2c_Gel, E1c_Gel, Bb_Gel, Ab_Gel]
  congr 1
  unfold Bf
  ring

end CFSG.Applications.LeanEval.FiveTransitive.F4Ree
