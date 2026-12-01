module

public import LeanEval.Ore.Sporadic.M3B.UPure6

/-!
# u-pure 2-groups, part 7: the centraliser of a Klein four group has order ≤ 16

`card_le_sixteen`: if `Y ≤ D` centralises two distinct commuting u-type involutions `d, e ∈ Y`,
then `|Y| ≤ 16`. Proof: with the three 2-dimensional pieces `P₁ = V₊(d) ∩ V₋(e)`,
`P₂ = V₋(d) ∩ V₊(e)`, `P₃ = V₋(d) ∩ V₋(e)`, the subgroups `Kᵢ = {y : y = ±1 on Pᵢ}` cover `Y`, pairwise
meet in `{1, d, e, de}`, and have order ≤ 16; then `card_le_of_three_cover`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- `x` is `±1` on `P`. -/
def PM (x : V →ₗ[K] V) (P : Submodule K V) : Prop :=
  (∀ v ∈ P, x v = v) ∨ (∀ v ∈ P, x v = -v)

theorem units_inv_apply (y : (Module.End K V)ˣ) (v : V) : ((y⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V)
    ((y : V →ₗ[K] V) v) = v := by
  rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

theorem apply_units_inv (y : (Module.End K V)ˣ) (v : V) : (y : V →ₗ[K] V)
    (((y⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V) v) = v := by
  rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]

/-- The subgroup of elements of `Y` that are `±1` on `P` (for `P` stable under `Y`). -/
def pmSub (Y : Subgroup (Module.End K V)ˣ) (P : Submodule K V)
    (hP : ∀ y ∈ Y, ∀ v ∈ P, (y : V →ₗ[K] V) v ∈ P) : Subgroup (Module.End K V)ˣ where
  carrier := {y | y ∈ Y ∧ PM (y : V →ₗ[K] V) P}
  one_mem' := ⟨Y.one_mem, Or.inl fun v _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, hpa⟩ ⟨hb, hpb⟩
    refine ⟨Y.mul_mem ha hb, ?_⟩
    simp only [Units.val_mul]
    rcases hpa with h1 | h1 <;> rcases hpb with h2 | h2
    · exact Or.inl fun v hv => by rw [Module.End.mul_apply, h2 v hv, h1 v hv]
    · exact Or.inr fun v hv => by rw [Module.End.mul_apply, h2 v hv, map_neg, h1 v hv]
    · exact Or.inr fun v hv => by rw [Module.End.mul_apply, h2 v hv, h1 v hv]
    · exact Or.inl fun v hv => by rw [Module.End.mul_apply, h2 v hv, map_neg, h1 v hv, neg_neg]
  inv_mem' := by
    rintro a ⟨ha, hpa⟩
    refine ⟨Y.inv_mem ha, ?_⟩
    rcases hpa with h1 | h1
    · refine Or.inl fun v hv => ?_
      have hm := hP _ (Y.inv_mem ha) v hv
      rw [← h1 _ hm, apply_units_inv]
    · refine Or.inr fun v hv => ?_
      have hm := hP _ (Y.inv_mem ha) v hv
      have := h1 _ hm
      rw [apply_units_inv] at this
      calc ((a⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V) v
          = -(-(((a⁻¹ : (Module.End K V)ˣ) : V →ₗ[K] V) v)) := (neg_neg _).symm
        _ = -v := by rw [← this]

/-- The subgroup of elements of `Y` that are trivial on `P`. -/
def trivSub (Y : Subgroup (Module.End K V)ˣ) (P : Submodule K V)
    (hP : ∀ y ∈ Y, ∀ v ∈ P, (y : V →ₗ[K] V) v ∈ P) : Subgroup (Module.End K V)ˣ where
  carrier := {y | y ∈ Y ∧ ∀ v ∈ P, (y : V →ₗ[K] V) v = v}
  one_mem' := ⟨Y.one_mem, fun v _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩
    exact ⟨Y.mul_mem ha hb, fun v hv => by
      rw [Units.val_mul, Module.End.mul_apply, h2 v hv, h1 v hv]⟩
  inv_mem' := by
    rintro a ⟨ha, h1⟩
    exact ⟨Y.inv_mem ha, fun v hv => by
      rw [← h1 _ (hP _ (Y.inv_mem ha) v hv), apply_units_inv]⟩

theorem false_of_pm {x : V →ₗ[K] V} {P : Submodule K V} {w : V} (hw : w ∈ P) (hw0 : w ≠ 0)
    (h1 : ∀ v ∈ P, x v = v) (h2 : ∀ v ∈ P, x v = -v) : False := by
  have := (h1 w hw).symm.trans (h2 w hw)
  exact hw0 (eq_zero_of_add_self (by nth_rewrite 1 [this]; exact neg_add_cancel w))

theorem false_of_pm_sq {x : V →ₗ[K] V} {P : Submodule K V} {w : V} (hw : w ∈ P) (hw0 : w ≠ 0)
    (h1 : PM x P) (h2 : ∀ v ∈ P, x (x v) = -v) : False := by
  have h3 := h2 w hw
  rcases h1 with h | h
  · rw [h w hw, h w hw] at h3
    exact hw0 (eq_zero_of_add_self (by nth_rewrite 1 [h3]; exact neg_add_cancel w))
  · rw [h w hw, map_neg, h w hw, neg_neg] at h3
    exact hw0 (eq_zero_of_add_self (by nth_rewrite 1 [h3]; exact neg_add_cancel w))

/-- Standing data: `Y ≤ D` centralises distinct commuting u-type involutions `d, e ∈ Y`. -/
structure KY (B : LinearMap.BilinForm K V) (DD Y : Subgroup (Module.End K V)ˣ)
    (d e : (Module.End K V)ˣ) : Prop where
  ud : UData B DD
  hY : Y ≤ DD
  hdY : d ∈ Y
  heY : e ∈ Y
  hd2 : orderOf d = 2
  he2 : orderOf e = 2
  hne : d ≠ e
  hcd : ∀ y ∈ Y, Commute y d
  hce : ∀ y ∈ Y, Commute y e

namespace KY

variable {DD Y : Subgroup (Module.End K V)ˣ} {d e : (Module.End K V)ˣ} (k : KY B DD Y d e)
include k

theorem hde : Commute d e := (k.hce d k.hdY)
theorem kd : KleinData B (d : V →ₗ[K] V) e :=
  k.ud.kleinData (k.hY k.hdY) (k.hY k.heY) k.hd2 k.he2 k.hde k.hne

theorem cd (y) (hy : y ∈ Y) : Commute (d : V →ₗ[K] V) y := val_commute (k.hcd y hy).symm
theorem ce (y) (hy : y ∈ Y) : Commute (e : V →ₗ[K] V) y := val_commute (k.hce y hy).symm

theorem st1 : ∀ y ∈ Y, ∀ v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
    (y : V →ₗ[K] V) v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V) :=
  fun y hy _ hv => stable_fn (k.cd y hy) (k.ce y hy) hv
theorem st2 : ∀ y ∈ Y, ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V),
    (y : V →ₗ[K] V) v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V) :=
  fun y hy _ hv => stable_nf (k.cd y hy) (k.ce y hy) hv
theorem st3 : ∀ y ∈ Y, ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
    (y : V →ₗ[K] V) v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V) :=
  fun y hy _ hv => stable_nn (k.cd y hy) (k.ce y hy) hv

theorem pow2 {y} (hy : y ∈ Y) : ∃ n : ℕ, ∀ v : V, ((y : V →ₗ[K] V) ^ (2 ^ n)) v = v := by
  obtain ⟨n, hn⟩ := k.ud.two y (k.hY hy)
  exact ⟨n, fun v => by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one, Module.End.one_apply]⟩

theorem type1 {y} (hy : y ∈ Y) :
    PM (y : V →ₗ[K] V) (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V)) ∨
      ∀ v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
        (y : V →ₗ[K] V) ((y : V →ₗ[K] V) v) = -v := by
  obtain ⟨n, hn⟩ := k.pow2 hy
  rcases two_dim_type k.ud.hA k.kd.dims.2.1 k.kd.nondeg_P1 (k.ud.pres y (k.hY hy))
    (k.st1 y hy) (k := n) (fun v _ => hn v) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem type2 {y} (hy : y ∈ Y) :
    PM (y : V →ₗ[K] V) (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V)) ∨
      ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V),
        (y : V →ₗ[K] V) ((y : V →ₗ[K] V) v) = -v := by
  obtain ⟨n, hn⟩ := k.pow2 hy
  rcases two_dim_type k.ud.hA k.kd.dims.2.2.1 k.kd.nondeg_P2 (k.ud.pres y (k.hY hy))
    (k.st2 y hy) (k := n) (fun v _ => hn v) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem type3 {y} (hy : y ∈ Y) :
    PM (y : V →ₗ[K] V) (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V)) ∨
      ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
        (y : V →ₗ[K] V) ((y : V →ₗ[K] V) v) = -v := by
  obtain ⟨n, hn⟩ := k.pow2 hy
  rcases two_dim_type k.ud.hA k.kd.dims.2.2.2 k.kd.nondeg_P3 (k.ud.pres y (k.hY hy))
    (k.st3 y hy) (k := n) (fun v _ => hn v) with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem nz1 : ∃ w ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V), w ≠ 0 :=
  exists_ne_zero_of_finrank_pos (by rw [k.kd.dims.2.1]; norm_num)
theorem nz2 : ∃ w ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V), w ≠ 0 :=
  exists_ne_zero_of_finrank_pos (by rw [k.kd.dims.2.2.1]; norm_num)
theorem nz3 : ∃ w ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V), w ≠ 0 :=
  exists_ne_zero_of_finrank_pos (by rw [k.kd.dims.2.2.2]; norm_num)

theorem inv_d (v : V) : (d : V →ₗ[K] V) ((d : V →ₗ[K] V) v) = v := by
  simpa using congrArg (· v) (val_mul_self k.hd2)
theorem inv_e (v : V) : (e : V →ₗ[K] V) ((e : V →ₗ[K] V) v) = v := by
  simpa using congrArg (· v) (val_mul_self k.he2)
theorem de_comm (v : V) : (d : V →ₗ[K] V) ((e : V →ₗ[K] V) v) =
    (e : V →ₗ[K] V) ((d : V →ₗ[K] V) v) := by
  simpa using congrArg (· v) (val_commute k.hde).eq

theorem negd_split {x : V →ₗ[K] V}
    (h2 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V), x v = v)
    (h3 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V), x v = v) :
    ∀ v ∈ negS (d : V →ₗ[K] V), x v = v := by
  intro v hv
  have hev : (e : V →ₗ[K] V) v ∈ negS (d : V →ₗ[K] V) := negS_stable (val_commute k.hde).eq hv
  rw [decomp_vec (e : V →ₗ[K] V) v, map_add, map_smul, map_smul]
  rw [h2 _ ⟨(negS _).add_mem hv hev, add_mem_fixS (val_mul_self k.he2) v⟩,
    h3 _ ⟨(negS _).sub_mem hv hev, sub_mem_negS (val_mul_self k.he2) v⟩]

theorem nege_split {x : V →ₗ[K] V}
    (h1 : ∀ v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V), x v = v)
    (h3 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V), x v = v) :
    ∀ v ∈ negS (e : V →ₗ[K] V), x v = v := by
  intro v hv
  have hdv : (d : V →ₗ[K] V) v ∈ negS (e : V →ₗ[K] V) :=
    negS_stable (val_commute k.hde).symm.eq hv
  rw [decomp_vec (d : V →ₗ[K] V) v, map_add, map_smul, map_smul]
  rw [h1 _ ⟨add_mem_fixS (val_mul_self k.hd2) v, (negS _).add_mem hv hdv⟩,
    h3 _ ⟨sub_mem_negS (val_mul_self k.hd2) v, (negS _).sub_mem hv hdv⟩]

theorem negde_split {x : V →ₗ[K] V}
    (h1 : ∀ v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V), x v = v)
    (h2 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V), x v = v) :
    ∀ v ∈ negS ((d : V →ₗ[K] V) * (e : V →ₗ[K] V)), x v = v := by
  intro v hv
  have hv' : (d : V →ₗ[K] V) ((e : V →ₗ[K] V) v) = -v := by
    simpa [Module.End.mul_apply] using mem_negS.mp hv
  have hev : (e : V →ₗ[K] V) v = -(d : V →ₗ[K] V) v := by
    have := congrArg (d : V →ₗ[K] V) hv'
    rwa [k.inv_d, map_neg] at this
  have hedv : (e : V →ₗ[K] V) ((d : V →ₗ[K] V) v) = -v := by rw [← k.de_comm, hv']
  rw [decomp_vec (d : V →ₗ[K] V) v, map_add, map_smul, map_smul]
  rw [h1 _ ⟨add_mem_fixS (val_mul_self k.hd2) v, mem_negS.mpr (by
      rw [map_add, hev, hedv, neg_add_rev, add_comm])⟩,
    h2 _ ⟨sub_mem_negS (val_mul_self k.hd2) v, mem_fixS.mpr (by
      rw [map_sub, hev, hedv, sub_neg_eq_add, neg_add_eq_sub])⟩]

theorem deY : d * e ∈ Y := Y.mul_mem k.hdY k.heY
theorem de2 : orderOf (d * e) = 2 := by
  refine orderOf_eq_two (mul_self_of_commute (mul_self_of_orderOf k.hd2)
    (mul_self_of_orderOf k.he2) k.hde) ?_
  intro h
  apply k.hne
  calc d = d * (e * e) := by rw [mul_self_of_orderOf k.he2, mul_one]
    _ = e := by rw [← mul_assoc, h, one_mul]
theorem cde : ∀ y ∈ Y, Commute y (d * e) := fun y hy => (k.hcd y hy).mul_right (k.hce y hy)

theorem faithD {z} (hz : z ∈ Y)
    (h2 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V),
      (z : V →ₗ[K] V) v = v)
    (h3 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
      (z : V →ₗ[K] V) v = v) : z = 1 :=
  k.ud.faithful k.hY k.hdY k.hd2 k.hcd hz (k.negd_split h2 h3)

theorem faithE {z} (hz : z ∈ Y)
    (h1 : ∀ v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
      (z : V →ₗ[K] V) v = v)
    (h3 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
      (z : V →ₗ[K] V) v = v) : z = 1 :=
  k.ud.faithful k.hY k.heY k.he2 k.hce hz (k.nege_split h1 h3)

theorem faithDE {z} (hz : z ∈ Y)
    (h1 : ∀ v ∈ (fixS (d : V →ₗ[K] V) ⊓ negS (e : V →ₗ[K] V) : Submodule K V),
      (z : V →ₗ[K] V) v = v)
    (h2 : ∀ v ∈ (negS (d : V →ₗ[K] V) ⊓ fixS (e : V →ₗ[K] V) : Submodule K V),
      (z : V →ₗ[K] V) v = v) : z = 1 := by
  apply k.ud.faithful k.hY k.deY k.de2 k.cde hz
  rw [Units.val_mul]
  exact k.negde_split h1 h2

end KY

end CFSG.LeanEval.Ore.M3B.UPure
