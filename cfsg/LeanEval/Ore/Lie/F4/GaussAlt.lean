module

public import LeanEval.Ore.Lie.F4.GaussGeo
public import LeanEval.Ore.Lie.F4.GaussAltCore
public import LeanEval.Ore.Lie.F4.GaussH2Lvl

/-!
# G2: replacing a bad triple by a good one

For `G2` (`lG` long, `sG` short) the only `(j, r, c)` for which the conjugation polynomial may have
degree `> 4` are three triples with `j = sG`.  If the commutator entry at such a triple is
nonzero, so is the commutator entry at an explicit good triple with `j = lG`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

@[expose] def lG : Fin Tag.G2.rank := ⟨0, by decide⟩
@[expose] def sG : Fin Tag.G2.rank := ⟨1, by decide⟩

theorem vec_ext {u v : Fin Tag.G2.rank → ℤ} (h0 : u lG = v lG) (h1 : u sG = v sG) : u = v := by
  funext i
  rcases i with ⟨_ | _ | i, hi⟩
  · exact h0
  · exact h1
  · exact absurd hi (by have : Tag.G2.rank = 2 := rfl; omega)

theorem vG_lG (a b : ℤ) : vG a b lG = a := by simp [vG, lG]
theorem vG_sG (a b : ℤ) : vG a b sG = b := by simp [vG, sG]

theorem sG_ne_lG : sG ≠ lG := by decide
theorem lG_ne_sG : lG ≠ sG := by decide

theorem vG_add_lG (a b : ℤ) : vG a b + Pi.single lG 1 = vG (a + 1) b := by
  refine vec_ext ?_ ?_ <;> simp only [Pi.add_apply, vG_lG, vG_sG, Pi.single_apply, sG_ne_lG, lG_ne_sG, if_true, if_false] <;> ring

theorem vG_add_sG (a b : ℤ) : vG a b + Pi.single sG 1 = vG a (b + 1) := by
  refine vec_ext ?_ ?_ <;> simp only [Pi.add_apply, vG_lG, vG_sG, Pi.single_apply, sG_ne_lG, lG_ne_sG, if_true, if_false] <;> ring

/-- Lattice weight equations with `vG`. -/
theorem eq_vG {u : Fin Tag.G2.rank → ℤ} {a b : ℤ} (h0 : u lG = a) (h1 : u sG = b) : u = vG a b :=
  vec_ext (by rw [h0, vG_lG]) (by rw [h1, vG_sG])

/-- The root label with lattice weight `vG a b`. -/
@[expose] def lr (a b : ℤ) (h : vG a b ∈ rootFinset Tag.G2 := by decide +kernel) : Label Tag.G2 :=
  Sum.inr ⟨vG a b, mem_rootFinset.1 h⟩

theorem lw_lr (a b : ℤ) (h : vG a b ∈ rootFinset Tag.G2) : (lr a b h).latticeWeight = vG a b := rfl

theorem height_vG (a b : ℤ) : height (τ := Tag.G2) (vG a b) = a + b := by
  unfold height
  rw [show (Finset.univ : Finset (Fin Tag.G2.rank)) = {lG, sG} from by decide]
  rw [Finset.sum_pair (by decide)]
  simp [vG_lG, vG_sG]

theorem weight_lr (a b : ℤ) (h : vG a b ∈ rootFinset Tag.G2) : (lr a b h).weight = a + b := by
  show height (τ := Tag.G2) (vG a b) = a + b
  exact height_vG a b

theorem hnone_of {z : Fin Tag.G2.rank → ℤ} (hz : z ∉ vecSetG2) : ∀ y : Label Tag.G2, y.latticeWeight ≠ z :=
  fun y h => hz (h ▸ lw_mem_vecSetG2 y)

section Low
variable {K : Type} [Field K]

theorem lw_sub_sG {ξ : Label Tag.G2} {a b : ℤ}
    (h : vG a b = ξ.latticeWeight + Pi.single sG 1) : ξ.latticeWeight = vG a (b - 1) := by
  have h0 := congrFun h lG
  have h1 := congrFun h sG
  simp only [vG_lG, vG_sG, Pi.add_apply, Pi.single_apply, lG_ne_sG, if_false, if_true] at h0 h1
  exact eq_vG (by omega) (by omega)

theorem lw_sub_lG {ξ : Label Tag.G2} {a b : ℤ}
    (h : vG a b = ξ.latticeWeight + Pi.single lG 1) : ξ.latticeWeight = vG (a - 1) b := by
  have h0 := congrFun h lG
  have h1 := congrFun h sG
  simp only [vG_lG, vG_sG, Pi.add_apply, Pi.single_apply, sG_ne_lG, if_false, if_true] at h0 h1
  exact eq_vG (by omega) (by omega)

theorem low_pack (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) {m : ℕ}
    {j : Fin Tag.G2.rank} {ρ γ : Label Tag.G2} (hsh : ρ.weight + 1 = γ.weight + m)
    (hne : (A * Fmat Tag.G2 K j - Fmat Tag.G2 K j * A) (posEquiv Tag.G2 ρ) (posEquiv Tag.G2 γ) ≠ 0)
    (hg : GoodY j ρ.latticeWeight γ.latticeWeight) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + 1 = wtF Tag.G2 c' + m ∧
      (A * Fmat Tag.G2 K j' - Fmat Tag.G2 K j' * A) r' c' ≠ 0 ∧
      GoodY j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight :=
  ⟨j, _, _, by simpa [wtF] using hsh, hne, by simpa using hg⟩

theorem altLeftL (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) {m : ℕ}
    (j' : Fin Tag.G2.rank) (ρ ξ γ' : Label Tag.G2)
    (hF : Fmat Tag.G2 K j' (posEquiv _ ξ) (posEquiv _ γ') ≠ 0) (hξ : ξ.latticeWeight ≠ 0)
    (hnone : ∀ y : Label Tag.G2, y.latticeWeight ≠ ρ.latticeWeight + Pi.single j' 1)
    (hA : A (posEquiv _ ρ) (posEquiv _ ξ) ≠ 0) (hsh : ρ.weight + 1 = γ'.weight + m)
    (hg : GoodY j' ρ.latticeWeight γ'.latticeWeight) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + 1 = wtF Tag.G2 c' + m ∧
      (A * Fmat Tag.G2 K j' - Fmat Tag.G2 K j' * A) r' c' ≠ 0 ∧
      GoodY j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight :=
  low_pack A hsh (commF_left A _ (fun _ _ h => (Fsupp h).2) ρ ξ γ' hF hξ hnone hA) hg

theorem altRightL (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) {m : ℕ}
    (j' : Fin Tag.G2.rank) (ρ' ξ γ : Label Tag.G2)
    (hF : Fmat Tag.G2 K j' (posEquiv _ ρ') (posEquiv _ ξ) ≠ 0) (hξ : ξ.latticeWeight ≠ 0)
    (hnone : ∀ y : Label Tag.G2, y.latticeWeight + Pi.single j' 1 ≠ γ.latticeWeight)
    (hA : A (posEquiv _ ξ) (posEquiv _ γ) ≠ 0) (hsh : ρ'.weight + 1 = γ.weight + m)
    (hg : GoodY j' ρ'.latticeWeight γ.latticeWeight) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + 1 = wtF Tag.G2 c' + m ∧
      (A * Fmat Tag.G2 K j' - Fmat Tag.G2 K j' * A) r' c' ≠ 0 ∧
      GoodY j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight :=
  low_pack A hsh (commF_right A _ (fun _ _ h => (Fsupp h).2) ρ' ξ γ hF hξ hnone hA) hg

end Low

section LowAlt
variable {K : Type} [Field K]

theorem hnone_addL {a b : ℤ} (hz : vG (a + 1) b ∉ vecSetG2) :
    ∀ y : Label Tag.G2, y.latticeWeight ≠ vG a b + Pi.single lG 1 := by
  rw [vG_add_lG]; exact hnone_of hz

theorem hnone_subL {a b : ℤ} (hz : vG (a - 1) b ∉ vecSetG2) :
    ∀ y : Label Tag.G2, y.latticeWeight + Pi.single lG 1 ≠ vG a b :=
  fun y h => hnone_of hz y (lw_sub_lG h.symm)

theorem lowerAlt (hU : UnitStr Tag.G2 K) (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K)
    {m : ℕ} (hm : 2 ≤ m) (j : Fin Tag.G2.rank) (r c : Fin (nLab Tag.G2))
    (hsh : wtF Tag.G2 r + 1 = wtF Tag.G2 c + m)
    (hne : (A * Fmat Tag.G2 K j - Fmat Tag.G2 K j * A) r c ≠ 0) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + 1 = wtF Tag.G2 c' + m ∧
      (A * Fmat Tag.G2 K j' - Fmat Tag.G2 K j' * A) r' c' ≠ 0 ∧
      GoodY j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight := by
  obtain ⟨ρ, rfl⟩ := (posEquiv Tag.G2).surjective r
  obtain ⟨γ, rfl⟩ := (posEquiv Tag.G2).surjective c
  have hsh' : ρ.weight + 1 = γ.weight + m := by simpa [wtF] using hsh
  have hw : ∀ l : Label Tag.G2, l.weight = height l.latticeWeight :=
    Label.weight_eq_height_latticeWeight
  rcases geoY j ρ.latticeWeight (lw_mem_vecSetG2 ρ) γ.latticeWeight (lw_mem_vecSetG2 γ)
    (by rw [← hw, ← hw]; omega) with hg | ⟨hj, hbad⟩
  · exact low_pack A hsh' hne hg
  · have hjs : j = sG := Fin.ext hj
    subst hjs
    rcases hbad with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · -- ρ = (1,0), γ = (-1,0)
      obtain rfl : ρ = lr 1 0 := label_eq_of_lw hx (by rw [hx]; decide +kernel)
      obtain rfl : γ = lr (-1) 0 := label_eq_of_lw hy (by rw [hy]; decide +kernel)
      rcases comm_witness _ _ _ _ hne with ⟨x, hFx, hAx⟩ | ⟨x, hFx, hAx⟩
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : vG (-1) 0 = ξ.latticeWeight + Pi.single sG 1 := (Fsupp hFx).2
        obtain rfl : ξ = lr (-1) (-1) :=
          label_eq_of_lw (by rw [lw_sub_sG h2]; norm_num; rfl) (by rw [lw_sub_sG h2]; decide +kernel)
        exact altLeftL A lG _ (lr (-1) (-1)) (lr 0 (-1))
          (Fnz_root hU lG (β := vG 0 (-1)) (β' := vG (-1) (-1)) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_addL (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : ξ.latticeWeight = vG 1 0 + Pi.single sG 1 := (Fsupp hFx).2
        obtain rfl : ξ = lr 1 1 :=
          label_eq_of_lw (by rw [h2, vG_add_sG]; norm_num; rfl) (by rw [h2, vG_add_sG]; decide +kernel)
        exact altRightL A lG (lr 0 1) (lr 1 1) _
          (Fnz_root hU lG (β := vG 1 1) (β' := vG 0 1) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_subL (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
    · -- ρ = (1,0), γ = (-1,-1)
      obtain rfl : ρ = lr 1 0 := label_eq_of_lw hx (by rw [hx]; decide +kernel)
      obtain rfl : γ = lr (-1) (-1) := label_eq_of_lw hy (by rw [hy]; decide +kernel)
      rcases comm_witness _ _ _ _ hne with ⟨x, hFx, hAx⟩ | ⟨x, hFx, hAx⟩
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : vG (-1) (-1) = ξ.latticeWeight + Pi.single sG 1 := (Fsupp hFx).2
        obtain rfl : ξ = lr (-1) (-2) :=
          label_eq_of_lw (by rw [lw_sub_sG h2]; norm_num; rfl) (by rw [lw_sub_sG h2]; decide +kernel)
        exact altRightL A lG (Sum.inl lG) (lr 1 0) _
          (Fnz_top lG (β := vG 1 0) (mem_rootFinset.1 (by decide +kernel)) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_subL (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; simp [Label.weight]; omega) (by decide +kernel)
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : ξ.latticeWeight = vG 1 0 + Pi.single sG 1 := (Fsupp hFx).2
        obtain rfl : ξ = lr 1 1 :=
          label_eq_of_lw (by rw [h2, vG_add_sG]; norm_num; rfl) (by rw [h2, vG_add_sG]; decide +kernel)
        exact altRightL A lG (lr 0 1) (lr 1 1) _
          (Fnz_root hU lG (β := vG 1 1) (β' := vG 0 1) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_subL (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
    · -- ρ = (1,1), γ = (-1,0)
      obtain rfl : ρ = lr 1 1 := label_eq_of_lw hx (by rw [hx]; decide +kernel)
      obtain rfl : γ = lr (-1) 0 := label_eq_of_lw hy (by rw [hy]; decide +kernel)
      rcases comm_witness _ _ _ _ hne with ⟨x, hFx, hAx⟩ | ⟨x, hFx, hAx⟩
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : vG (-1) 0 = ξ.latticeWeight + Pi.single sG 1 := (Fsupp hFx).2
        obtain rfl : ξ = lr (-1) (-1) :=
          label_eq_of_lw (by rw [lw_sub_sG h2]; norm_num; rfl) (by rw [lw_sub_sG h2]; decide +kernel)
        exact altLeftL A lG _ (lr (-1) (-1)) (lr 0 (-1))
          (Fnz_root hU lG (β := vG 0 (-1)) (β' := vG (-1) (-1)) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_addL (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : ξ.latticeWeight = vG 1 1 + Pi.single sG 1 := (Fsupp hFx).2
        obtain rfl : ξ = lr 1 2 :=
          label_eq_of_lw (by rw [h2, vG_add_sG]; norm_num; rfl) (by rw [h2, vG_add_sG]; decide +kernel)
        exact altLeftL A lG (lr 1 2) (lr (-1) 0) (Sum.inl sG)
          (Fnz_h hU lG sG (by decide) (by decide +kernel) (β := vG (-1) 0)
            (mem_rootFinset.1 (by decide +kernel)) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_addL (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; simp [Label.weight]; omega) (by decide +kernel)

end LowAlt

section RaiseAlt
variable {K : Type} [Field K]

theorem raise_pack (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) {m : ℕ}
    {j : Fin Tag.G2.rank} {ρ γ : Label Tag.G2} (hsh : ρ.weight + m = γ.weight + 1)
    (hne : (Emat Tag.G2 K j * A - A * Emat Tag.G2 K j) (posEquiv Tag.G2 ρ) (posEquiv Tag.G2 γ) ≠ 0)
    (hg : GoodX j ρ.latticeWeight γ.latticeWeight) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + m = wtF Tag.G2 c' + 1 ∧
      (Emat Tag.G2 K j' * A - A * Emat Tag.G2 K j') r' c' ≠ 0 ∧
      GoodX j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight :=
  ⟨j, _, _, by simpa [wtF] using hsh, hne, by simpa using hg⟩

theorem negcomm (A E : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) (r c) :
    (E * A - A * E) r c ≠ 0 ↔ (A * E - E * A) r c ≠ 0 := by
  rw [← neg_sub, Matrix.neg_apply, neg_ne_zero]

theorem Efs {j : Fin Tag.G2.rank} (x y : Label Tag.G2)
    (h : Emat Tag.G2 K j (posEquiv _ x) (posEquiv _ y) ≠ 0) :
    y.latticeWeight = x.latticeWeight + -Pi.single j 1 := by
  rw [(Esupp h).2]; abel

theorem altLeftE (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) {m : ℕ}
    (j' : Fin Tag.G2.rank) (ρ ξ γ' : Label Tag.G2)
    (hF : Emat Tag.G2 K j' (posEquiv _ ξ) (posEquiv _ γ') ≠ 0) (hξ : ξ.latticeWeight ≠ 0)
    (hnone : ∀ y : Label Tag.G2, y.latticeWeight ≠ ρ.latticeWeight + -Pi.single j' 1)
    (hA : A (posEquiv _ ρ) (posEquiv _ ξ) ≠ 0) (hsh : ρ.weight + m = γ'.weight + 1)
    (hg : GoodX j' ρ.latticeWeight γ'.latticeWeight) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + m = wtF Tag.G2 c' + 1 ∧
      (Emat Tag.G2 K j' * A - A * Emat Tag.G2 K j') r' c' ≠ 0 ∧
      GoodX j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight :=
  raise_pack A hsh ((negcomm A _ _ _).2 (commF_left A _ Efs ρ ξ γ' hF hξ hnone hA)) hg

theorem altRightE (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K) {m : ℕ}
    (j' : Fin Tag.G2.rank) (ρ' ξ γ : Label Tag.G2)
    (hF : Emat Tag.G2 K j' (posEquiv _ ρ') (posEquiv _ ξ) ≠ 0) (hξ : ξ.latticeWeight ≠ 0)
    (hnone : ∀ y : Label Tag.G2, y.latticeWeight + -Pi.single j' 1 ≠ γ.latticeWeight)
    (hA : A (posEquiv _ ξ) (posEquiv _ γ) ≠ 0) (hsh : ρ'.weight + m = γ.weight + 1)
    (hg : GoodX j' ρ'.latticeWeight γ.latticeWeight) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + m = wtF Tag.G2 c' + 1 ∧
      (Emat Tag.G2 K j' * A - A * Emat Tag.G2 K j') r' c' ≠ 0 ∧
      GoodX j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight :=
  raise_pack A hsh ((negcomm A _ _ _).2 (commF_right A _ Efs ρ' ξ γ hF hξ hnone hA)) hg

theorem hnone_addLE {a b : ℤ} (hz : vG (a - 1) b ∉ vecSetG2) :
    ∀ y : Label Tag.G2, y.latticeWeight ≠ vG a b + -Pi.single lG 1 := by
  intro y h
  apply hnone_of hz y
  rw [h]; refine vec_ext ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.neg_apply, vG_lG, vG_sG, Pi.single_apply, sG_ne_lG, lG_ne_sG, if_true, if_false] <;> ring

theorem hnone_subLE {a b : ℤ} (hz : vG (a + 1) b ∉ vecSetG2) :
    ∀ y : Label Tag.G2, y.latticeWeight + -Pi.single lG 1 ≠ vG a b := by
  intro y h
  apply hnone_of hz y
  have h0 := congrFun h lG
  have h1 := congrFun h sG
  simp only [vG_lG, vG_sG, Pi.add_apply, Pi.neg_apply, Pi.single_apply, sG_ne_lG, lG_ne_sG, if_false, if_true] at h0 h1
  exact eq_vG (by omega) (by omega)

theorem lw_add_sG {ξ : Label Tag.G2} {a b : ℤ}
    (h : vG a b = ξ.latticeWeight + -Pi.single sG 1) : ξ.latticeWeight = vG a (b + 1) := by
  have h0 := congrFun h lG
  have h1 := congrFun h sG
  simp only [vG_lG, vG_sG, Pi.add_apply, Pi.neg_apply, Pi.single_apply, lG_ne_sG, sG_ne_lG, if_false, if_true] at h0 h1
  exact eq_vG (by omega) (by omega)

theorem raiseAlt (hU : UnitStr Tag.G2 K) (A : Matrix (Fin (nLab Tag.G2)) (Fin (nLab Tag.G2)) K)
    {m : ℕ} (hm : 2 ≤ m) (j : Fin Tag.G2.rank) (r c : Fin (nLab Tag.G2))
    (hsh : wtF Tag.G2 r + m = wtF Tag.G2 c + 1)
    (hne : (Emat Tag.G2 K j * A - A * Emat Tag.G2 K j) r c ≠ 0) :
    ∃ (j' : Fin Tag.G2.rank) (r' c' : Fin (nLab Tag.G2)), wtF Tag.G2 r' + m = wtF Tag.G2 c' + 1 ∧
      (Emat Tag.G2 K j' * A - A * Emat Tag.G2 K j') r' c' ≠ 0 ∧
      GoodX j' ((posEquiv Tag.G2).symm r').latticeWeight ((posEquiv Tag.G2).symm c').latticeWeight := by
  obtain ⟨ρ, rfl⟩ := (posEquiv Tag.G2).surjective r
  obtain ⟨γ, rfl⟩ := (posEquiv Tag.G2).surjective c
  have hsh' : ρ.weight + m = γ.weight + 1 := by simpa [wtF] using hsh
  have hw : ∀ l : Label Tag.G2, l.weight = height l.latticeWeight :=
    Label.weight_eq_height_latticeWeight
  rcases geoX j ρ.latticeWeight (lw_mem_vecSetG2 ρ) γ.latticeWeight (lw_mem_vecSetG2 γ)
    (by rw [← hw, ← hw]; omega) with hg | ⟨hj, hbad⟩
  · exact raise_pack A hsh' hne hg
  · have hjs : j = sG := Fin.ext hj
    subst hjs
    have hne' := (negcomm A _ _ _).1 hne
    rcases hbad with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · -- ρ = (-1,0), γ = (1,0)
      obtain rfl : ρ = lr (-1) 0 := label_eq_of_lw hx (by rw [hx]; decide +kernel)
      obtain rfl : γ = lr 1 0 := label_eq_of_lw hy (by rw [hy]; decide +kernel)
      rcases comm_witness _ _ _ _ hne' with ⟨x, hFx, hAx⟩ | ⟨x, hFx, hAx⟩
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : ξ.latticeWeight = vG 1 0 + Pi.single sG 1 := (Esupp hFx).2
        obtain rfl : ξ = lr 1 1 :=
          label_eq_of_lw (by rw [h2, vG_add_sG]; norm_num; rfl) (by rw [h2, vG_add_sG]; decide +kernel)
        exact altLeftE A lG _ (lr 1 1) (lr 0 1)
          (Enz_root hU lG (β := vG 0 1) (β' := vG 1 1) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_addLE (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : vG (-1) 0 = ξ.latticeWeight + Pi.single sG 1 := (Esupp hFx).2
        obtain rfl : ξ = lr (-1) (-1) :=
          label_eq_of_lw (by rw [lw_sub_sG h2]; norm_num; rfl) (by rw [lw_sub_sG h2]; decide +kernel)
        exact altRightE A lG (lr 0 (-1)) (lr (-1) (-1)) _
          (Enz_root hU lG (β := vG (-1) (-1)) (β' := vG 0 (-1)) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_subLE (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
    · -- ρ = (-1,0), γ = (1,1)
      obtain rfl : ρ = lr (-1) 0 := label_eq_of_lw hx (by rw [hx]; decide +kernel)
      obtain rfl : γ = lr 1 1 := label_eq_of_lw hy (by rw [hy]; decide +kernel)
      rcases comm_witness _ _ _ _ hne' with ⟨x, hFx, hAx⟩ | ⟨x, hFx, hAx⟩
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : ξ.latticeWeight = vG 1 1 + Pi.single sG 1 := (Esupp hFx).2
        obtain rfl : ξ = lr 1 2 :=
          label_eq_of_lw (by rw [h2, vG_add_sG]; norm_num; rfl) (by rw [h2, vG_add_sG]; decide +kernel)
        exact altRightE A lG (Sum.inl lG) (lr (-1) 0) _
          (Enz_bot lG (β := vG (-1) 0) (mem_rootFinset.1 (by decide +kernel)) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_subLE (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; simp [Label.weight]; omega) (by decide +kernel)
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : vG (-1) 0 = ξ.latticeWeight + Pi.single sG 1 := (Esupp hFx).2
        obtain rfl : ξ = lr (-1) (-1) :=
          label_eq_of_lw (by rw [lw_sub_sG h2]; norm_num; rfl) (by rw [lw_sub_sG h2]; decide +kernel)
        exact altRightE A lG (lr 0 (-1)) (lr (-1) (-1)) _
          (Enz_root hU lG (β := vG (-1) (-1)) (β' := vG 0 (-1)) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_subLE (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
    · -- ρ = (-1,-1), γ = (1,0)
      obtain rfl : ρ = lr (-1) (-1) := label_eq_of_lw hx (by rw [hx]; decide +kernel)
      obtain rfl : γ = lr 1 0 := label_eq_of_lw hy (by rw [hy]; decide +kernel)
      rcases comm_witness _ _ _ _ hne' with ⟨x, hFx, hAx⟩ | ⟨x, hFx, hAx⟩
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : ξ.latticeWeight = vG 1 0 + Pi.single sG 1 := (Esupp hFx).2
        obtain rfl : ξ = lr 1 1 :=
          label_eq_of_lw (by rw [h2, vG_add_sG]; norm_num; rfl) (by rw [h2, vG_add_sG]; decide +kernel)
        exact altLeftE A lG _ (lr 1 1) (lr 0 1)
          (Enz_root hU lG (β := vG 0 1) (β' := vG 1 1) (mem_rootFinset.1 (by decide +kernel))
            (mem_rootFinset.1 (by decide +kernel)) (by rw [vG_add_lG]; norm_num)
            (by decide +kernel) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_addLE (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; omega) (by decide +kernel)
      · obtain ⟨ξ, rfl⟩ := (posEquiv Tag.G2).surjective x
        have h2 : vG (-1) (-1) = ξ.latticeWeight + Pi.single sG 1 := (Esupp hFx).2
        obtain rfl : ξ = lr (-1) (-2) :=
          label_eq_of_lw (by rw [lw_sub_sG h2]; norm_num; rfl) (by rw [lw_sub_sG h2]; decide +kernel)
        exact altLeftE A lG (lr (-1) (-2)) (lr 1 0) (Sum.inl sG)
          (Enz_h hU lG sG (by decide) (by decide +kernel) (β := vG 1 0)
            (mem_rootFinset.1 (by decide +kernel)) (by decide +kernel))
          (by decide +kernel) (fun y => by rw [lw_lr]; exact hnone_addLE (by decide +kernel) y) hAx
          (by simp only [weight_lr] at hsh' ⊢; simp [Label.weight]; omega) (by decide +kernel)

end RaiseAlt

end CFSG.LeanEval.Ore.Chev
