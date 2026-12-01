module

public import LeanEval.FiveTransitive.HeisRad2

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

attribute [local instance] commutatorElement

namespace HR

variable {K F I : Type} [Group K] [Field F] [DecidableEq I] (D : HR K F I)

theorem par_inj {a b : I} (h : D.par a = D.par b) : a = b := by
  have := congrArg D.par h
  rwa [D.hpar, D.hpar] at this

theorem par_eq_par_iff {a b : I} : D.par a = D.par b ↔ a = b :=
  ⟨D.par_inj, fun h => h ▸ rfl⟩

theorem ε_par (i : I) : D.ε (D.par i) = - D.ε i := by
  have h1 := D.hcomm i (D.par i) 1 1
  have h2 := D.hcomm (D.par i) i 1 1
  rw [if_pos rfl] at h1
  rw [if_pos (D.hpar i).symm] at h2
  have h3 : ⁅D.X i 1, D.X (D.par i) 1⁆⁻¹ = ⁅D.X (D.par i) 1, D.X i 1⁆ := commutatorElement_inv _ _
  change ⁅D.X i 1, D.X (D.par i) 1⁆ = _ at h1
  change ⁅D.X (D.par i) 1, D.X i 1⁆ = _ at h2
  rw [h1, h2] at h3
  have h4 : D.Zc (D.ε i * 1 * 1) * D.Zc (D.ε (D.par i) * 1 * 1) = D.Zc 0 := by
    rw [D.Zc_zero]
    change D.z _ * D.z _ = 1
    rw [← h3]; exact mul_inv_cancel _
  rw [← D.Zc_add] at h4
  have := D.Zc_inj h4
  simp only [mul_one] at this
  linear_combination this

variable [Fintype I]

/-- The form `B(v,w) = ∑ v k * w (par k) / ε k`. -/
noncomputable def B (v w : I → F) : F := ∑ k, v k * w (D.par k) / D.ε k

theorem B_add_right (v w w' : I → F) : D.B v (w + w') = D.B v w + D.B v w' := by
  simp only [B, Pi.add_apply, mul_add, add_div, Finset.sum_add_distrib]

theorem B_neg_right (v w : I → F) : D.B v (-w) = - D.B v w := by
  simp only [B, Pi.neg_apply, mul_neg, neg_div, Finset.sum_neg_distrib]

theorem B_zero_right (v : I → F) : D.B v 0 = 0 := by simp [B]

theorem B_add_left (v v' w : I → F) : D.B (v + v') w = D.B v w + D.B v' w := by
  simp only [B, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]

theorem B_zero_left (w : I → F) : D.B 0 w = 0 := by simp [B]

theorem B_single (v : I → F) (i : I) (u : F) :
    D.B v (Pi.single (D.par i) u) = v i * u / D.ε i := by
  unfold B
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Pi.single_apply, if_neg (fun h => hk (D.par_inj h))]; simp
  · simp

theorem B_antisymm (v w : I → F) : D.B w v = - D.B v w := by
  unfold B
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (⟨D.par, D.par, D.hpar, D.hpar⟩ : I ≃ I) _ _ ?_
  intro k
  have := D.hε k
  have h2 := D.hε (D.par k)
  show _ = -(v (D.par k) * w (D.par (D.par k)) / D.ε (D.par k))
  rw [D.hpar, D.ε_par]
  field_simp

theorem comm_formula {e e' : K} (he : e ∈ D.E) (he' : e' ∈ D.E) :
    ⁅e, e'⁆ = D.Zc (D.B (D.f e) (D.f e')) := by
  refine Subgroup.closure_induction (p := fun e' _ => ⁅e, e'⁆ = D.Zc (D.B (D.f e) (D.f e')))
    ?_ ?_ ?_ ?_ he'
  · intro s hs
    rcases hs with ⟨d, rfl⟩ | hs
    · change ⁅e, D.Zc (Multiplicative.toAdd d)⁆ = D.Zc (D.B (D.f e) (D.f (D.Zc (Multiplicative.toAdd d))))
      have : D.f (D.Zc (Multiplicative.toAdd d)) = 0 := funext (D.f_Zc _)
      rw [this, D.B_zero_right, D.Zc_zero]
      exact comm_eq_one (D.central e he _ (D.Zc_mem_Z _))
    · obtain ⟨j, a, rfl⟩ := Set.mem_iUnion.1 hs |>.imp fun i h => h
      change ⁅e, D.X j (Multiplicative.toAdd a)⁆ = D.Zc (D.B (D.f e) (D.f (D.X j (Multiplicative.toAdd a))))
      rw [D.lin he]
      congr 1
      have : D.f (D.X j (Multiplicative.toAdd a)) = Pi.single (D.par j) (D.ε j * Multiplicative.toAdd a) := by
        funext m
        rw [D.f_X, Pi.single_apply]
      rw [this, D.B_single]
      have := D.hε j
      field_simp
  · have : D.f 1 = 0 := funext (D.f_one)
    rw [this, D.B_zero_right, D.Zc_zero]; simp
  · intro a b ha hb iha ihb
    have : D.f (a * b) = D.f a + D.f b := funext (D.f_mul ha hb)
    rw [D.comm_mul_right he ha hb, iha, ihb, this, D.B_add_right, D.Zc_add]
  · intro a ha iha
    have : D.f a⁻¹ = - D.f a := funext (D.f_inv ha)
    rw [D.comm_inv_right he ha, iha, this, D.B_neg_right, eq_comm, eq_inv_iff_mul_eq_one,
      ← D.Zc_add, neg_add_cancel, D.Zc_zero]

end HR

end CFSG.Applications.LeanEval.FiveTransitive
