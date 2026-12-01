module

public import LeanEval.Ore.Sporadic.B3B.H5Psi
public import LeanEval.Ore.Sporadic.B3B.NineGlue

/-!
# H5a: `C_G(t) = C'` and `Ψ̄ : C → Mod` (counting)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

variable {G : Type*} [Group G] (D : ConjData G)

namespace ConjData

/-- the elements of `G` acting on `φ(Heis)` through `Mod` -/
@[expose] def Act : Subgroup G where
  carrier := {c | ∃ X, D.Acts c X}
  one_mem' := ⟨1, D.acts_one⟩
  mul_mem' := by rintro a b ⟨X, hX⟩ ⟨Y, hY⟩; exact ⟨X * Y, hX.mul hY⟩
  inv_mem' := by rintro a ⟨X, hX⟩; exact ⟨X⁻¹, hX.inv⟩

theorem Acts.fix_cen {D : ConjData G} {c : G} {X : Mod} (h : D.Acts c X) : c * D.t * c⁻¹ = D.t := by
  have h1 := h (Heis.cen 1)
  have hι : iota X (Heis.cen 1) = Heis.cen 1 := by
    refine Heis.ext ?_ ?_ <;> simp [iota_apply, Heis.cen, act_zero, Om_zero_right]
  rw [hι, D.ht] at h1
  exact h1

theorem Act_le_centralizer : D.Act ≤ Subgroup.centralizer ({D.t} : Set G) := by
  intro c hc
  obtain ⟨X, hX⟩ := hc
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh; subst hh
  have := hX.fix_cen
  rw [mul_inv_eq_iff_eq_mul] at this
  exact this.symm

/-- the map `Ψ̄` -/
@[expose] noncomputable def Psi : D.Act →* Mod :=
  MonoidHom.mk' (fun c => Classical.choose c.2) (by
    intro a b
    exact (ConjData.Acts.unique (Classical.choose_spec (a * b).2)
      (ConjData.Acts.mul (Classical.choose_spec a.2) (Classical.choose_spec b.2))))

theorem Psi_acts (c : D.Act) : D.Acts c (D.Psi c) := Classical.choose_spec c.2

theorem Psi_eq {c : D.Act} {X : Mod} (h : D.Acts c X) : D.Psi c = X := ConjData.Acts.unique (D.Psi_acts c) h

theorem exists_acts_V (v : V) : ∃ c, D.Acts c ⟨v, 1⟩ :=
  ⟨D.φ ⟨v, 0⟩, D.acts_phi ⟨v, 0⟩⟩

theorem exists_acts_gen (i : Fin 2) : ∃ c, D.Acts c ⟨0, genS i⟩ := by
  obtain ⟨c, hc⟩ := D.exists_acts_V (-(D.v i))
  refine ⟨c * D.n i, ?_⟩
  have := ConjData.Acts.mul hc (D.acts_n i)
  convert this using 1
  apply Mod.ext'
  · simp [Mod.mul_def, act_one]
  · simp [Mod.mul_def]

theorem exists_acts_all (X : Mod) : ∃ c, D.Acts c X := by
  have hS : ∀ A : S, ∃ c, D.Acts c ⟨0, A⟩ := by
    let T : Subgroup S :=
      { carrier := {A | ∃ c, D.Acts c ⟨0, A⟩}
        one_mem' := ⟨1, by convert D.acts_one using 1⟩
        mul_mem' := by
          rintro a b ⟨c, hc⟩ ⟨d, hd⟩
          refine ⟨c * d, ?_⟩
          have := hc.mul hd
          convert this using 1
          apply Mod.ext' <;> simp [Mod.mul_def, act_zero]
        inv_mem' := by
          rintro a ⟨c, hc⟩
          refine ⟨c⁻¹, ?_⟩
          have := hc.inv
          convert this using 1
          apply Mod.ext' <;> simp [Mod.inv_def, act_zero] }
    have hTop : T = ⊤ := by
      rw [eq_top_iff, ← gensS_top, Subgroup.closure_le]
      intro A hA
      rcases hA with rfl | rfl
      · exact D.exists_acts_gen 0
      · exact D.exists_acts_gen 1
    intro A
    have : A ∈ T := by rw [hTop]; trivial
    exact this
  obtain ⟨c, hc⟩ := D.exists_acts_V X.u
  obtain ⟨d, hd⟩ := hS X.A
  refine ⟨c * d, ?_⟩
  have := hc.mul hd
  convert this using 1
  apply Mod.ext' <;> simp [Mod.mul_def, act_zero]

theorem Psi_surjective : Function.Surjective D.Psi := by
  intro X
  obtain ⟨c, hc⟩ := D.exists_acts_all X
  exact ⟨⟨c, X, hc⟩, D.Psi_eq hc⟩

end ConjData

end CFSG.LeanEval.Ore.B3B
