module

public import LeanEval.NikolovSegal.Inputs.T1APR.Defs

/-!
# Quasirandomness via subgroups, images and isomorphisms
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open NikolovSegal.KeyThm

/-- If `f : H →* G` has image whose normal closure is all of `G` and `H` is `m`-quasirandom, then
`G` is `m`-quasirandom. -/
theorem IsQuasirandom.of_normalClosure {H G : Type*} [Group H] [Group G] {m : ℕ}
    (hH : IsQuasirandom H m) (f : H →* G)
    (hf : Subgroup.normalClosure (Set.range f) = ⊤) : IsQuasirandom G m := by
  intro n hn ρ
  have h1 : ρ.comp f = 1 := hH n hn _
  have hle : Subgroup.normalClosure (Set.range f) ≤ ρ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨h, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    exact congrArg (fun φ : H →* GL (Fin n) ℂ => φ h) h1
  rw [hf] at hle
  exact MonoidHom.ext fun g => MonoidHom.mem_ker.1 (hle (Subgroup.mem_top g))

/-- In a quasisimple group the normal closure of a non-central subgroup is everything. -/
theorem normalClosure_range_eq_top_of_quasisimple {H S : Type*} [Group H] [Group S]
    (hS : IsQuasisimple S) (f : H →* S)
    (hf : ¬ (f.range ≤ Subgroup.center S)) : Subgroup.normalClosure (Set.range f) = ⊤ := by
  set N := Subgroup.normalClosure (Set.range f) with hN
  haveI : N.Normal := Subgroup.normalClosure_normal
  have hsub : (f.range : Set S) ⊆ N := fun x hx => Subgroup.subset_normalClosure (by simpa using hx)
  have hrange : f.range ≤ N := hsub
  haveI := hS.2
  haveI : (N.map (QuotientGroup.mk' (Subgroup.center S))).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  have hmap := IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (N.map (QuotientGroup.mk' (Subgroup.center S)))
  rcases hmap with h | h
  · exfalso
    apply hf
    refine hrange.trans fun x hx => ?_
    have : (QuotientGroup.mk' (Subgroup.center S)) x ∈ (⊥ : Subgroup (S ⧸ Subgroup.center S)) := by
      rw [← h]; exact Subgroup.mem_map_of_mem _ hx
    simpa [QuotientGroup.eq_one_iff] using this
  · have hdec : ∀ g : S, ∃ n ∈ N, ∃ z ∈ Subgroup.center S, g = n * z := by
      intro g
      have : (QuotientGroup.mk' (Subgroup.center S)) g ∈ N.map (QuotientGroup.mk' (Subgroup.center S)) := by
        rw [h]; trivial
      obtain ⟨n, hn, hng⟩ := this
      refine ⟨n, hn, n⁻¹ * g, ?_, by simp⟩
      rw [← QuotientGroup.eq_one_iff]
      have : (n : S ⧸ Subgroup.center S) = g := hng
      simp [this]
    have hcomm : commutator S ≤ N := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨g, h', rfl⟩
      obtain ⟨n, hn, z, hz, rfl⟩ := hdec g
      have hz' := Subgroup.mem_center_iff.1 hz
      have : (n * z) * h' * (n * z)⁻¹ * h'⁻¹ = n * (h' * n⁻¹ * h'⁻¹) := by
        have : z * h' * z⁻¹ = h' := by rw [← hz' h']; group
        calc n * z * h' * (n * z)⁻¹ * h'⁻¹ = n * (z * h' * z⁻¹) * n⁻¹ * h'⁻¹ := by group
          _ = _ := by rw [this]; group
      rw [SetLike.mem_coe, commutatorElement_def, this]
      exact N.mul_mem hn (by simpa using (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hn) h'))
    rw [eq_top_iff, ← hS.1]
    exact hcomm

/-- A quasisimple group is `m`-quasirandom as soon as some homomorphism from an `m`-quasirandom
group has non-central image. -/
theorem IsQuasirandom.of_quasisimple {H S : Type*} [Group H] [Group S] {m : ℕ}
    (hS : IsQuasisimple S) (hH : IsQuasirandom H m) (f : H →* S)
    (hf : ¬ (f.range ≤ Subgroup.center S)) : IsQuasirandom S m :=
  IsQuasirandom.of_normalClosure hH f (normalClosure_range_eq_top_of_quasisimple hS f hf)

/-- Monotonicity in `m`. -/
theorem IsQuasirandom.mono {G : Type*} [Group G] {m m' : ℕ} (h : IsQuasirandom G m)
    (hm : m' ≤ m) : IsQuasirandom G m' :=
  fun n hn => h n (lt_of_lt_of_le hn hm)

/-- Transport along an isomorphism. -/
theorem IsQuasirandom.of_mulEquiv {G H : Type*} [Group G] [Group H] {m : ℕ}
    (h : IsQuasirandom G m) (e : G ≃* H) : IsQuasirandom H m := by
  refine IsQuasirandom.of_normalClosure h e.toMonoidHom ?_
  rw [eq_top_iff]
  intro x _
  exact Subgroup.subset_normalClosure ⟨e.symm x, by simp⟩

end NikolovSegal.KeyThm.T1
