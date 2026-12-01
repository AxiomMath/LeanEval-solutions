module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsA3
public import CFSG.ClassicalInvolution.Q3.Q3ExcCenterE6

/-!
# ²E₆ `GaussCore` fields, part B2: the torus (`tor_comm`, `hge_decomp`, torus elements are `torusHom u`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace B

/-- every element of `Tor` is a diagonal torus element of the ambient `E₆` group -/
theorem tor_form {T : fixedGroup k θ} (hT : T ∈ Tor hθ) :
    ∃ u : Fin (Tag.rank .E6) → kˣ, torusHom k u = (T : e6Data_valid.minGroup k) := by
  have h := A.tor_le_hHat hθ hT
  refine Subgroup.iSup_induction _ (C := fun T : fixedGroup k θ =>
    ∃ u : Fin (Tag.rank .E6) → kˣ, torusHom k u = (T : e6Data_valid.minGroup k)) h
    (fun l x hx => ?_) ⟨1, by simp⟩ ?_
  · rw [hHat, Subgroup.mem_subgroupOf] at hx
    obtain ⟨u, -, hu⟩ := exists_torusHom_of_mem_hHatE θ hθ hx
    exact ⟨u, hu⟩
  · rintro x y ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u * u', by rw [map_mul, hu, hu']; rfl⟩

theorem tor_comm {a b : fixedGroup k θ} (ha : a ∈ Tor hθ) (hb : b ∈ Tor hθ) : a * b = b * a := by
  obtain ⟨u, hu⟩ := tor_form hθ ha
  obtain ⟨u', hu'⟩ := tor_form hθ hb
  refine Subtype.ext ?_
  change (a : e6Data_valid.minGroup k) * b = b * a
  rw [← hu, ← hu', ← map_mul, ← map_mul, mul_comm]

theorem hge_decomp (j : Fin (Tag.rank .F4)) {t : fixedGroup k θ} (ht : t ∈ Hge hθ j.val) :
    ∃ s : (Apar θ j)ˣ, ∃ T1 ∈ Hge hθ (j.val + 1), t = tt hθ j s * T1 := by
  have hH : Hge hθ (j.val + 1) ≤ Tor hθ := hge_le_tor hθ _
  have hc : ∀ (s : (Apar θ j)ˣ) {T : fixedGroup k θ}, T ∈ Tor hθ → tt hθ j s * T = T * tt hθ j s :=
    fun s T hT => tor_comm hθ (tt_mem_tor hθ j s) hT
  let S : Subgroup (fixedGroup k θ) :=
    { carrier := {t | ∃ s : (Apar θ j)ˣ, ∃ T1 ∈ Hge hθ (j.val + 1), t = tt hθ j s * T1}
      one_mem' := ⟨1, 1, Subgroup.one_mem _, by simp [tt_one]⟩
      mul_mem' := by
        rintro _ _ ⟨s, T, hT, rfl⟩ ⟨s', T', hT', rfl⟩
        refine ⟨s * s', T * T', Subgroup.mul_mem _ hT hT', ?_⟩
        rw [tt_mul]
        calc tt hθ j s * T * (tt hθ j s' * T') = tt hθ j s * (T * tt hθ j s') * T' := by group
          _ = tt hθ j s * (tt hθ j s' * T) * T' := by rw [← hc s' (hH hT)]
          _ = _ := by group
      inv_mem' := by
        rintro _ ⟨s, T, hT, rfl⟩
        refine ⟨s⁻¹, T⁻¹, Subgroup.inv_mem _ hT, ?_⟩
        have h1 : tt hθ j s⁻¹ = (tt hθ j s)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← tt_mul, inv_mul_cancel, tt_one]
        rw [h1, mul_inv_rev]
        exact (Commute.inv_inv (hc s (hH hT))).eq.symm }
  have key : Hge hθ j.val ≤ S := by
    refine iSup₂_le fun l hl => (Subgroup.closure_le _).2 ?_
    rintro _ ⟨u, rfl⟩
    rcases hl.eq_or_lt with h | h
    · have : l = j := Fin.ext h.symm
      subst this
      exact ⟨u, 1, Subgroup.one_mem _, by simp⟩
    · refine ⟨1, tt hθ l u, ?_, by simp [tt_one]⟩
      refine le_iSup₂_of_le (f := fun (l : Fin (Tag.rank .F4)) (_ : j.val + 1 ≤ l.val) =>
        Subgroup.closure (Set.range (tt hθ l))) l h le_rfl
        (Subgroup.subset_closure (Set.mem_range_self u))
  exact key ht

end B

end CFSG.LeanEval.Ore.TwistedE6Core
