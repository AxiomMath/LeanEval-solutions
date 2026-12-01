module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Jordan
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs

/-!
# T1: large quasisimple groups are highly quasirandom (from Jordan's theorem)

If `ρ : S → GL_d(ℂ)` is nontrivial, Jordan gives `A ⊴ ρ(S)` abelian of index `≤ J(d)`;
`H = ρ⁻¹(A) ⊴ S` has index `≤ J(d)`.  In a quasisimple group a normal subgroup is central or
everything (`HZ/Z ⊴ S/Z` simple; if `HZ = S` then `S/H` is abelian, so `H = S` as `S` is
perfect).  `H = S` makes `ρ(S)` abelian, hence trivial (`S` perfect); `H ≤ Z(S)` forces
`|S/Z(S)| ≤ J(d)`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Quasirandom`.

Reference: Jordan's theorem (see `Jordan.lean`); Nikolov–Segal (arXiv:1102.3037) §4.1.1 (quasirandom groups, after Gowers).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open scoped commutatorElement

variable {S : Type u} [Group S]

/-- In a quasisimple group, a normal subgroup is central or everything. -/
theorem normal_le_center_or_eq_top (hS : IsQuasisimple S) (H : Subgroup S)
    [H.Normal] : H ≤ Subgroup.center S ∨ H = ⊤ := by
  haveI := hS.2
  have hn : (H.map (QuotientGroup.mk' (Subgroup.center S))).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  rcases hn.eq_bot_or_eq_top with h | h
  · left
    intro x hx
    have : (QuotientGroup.mk' (Subgroup.center S)) x ∈ H.map (QuotientGroup.mk' _) :=
      ⟨x, hx, rfl⟩
    rw [h] at this
    simpa using this
  · right
    rw [eq_top_iff, ← hS.1, commutator_def, Subgroup.commutator_def, Subgroup.closure_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    have hsurj : ∀ z : S, ∃ h ∈ H, ∃ c ∈ Subgroup.center S, z = h * c := by
      intro z
      have : (QuotientGroup.mk' (Subgroup.center S)) z ∈ H.map (QuotientGroup.mk' _) := by
        rw [h]; trivial
      obtain ⟨h, hh, e⟩ := this
      refine ⟨h, hh, h⁻¹ * z, ?_, by simp⟩
      have : (h⁻¹ * z : S) ∈ (QuotientGroup.mk' (Subgroup.center S)).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, e]; exact inv_mul_cancel _
      rwa [QuotientGroup.ker_mk'] at this
    obtain ⟨h1, hh1, c1, hc1, rfl⟩ := hsurj x
    obtain ⟨h2, hh2, c2, hc2, rfl⟩ := hsurj y
    have hc : ∀ (c : S), c ∈ Subgroup.center S → ∀ g : S, c * g = g * c :=
      fun c hc g => ((Subgroup.mem_center_iff.1 hc) g).symm
    have key : ⁅h1 * c1, h2 * c2⁆ = ⁅h1, h2⁆ := by
      have e1 : h1 * c1 * (h2 * c2) = h1 * h2 * (c1 * c2) := by
        calc h1 * c1 * (h2 * c2) = h1 * (c1 * h2) * c2 := by group
          _ = h1 * (h2 * c1) * c2 := by rw [hc c1 hc1 h2]
          _ = h1 * h2 * (c1 * c2) := by group
      have e2 : h2 * c2 * (h1 * c1) = h2 * h1 * (c1 * c2) := by
        calc h2 * c2 * (h1 * c1) = h2 * (c2 * h1) * c1 := by group
          _ = h2 * (h1 * c2) * c1 := by rw [hc c2 hc2 h1]
          _ = h2 * h1 * (c2 * c1) := by group
          _ = h2 * h1 * (c1 * c2) := by rw [hc c2 hc2 c1]
      have : ⁅h1 * c1, h2 * c2⁆ = (h1 * c1 * (h2 * c2)) * (h2 * c2 * (h1 * c1))⁻¹ := by
        simp [commutatorElement_def, mul_assoc]
      rw [this, e1, e2]
      simp [commutatorElement_def, mul_assoc]
    rw [key]
    have : ⁅h1, h2⁆ = h1 * (h2 * h1⁻¹ * h2⁻¹) := by simp [commutatorElement_def, mul_assoc]
    rw [this]
    exact H.mul_mem hh1 (Subgroup.Normal.conj_mem inferInstance _ (H.inv_mem hh1) _ |> fun h => by
      simpa [mul_assoc] using h)


/-- Finite quasisimple groups with `|S/Z(S)| > N(m)` are `m`-quasirandom. -/
theorem exists_isQuasirandom_of_card_quot_center (m : ℕ) : ∃ N : ℕ,
    ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      N < Nat.card (S ⧸ Subgroup.center S) → IsQuasirandom S m := by
  choose J hJ0 hJ using exists_abelian_normal_index_le_of_finite_GL
  refine ⟨(Finset.range m).sup J, fun S _ _ hS hN d hd ρ => ?_⟩
  have hJN : J d ≤ (Finset.range m).sup J := Finset.le_sup (f := J) (Finset.mem_range.2 hd)
  haveI : Finite ρ.range := Finite.of_surjective _ ρ.rangeRestrict_surjective
  obtain ⟨A, hAn, hAc, hAi⟩ := hJ d ρ.range inferInstance
  set H : Subgroup S := A.comap ρ.rangeRestrict with hH
  haveI : H.Normal := hAn.comap _
  have hidx : H.index ≤ J d := by
    rw [hH, Subgroup.index_comap_of_surjective _ ρ.rangeRestrict_surjective]; exact hAi
  rcases normal_le_center_or_eq_top hS H with h | h
  · exfalso
    have hdvd := Subgroup.index_dvd_of_le h
    have hpos : H.index ≠ 0 := Subgroup.finiteIndex_of_finite.index_ne_zero
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd
    have hc : (Subgroup.center S).index = Nat.card (S ⧸ Subgroup.center S) := rfl
    omega
  · have hall : ∀ x : S, ρ.rangeRestrict x ∈ A := fun x => by
      have : x ∈ H := h ▸ Subgroup.mem_top x
      exact this
    have hker : commutator S ≤ ρ.ker := by
      rw [commutator_def, Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      have := hAc.is_comm.comm ⟨_, hall x⟩ ⟨_, hall y⟩
      have h3 : ρ x * ρ y = ρ y * ρ x := congrArg (fun a : A => ((a : ρ.range) : GL (Fin d) ℂ)) this
      simp [MonoidHom.mem_ker, commutatorElement_def, h3]
    rw [hS.1] at hker
    exact MonoidHom.ext fun x => by simpa using hker (Subgroup.mem_top x)

end NikolovSegal.KeyThm.T1
