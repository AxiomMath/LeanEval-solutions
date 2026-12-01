module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.FpfElts

/-!
# F4(3): fpf of the sources, and the assembly `f4_three_of_core`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit

/-! ### (2) fixed-point-freeness -/

theorem srcL_0 : srcL 0 = (litA, litB0) := by decide +kernel
theorem srcL_1 : srcL 1 = (litA, litB1) := by decide +kernel
theorem srcL_2 : srcL 2 = (litA, litB0) := by decide +kernel
theorem srcL_3 : srcL 3 = (litA, litB2) := by decide +kernel


/-- fpf on `U⁻` for the source, and on `U` for both partners. -/
@[expose] def FpfOK (π : LGrp →* ModGL Tag.F4 F3) (c : LGrp) : Prop :=
  (∀ y ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1), π c * y = y * π c → y = 1) ∧
  ∀ opt : Bool, ∀ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
    π (partner opt c) * y = y * π (partner opt c) → y = 1

/-- Every source is fpf on `U⁻`; both partners are fpf on `U`. -/
theorem fpf_srcF4a {π : LGrp →* ModGL Tag.F4 F3}
    (hN : NormG1 (π.comp incG1)) (hz : π zL = torusElt Tag.F4 F3 2 (-1))
    (hL : ∀ c, π c ∈ parabolicLevi Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1)) :
    ∀ c ∈ srcF4a, FpfOK π c := by
  intro c hc
  simp only [srcF4a, List.mem_map, List.mem_range] at hc
  obtain ⟨s, hs, rfl⟩ := hc
  interval_cases s
  · rw [srcL_0]; exact fpf_lit hN hz hL _ (Or.inl rfl)
  · rw [srcL_1]; exact fpf_lit hN hz hL _ (Or.inr (Or.inl rfl))
  · rw [srcL_2]; exact fpf_lit hN hz hL _ (Or.inl rfl)
  · rw [srcL_3]; exact fpf_lit hN hz hL _ (Or.inr (Or.inr rfl))

/-! ### (5) assembly from the core form of the bit lemma -/

/-- `hcore` is the output of the F4 sq-bit lemma at α3 (309b7409), pushed through the Levi split:
every non-central `g` has a conjugate `x * π (incG1 A) * y` with `x ∈ U⁻`-radical, `y ∈ U`-radical. -/
theorem f4_three_of_core {π : LGrp →* ModGL Tag.F4 F3}
    (hπ : TwoHomSpec nodeF4A2 nodeF4A1 (π.comp incG1)) (hN : NormG1 (π.comp incG1))
    (hz : π zL = torusElt Tag.F4 F3 2 (-1))
    (hπL : ∀ c, π c ∈ parabolicLevi Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1))
    (hcore : ∀ g : adjointGroup Tag.F4 F3, g ∉ Subgroup.center (adjointGroup Tag.F4 F3) →
      ∃ k : adjointGroup Tag.F4 F3, ∃ x ∈ oppRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      ∃ A, ∃ y ∈ parabolicRadical Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
        ((k * g * k⁻¹ : adjointGroup Tag.F4 F3) : ModGL Tag.F4 F3) = x * π (incG1 A) * y) :
    ∀ g : adjointGroup Tag.F4 F3, g ∉ Subgroup.center (adjointGroup Tag.F4 F3) →
      g ∈ commutatorSet (adjointGroup Tag.F4 F3) := by
  intro g hg
  obtain ⟨k, x, hx, A, y, hy, hkg⟩ := hcore g hg
  refine ExcResidue.rg_mem_commutatorSet_var (pathSet nodeF4A2 ∪ pathSet nodeF4A1) π hπL
    (fun h => ∃ A, incG1 A = h) ?_ g ⟨k, x, hx, incG1 A, ⟨A, rfl⟩, y, hy, hkg⟩
  rintro _ ⟨A, rfl⟩
  obtain ⟨c, hc, opt, P, Q, hPQ⟩ := cover_F4a A
  obtain ⟨hfO, hfR⟩ := fpf_srcF4a hN hz hπL c hc
  have hex : ∃ ω : adjointGroup Tag.F4 F3,
      (ω : ModGL Tag.F4 F3) * (π c)⁻¹ * (ω : ModGL Tag.F4 F3)⁻¹ = π (partner opt c) := by
    cases opt
    · exact ⟨1, by simp [partner]⟩
    · -- option `true` (isolated; deleted if the cover table has no such entries)
      obtain ⟨ω, hω⟩ := real_F4a hπ hN hz
      refine ⟨ω, ?_⟩
      have := hω c⁻¹
      simpa [partner] using this
  obtain ⟨ω, hω⟩ := hex
  exact ⟨c, partner opt c, P, Q, ω, hfO, hfR opt, hω, hPQ⟩


end CFSG.LeanEval.Ore.ExcResidue.F4Three
