module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Data
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.TwoHom
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Core
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Cover5Neg
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Cover3Both
public import LeanEval.Ore.Lie.ExcResidue.RGGen
public import LeanEval.Ore.Lie.ExcResidue.BitStep
public import LeanEval.Ore.Lie.ExcResidue.Q2Par
public import LeanEval.Ore.Lie.ExcResidue.RealityTwo
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.LeviTwo

/-!
# q2bit: skeleton for E6(2) and F4(2)

Pieces (historical task breakdown; all proved):
* `exists_twoHom_*`   (1) product Levi hom `SL_{m+1}(2) × SL_2(2) →* ModGL` from `path_hom_ct`.
* `S*`, `fpf_*`       (3) the element `f`, fixed-point-freeness on both radicals.
* `real_*`            (3) inverter `ω ∈ adjointGroup` (WeylFlip, char 2).
* `cov_*`             (4) cover with the "even" restriction on the `A₁` component.
* `core_*`            (5) bridge: bit lemma output `bigCellMat cm 1 cp` ⇒ Levi core `π A` with `A` even.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.TauCetiBridge.BigCell CFSG.LeanEval.Ore.Chev

/-! ### (1) product Levi homs -/

theorem pathRootsOK_E6A1 : PathRootsOK Tag.E6 nodeE6A1 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_E6A4 : PathRootsOK Tag.E6 nodeE6A4 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4A1 : PathRootsOK Tag.F4 nodeF4A1 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem pathRootsOK_F4A2 : PathRootsOK Tag.F4 nodeF4A2 := by
  apply pathRootsOK_of_check
  decide +kernel

theorem commConstBound_E6 : RootOps.commConstBound Tag.E6 = 1 := by decide

theorem exists_twoHom_E6 : ∃ π : SL 5 × SL 2 →* ModGL Tag.E6 F2, TwoHomSpec nodeE6A4 nodeE6A1 π := by
  obtain ⟨ε₁, π₁, h₁⟩ := path_hom_ct (K := F2) isPath_E6A4 pathRootsOK_E6A4 (Or.inr commConstBound_E6)
  obtain ⟨ε₂, π₂, h₂⟩ := path_hom_ct (K := F2) isPath_E6A1 pathRootsOK_E6A1 (Or.inl (by decide))
  exact exists_twoHom (by decide) (by decide) isPath_E6A4 isPath_E6A1 orth_E6A.1 orth_E6A.2
    pathRoots2OK_E6A h₁ h₂

theorem exists_twoHom_F4 : ∃ π : SL 3 × SL 2 →* ModGL Tag.F4 F2, TwoHomSpec nodeF4A2 nodeF4A1 π := by
  obtain ⟨ε₁, π₁, h₁⟩ := path_hom_ct (K := F2) isPath_F4A2 pathRootsOK_F4A2 (Or.inl (by decide))
  obtain ⟨ε₂, π₂, h₂⟩ := path_hom_ct (K := F2) isPath_F4A1 pathRootsOK_F4A1 (Or.inl (by decide))
  exact exists_twoHom (by decide) (by decide) isPath_F4A2 isPath_F4A1 orth_F4A.1 orth_F4A.2
    pathRoots2OK_F4A h₁ h₂

theorem twoHom_levi_E6 {π : SL 5 × SL 2 →* ModGL Tag.E6 F2} (h : TwoHomSpec nodeE6A4 nodeE6A1 π)
    (A : SL 5 × SL 2) : π A ∈ parabolicLevi Tag.E6 F2 (pathSet nodeE6A4 ∪ pathSet nodeE6A1) :=
  twoHom_levi isPath_E6A4 isPath_E6A1 h A

theorem twoHom_levi_F4 {π : SL 3 × SL 2 →* ModGL Tag.F4 F2} (h : TwoHomSpec nodeF4A2 nodeF4A1 π)
    (A : SL 3 × SL 2) : π A ∈ parabolicLevi Tag.F4 F2 (pathSet nodeF4A2 ∪ pathSet nodeF4A1) :=
  twoHom_levi isPath_F4A2 isPath_F4A1 h A

/-! ### (3) the element `f` -/

/-- `x³+x+1` companion (order 7). -/
@[expose] def c7 : SL 3 := ⟨!![0, 1, 0; 0, 0, 1; 1, 1, 0], by decide⟩
/-- order 21 in `SL₅(2)`: `c3 ⊕ c7`. -/
@[expose] def c21 : SL 5 :=
  ⟨!![0, 1, 0, 0, 0; 1, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 1, 1, 0], by decide +kernel⟩

@[expose] def SE6 : SL 5 × SL 2 := (c21, c3)
@[expose] def SF4 : SL 3 × SL 2 := (c7, c3)

/-! ### (4) covers: even `A₁` component -/

lemma c21_eq : c21 = slOfInv _ _ Q2Cover5.S5_mul Q2Cover5.S5_mul' := by
  apply Subtype.ext; decide +kernel

lemma c7_eq : c7 = slOfInv _ _ Q2Cover3.S3_mul Q2Cover3.S3_mul' := by
  apply Subtype.ext; decide +kernel

/-- `SL₅(2)`: every element is `P f P⁻¹ · Q f⁻¹ Q⁻¹` (21a · 21b, `21b = 21a⁻¹`; GAP: misses nothing). -/
theorem cover_SL5 : ∀ A : SL 5, ∃ P Q : SL 5, A = P * c21 * P⁻¹ * (Q * c21 ^ (-1 : ℤ) * Q⁻¹) := by
  intro A
  rw [c21_eq]
  exact Q2Cover5.cover5 A

/-- `SL₃(2)`: `7a·7b` misses exactly the involutions, `7a·7a` misses exactly `{1, 4a}`. -/
theorem cover_SL3 : ∀ A : SL 3, ∃ P Q : SL 3, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    A = P * c7 * P⁻¹ * (Q * c7 ^ ε * Q⁻¹) := by
  intro A
  rw [c7_eq]
  exact Q2Cover3.cover3 A

theorem c3_cube : c3 ^ 3 = 1 := by apply Subtype.ext; decide

theorem even2_cases : ∀ A : SL 2, Even2 A → A = 1 ∨ A = c3 ∨ A = c3 ^ 2 := by
  intro A hA
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hA
  have hk : c3 ^ k = c3 ^ (k % 3) := by
    have : k = 3 * (k / 3) + k % 3 := by omega
    calc c3 ^ k = c3 ^ (3 * (k / 3) + k % 3) := by rw [← this]
      _ = (c3 ^ (3 : ℤ)) ^ (k / 3) * c3 ^ (k % 3) := by rw [zpow_add, zpow_mul]
      _ = c3 ^ (k % 3) := by
        have : c3 ^ (3 : ℤ) = 1 := by exact_mod_cast c3_cube
        rw [this, one_zpow, one_mul]
  rw [hk]
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h]
  · left; simp
  · right; left; simp
  · right; right; exact zpow_ofNat c3 2

theorem cover_even2 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : ∀ A : SL 2, Even2 A →
    ∃ P Q : SL 2, A = P * c3 * P⁻¹ * (Q * c3 ^ ε * Q⁻¹) := by
  intro A hA
  rcases hε with rfl | rfl <;> rcases even2_cases A hA with rfl | rfl | rfl
  · exact (by decide +kernel : ∃ P Q : SL 2, (1 : SL 2) = P * c3 * P⁻¹ * (Q * c3 ^ (1 : ℤ) * Q⁻¹))
  · exact (by decide +kernel : ∃ P Q : SL 2, c3 = P * c3 * P⁻¹ * (Q * c3 ^ (1 : ℤ) * Q⁻¹))
  · exact (by decide +kernel : ∃ P Q : SL 2, c3 ^ 2 = P * c3 * P⁻¹ * (Q * c3 ^ (1 : ℤ) * Q⁻¹))
  · exact (by decide +kernel : ∃ P Q : SL 2, (1 : SL 2) = P * c3 * P⁻¹ * (Q * c3 ^ (-1 : ℤ) * Q⁻¹))
  · exact (by decide +kernel : ∃ P Q : SL 2, c3 = P * c3 * P⁻¹ * (Q * c3 ^ (-1 : ℤ) * Q⁻¹))
  · exact (by decide +kernel : ∃ P Q : SL 2, c3 ^ 2 = P * c3 * P⁻¹ * (Q * c3 ^ (-1 : ℤ) * Q⁻¹))

theorem cov_E6 : ∀ A : SL 5 × SL 2, Even2 A.2 → ∃ P Q : SL 5 × SL 2, ∃ ε : ℤ, ε = -1 ∧
    A = P * SE6 * P⁻¹ * (Q * SE6 ^ ε * Q⁻¹) := by
  rintro ⟨A₁, A₂⟩ hA
  obtain ⟨P₁, Q₁, h₁⟩ := cover_SL5 A₁
  obtain ⟨P₂, Q₂, h₂⟩ := cover_even2 (-1) (Or.inr rfl) A₂ hA
  refine ⟨(P₁, P₂), (Q₁, Q₂), -1, rfl, Prod.ext ?_ ?_⟩
  · simpa [SE6] using h₁
  · simpa [SE6] using h₂

/-- F4: `ε = -1` or (`ε = 1` and the inverter `Inv`). -/
theorem cov_F4 {Inv : Prop} (hInv : Inv) : ∀ A : SL 3 × SL 2, Even2 A.2 →
    ∃ P Q : SL 3 × SL 2, ∃ ε : ℤ, (ε = -1 ∨ (ε = 1 ∧ Inv)) ∧
    A = P * SF4 * P⁻¹ * (Q * SF4 ^ ε * Q⁻¹) := by
  rintro ⟨A₁, A₂⟩ hA
  obtain ⟨P₁, Q₁, ε, hε, h₁⟩ := cover_SL3 A₁
  obtain ⟨P₂, Q₂, h₂⟩ := cover_even2 ε hε A₂ hA
  refine ⟨(P₁, P₂), (Q₁, Q₂), ε, ?_, Prod.ext ?_ ?_⟩
  · rcases hε with rfl | rfl
    · exact Or.inr ⟨rfl, hInv⟩
    · exact Or.inl rfl
  · simpa [SF4] using h₁
  · simpa [SF4] using h₂

/-! ### (5) bit ⇒ Levi core -/

/-- The group-level bit lemma, in 309b7409's exact statement (`BitStep.lean`), as a hypothesis. -/
def BitE6 : Prop := ∀ (g : adjointGroup Tag.E6 F2), g ∉ Subgroup.center (adjointGroup Tag.E6 F2) →
  ∃ (k : adjointGroup Tag.E6 F2) (c b : F2) (n q : ModGL Tag.E6 F2),
    n ∈ NegRad Tag.E6 F2 ⟨5, by decide⟩ ∧ q ∈ Rad Tag.E6 F2 ⟨5, by decide⟩ ∧
    ((k * g * k⁻¹ : adjointGroup Tag.E6 F2) : ModGL Tag.E6 F2) =
      (yUnit Tag.E6 F2 ⟨5, by decide⟩ c * n) * (q * xUnit Tag.E6 F2 ⟨5, by decide⟩ b) ∧ c = b

def BitF4 : Prop := ∀ (g : adjointGroup Tag.F4 F2), g ∉ Subgroup.center (adjointGroup Tag.F4 F2) →
  ∃ (k : adjointGroup Tag.F4 F2) (c b : F2) (n q : ModGL Tag.F4 F2),
    n ∈ NegRad Tag.F4 F2 ⟨3, by decide⟩ ∧ q ∈ Rad Tag.F4 F2 ⟨3, by decide⟩ ∧
    ((k * g * k⁻¹ : adjointGroup Tag.F4 F2) : ModGL Tag.F4 F2) =
      (yUnit Tag.F4 F2 ⟨3, by decide⟩ c * n) * (q * xUnit Tag.F4 F2 ⟨3, by decide⟩ b) ∧ c = b

theorem bitE6_of_thm : BitE6 := fun g hg => exists_conj_par_group_E6 (by simp) g hg
theorem bitF4_of_thm : BitF4 := fun g hg => exists_conj_par_group_F4 (by simp) g hg

/-- From the bit: `k g k⁻¹ = x * π A * y` with `x ∈ U⁻_P`, `y ∈ U⁺_P`, and `A.2` even. -/
theorem core_E6 (hb : BitE6) {π : SL 5 × SL 2 →* ModGL Tag.E6 F2} (h : TwoHomSpec nodeE6A4 nodeE6A1 π)
    (g : adjointGroup Tag.E6 F2) (hg : g ∉ Subgroup.center (adjointGroup Tag.E6 F2)) :
    ∃ k : adjointGroup Tag.E6 F2,
      ∃ x ∈ oppRadical Tag.E6 F2 (pathSet nodeE6A4 ∪ pathSet nodeE6A1), ∃ A : SL 5 × SL 2, Even2 A.2 ∧
      ∃ y ∈ parabolicRadical Tag.E6 F2 (pathSet nodeE6A4 ∪ pathSet nodeE6A1),
      ((k * g * k⁻¹ : adjointGroup Tag.E6 F2) : ModGL Tag.E6 F2) = x * π A * y := by
  obtain ⟨k, c, b, n, q, hn, hq, e, hcb⟩ := hb g hg
  exact ⟨k, core_of_group_bit ⟨isPath_E6A4, isPath_E6A1, orth_E6A.1, orth_E6A.2, pathRootsOK_E6A4, pathRoots2OK_E6A⟩ h hn hq e hcb⟩

theorem core_F4 (hb : BitF4) {π : SL 3 × SL 2 →* ModGL Tag.F4 F2} (h : TwoHomSpec nodeF4A2 nodeF4A1 π)
    (g : adjointGroup Tag.F4 F2) (hg : g ∉ Subgroup.center (adjointGroup Tag.F4 F2)) :
    ∃ k : adjointGroup Tag.F4 F2,
      ∃ x ∈ oppRadical Tag.F4 F2 (pathSet nodeF4A2 ∪ pathSet nodeF4A1), ∃ A : SL 3 × SL 2, Even2 A.2 ∧
      ∃ y ∈ parabolicRadical Tag.F4 F2 (pathSet nodeF4A2 ∪ pathSet nodeF4A1),
      ((k * g * k⁻¹ : adjointGroup Tag.F4 F2) : ModGL Tag.F4 F2) = x * π A * y := by
  obtain ⟨k, c, b, n, q, hn, hq, e, hcb⟩ := hb g hg
  exact ⟨k, core_of_group_bit ⟨isPath_F4A2, isPath_F4A1, orth_F4A.1, orth_F4A.2, pathRootsOK_F4A2, pathRoots2OK_F4A⟩ h hn hq e hcb⟩

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
