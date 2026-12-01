module

public import LeanEval.Ore.Sporadic.BD.P3A.Cover3
public import LeanEval.Ore.Sporadic.Fi22b.OuterClosed
public import LeanEval.Ore.Sporadic.Fi22b.FixAllX
public import LeanEval.Ore.Sporadic.Fi22b.WitConj
public import LeanEval.Ore.Sporadic.BD.P3A.Psi

/-!
# P3A: the outer-coset input, from the Fi22:2 class data

`P3AOuterR_final`: at one base pair, an isomorphism `Ψ : Q₀ ≃* fi22R` carrying `cnGroup` onto
`fi22P`, the commutator witnesses `s₀ · Ψ⁻¹ (witR c)` (`c < 18`) and the 2B property of the 8th power
of `Ψ⁻¹ (witR 18)` give `P3AOuterR z`.  The 19 elements `witR c = witP c` are the B-side witness
permutations (class `witName c`); the cover of all outer classes with `3 ∤ ord` by them is
proved from the 53 centraliser bounds `cent_allX`, the class sum and the transporter searches.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint CFSG.Monster.GMS
  CFSG.Monster.Existence CFSG.LeanEval.Ore.Fi22S

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The B-side witness permutations as elements of `fi22R`. -/
@[expose] noncomputable def witR (c : Fin 19) : ↥fi22R := ⟨witP c, witP_mem_R c⟩

@[expose] def witChk : Bool :=
  tail3.all fun k => (List.range 19).any fun c => witK.getD c 0 == k

theorem witChk_true : witChk = true := by decide +kernel

theorem witR_conj (c : Fin 19) : IsConj (witR c) (xR (witK.getD c 0)) := by
  refine isConj_iff.2 ⟨⟨repXP (witH.getD c []), repXP_mem_R _⟩, Subtype.ext ?_⟩
  exact witP_conj c

theorem hcov_wit : ∀ x : ↥fi22R, (x : P) ∉ fi22P → ¬ 3 ∣ orderOf (x : P) →
    ∃ c : Fin 19, IsConj (witR c) x := by
  intro x hx h3
  obtain ⟨c', hc'⟩ := outer_hcov_closed cent_allX x hx h3
  have hmem : tail3.getD c' 0 ∈ tail3 := by
    rw [List.getD_eq_getElem?_getD]
    have : (c' : ℕ) < tail3.length := by
      have : tail3.length = 19 := rfl
      omega
    rw [List.getElem?_eq_getElem this]
    exact List.getElem_mem this
  have h := witChk_true
  simp only [witChk, List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨c, hc, hk⟩ := h _ hmem
  refine ⟨⟨c, hc⟩, ?_⟩
  have : IsConj (witR ⟨c, hc⟩) (xR3 c') := by
    have := witR_conj ⟨c, hc⟩
    unfold xR3
    rw [← hk]
    exact this
  exact this.trans hc'

theorem orderOf_witR_last : orderOf (witR (Fin.last 18) : P) = 16 := by
  have h1 : IsConj (witP 18) (xr 52) := by
    have := witR_conj (Fin.last 18)
    exact isConj_val' this
  rw [show (witR (Fin.last 18) : P) = witP 18 from rfl, orderOf_conj_eq' h1, orderOf_xr (by norm_num)]
  rfl

theorem P3AOuterR_final (z : NativeSporadic.B) {v₀ w₀ : CVert} (hw₀ : w₀ ∈ sphereThree v₀)
    (Ψ : ↥(vStab v₀ ⊓ vStab w₀) ≃* ↥fi22R)
    (hΨ : ∀ q : ↥(vStab v₀ ⊓ vStab w₀),
      (Ψ q : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v₀ w₀)
    (hwit : ∀ c : Fin 18, clabelS v₀ * clabelS w₀ *
      ((Ψ.symm (witR c.castSucc) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ∈ commutatorSet Shat)
    (h16 : IsConj (babyToShat.symm
      (((Ψ.symm (witR (Fin.last 18)) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ^ 8)) z) :
    P3AOuterR z :=
  P3AOuterR_of_cert z hw₀ Ψ hΨ witR hcov_wit orderOf_witR_last hwit h16

/-- The B-side inputs are only needed for isomorphisms `Ψ` as produced by `exists_Psi`
(`Ψ` respects `cnGroup` and is characterised by its conjugation action on `χ : cnGroup ≃* fi22P`). -/
theorem P3AOuterR_via_Psi (z : NativeSporadic.B) {v₀ w₀ : CVert} (hw₀ : w₀ ∈ sphereThree v₀)
    (hB : ∀ Ψ : ↥(vStab v₀ ⊓ vStab w₀) ≃* ↥fi22R,
      (∀ q : ↥(vStab v₀ ⊓ vStab w₀),
        ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v₀ w₀) →
      (∃ χ : ↥(cnGroup v₀ w₀) ≃* ↥fi22P,
        ∀ (q : ↥(vStab v₀ ⊓ vStab w₀)) (a : ↥(cnGroup v₀ w₀)),
          ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) * (χ a : Equiv.Perm (Fin 3510)) *
              ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510))⁻¹ =
            (χ ⟨(q : Shat) * a * (q : Shat)⁻¹, cn_conj_mem hw₀ q a⟩ : Equiv.Perm (Fin 3510))) →
      (∀ c : Fin 18, clabelS v₀ * clabelS w₀ *
        ((Ψ.symm (witR c.castSucc) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ∈ commutatorSet Shat) ∧
      IsConj (babyToShat.symm
        (((Ψ.symm (witR (Fin.last 18)) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ^ 8)) z) :
    P3AOuterR z := by
  obtain ⟨Ψ, hΨ, hχ⟩ := exists_Psi hw₀
  obtain ⟨h1, h2⟩ := hB Ψ hΨ hχ
  exact P3AOuterR_final z hw₀ Ψ hΨ h1 h2

/-- Existential form: it suffices to exhibit one admissible `Ψ` with the B-side facts. -/
theorem P3AOuterR_of_exists (z : NativeSporadic.B) {v₀ w₀ : CVert} (hw₀ : w₀ ∈ sphereThree v₀)
    (hB : ∃ Ψ : ↥(vStab v₀ ⊓ vStab w₀) ≃* ↥fi22R,
      (∀ q : ↥(vStab v₀ ⊓ vStab w₀),
        ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v₀ w₀) ∧
      (∀ c : Fin 18, clabelS v₀ * clabelS w₀ *
        ((Ψ.symm (witR c.castSucc) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ∈ commutatorSet Shat) ∧
      IsConj (babyToShat.symm
        (((Ψ.symm (witR (Fin.last 18)) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ^ 8)) z) :
    P3AOuterR z := by
  obtain ⟨Ψ, hΨ, h1, h2⟩ := hB
  exact P3AOuterR_final z hw₀ Ψ hΨ h1 h2

end CFSG.HardMathSupport.Dickson.I271
