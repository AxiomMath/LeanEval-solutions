module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.LeviHomK
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Core
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Partners
public import LeanEval.Ore.Lie.ExcResidue.F4Four.Real
public import LeanEval.Ore.Lie.ExcResidue.F4Four.SrcData
public import LeanEval.Ore.Lie.ExcResidue.RGVar

/-!
# F4(4) final assembly from the proved pieces

`f4_four_of_cover`: given the cover `CoverStmt` (piece (e)); the inverter statement `RealStmt` (piece (d)) is
`real_F4four_theta`, every non-central `g` of `adjointGroup F4 K`, `|K| = 4`, is a commutator.
Pieces used: (a) `exists_leviHom_F4four'`, (b) `core_F4four_of_two`, (c) `SrcCert.fpf_partners`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue

variable {K : Type} [Field K]

/-- the θ-partner of an element of `Amb` -/
@[expose] def partnerθ (opt : Bool) (x : Amb K) : Amb K := if opt then theta x⁻¹ else x⁻¹

/-- the three certified sources (their `GF4` words and powers of `z`) -/
@[expose] def srcL3 : Fin 3 → List (Fin 3 × Fin 3 × GF4) := ![Data.s0_l3, Data.s1_l3, Data.s2_l3]
@[expose] def srcL2 : Fin 3 → List (Fin 2 × Fin 2 × GF4) := ![Data.s0_l2, Data.s1_l2, Data.s2_l2]
@[expose] def srcN : Fin 3 → ℕ := ![2, 1, 0]

theorem srcCert : ∀ i, SrcCert (srcL3 i) (srcL2 i) (srcN i) := by
  intro i; fin_cases i
  · exact Data.s0_cert
  · exact Data.s1_cert
  · exact Data.s2_cert

/-- the source `i`, as an element of `G1 K × ℕ` -/
@[expose] def srcElt (e : GF4 ≃+* K) (i : Fin 3) : G1 K × ℕ :=
  ((Matrix.SpecialLinearGroup.map (e : GF4 →+* K) (twProdC GF4 2 (srcL3 i)),
    Matrix.SpecialLinearGroup.map (e : GF4 →+* K) (twProdC GF4 1 (srcL2 i))), srcN i)

/-- **(e)** the cover statement (in terms of the three sources) -/
@[expose] def CoverStmt (e : GF4 ≃+* K) (w : Kˣ) : Prop :=
  ∀ (A : G1 K) (a : ℕ), a < 3 → ∃ (i : Fin 3) (opt : Bool) (P Q : G1 K × ℕ),
    elt w (A, a) = elt w P * elt w (srcElt e i) * (elt w P)⁻¹ *
      (elt w Q * partnerθ opt (elt w (srcElt e i)) * (elt w Q)⁻¹)

/-- **(d)** the inverter statement for `ω = ṅ_{omegaWord}` and `θ` -/
@[expose] def RealStmt (w : Kˣ) (π : LSub w →* ModGL Tag.F4 K) : Prop :=
  ∀ c : LSub w, ∃ h : theta (c : Amb K) ∈ LSub w,
    nWord Tag.F4 K omegaWord * π c * (nWord Tag.F4 K omegaWord)⁻¹ = π ⟨theta (c : Amb K), h⟩

variable [Finite K] [CharP K 2]

theorem f4_four_of_cover (hK : Nat.card K = 4) (e : GF4 ≃+* K)
    (hcover : CoverStmt e (Units.map (e : GF4 →+* K).toMonoidHom wG)) :
    ∀ g : adjointGroup Tag.F4 K, g ∉ Subgroup.center (adjointGroup Tag.F4 K) →
      g ∈ commutatorSet (adjointGroup Tag.F4 K) := by
  intro g hg
  set w : Kˣ := Units.map (e : GF4 →+* K).toMonoidHom wG with hwdef
  have hw : w ≠ 1 := by
    intro h
    have : wG = 1 := by
      have := (Units.map_injective (e.injective)) (hwdef ▸ h.trans (map_one _).symm)
      exact this
    exact absurd (congrArg (fun u : GF4ˣ => (u : GF4)) this) (by decide)
  obtain ⟨π, hN, hπ, hz, hπL⟩ := exists_leviHom_F4four' (K := K) (w := w) hK hw
  have hrealπ : RealStmt w π := real_F4four_theta w (w_cube hK w) hN hπ hz
  have hcore := core_F4four_of_two w hK hw hπ hz g hg
  refine ExcResidue.rg_mem_commutatorSet_var Ja π hπL (fun _ => True) ?_ g ?_
  · intro A _
    obtain ⟨P, a, ha, hA⟩ := mem_LSub_elt hK w A.2
    obtain ⟨i, opt, P', Q', hcov⟩ := hcover P a ha
    set s := srcElt e i with hs
    have hsmem : elt w s ∈ LSub w := elt_mem w s
    have hmem : (elt w s)⁻¹ ∈ LSub w := (LSub w).inv_mem hsmem
    have hfp := (srcCert i).fpf_partners e (twProdC GF4 2 (srcL3 i)) (twProdC GF4 1 (srcL2 i))
      rfl rfl hπ hz hπL hrealπ
    obtain ⟨hfO, -, hfR1, hfR2⟩ := hfp
    have hAeq : A = ⟨elt w P', elt_mem w P'⟩ * ⟨elt w s, hsmem⟩ * ⟨elt w P', elt_mem w P'⟩⁻¹ *
        (⟨elt w Q', elt_mem w Q'⟩ * (⟨partnerθ opt (elt w s), by
          cases opt
          · simpa [partnerθ] using hmem
          · obtain ⟨h, -⟩ := hrealπ ⟨_, hmem⟩
            simpa [partnerθ] using h⟩ : LSub w) * ⟨elt w Q', elt_mem w Q'⟩⁻¹) := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      rw [hA]
      exact hcov
    cases opt
    · have hdm : partnerθ false (elt w s) ∈ LSub w := by simpa [partnerθ] using hmem
      refine ⟨⟨elt w s, hsmem⟩, ⟨_, hdm⟩, ⟨_, elt_mem w P'⟩, ⟨_, elt_mem w Q'⟩, 1, hfO, hfR1, ?_, hAeq⟩
      have : (⟨partnerθ false (elt w s), hdm⟩ : LSub w) = (⟨elt w s, hsmem⟩ : LSub w)⁻¹ := rfl
      simp [this, map_inv]
    · obtain ⟨h, hh⟩ := hrealπ ⟨(elt w s)⁻¹, hmem⟩
      have hdm : partnerθ true (elt w s) ∈ LSub w := by simpa [partnerθ] using h
      refine ⟨⟨elt w s, hsmem⟩, ⟨_, hdm⟩, ⟨_, elt_mem w P'⟩, ⟨_, elt_mem w Q'⟩,
        ⟨nWord Tag.F4 K omegaWord, nWord_mem _⟩, hfO, hfR2 _, ?_, hAeq⟩
      have : (⟨partnerθ true (elt w s), hdm⟩ : LSub w) = ⟨_, h⟩ := rfl
      rw [this, ← hh]
      simp only [map_inv]
      rw [← map_inv]; rfl
  · obtain ⟨k, x, hx, A, y, hy, h⟩ := hcore
    exact ⟨k, x, hx, A, trivial, y, hy, h⟩

end CFSG.LeanEval.Ore.ExcResidue.F4Four
