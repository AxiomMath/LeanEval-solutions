module

public import LeanEval.Ore.Lie.ExcResidue.E64Lev
public import LeanEval.Ore.Lie.ExcResidue.TorusWords
public import LeanEval.Ore.Lie.ExcResidue.WeylFlip
public import CFSG.ClassicalGroups.SpecialLinear.CyclicRootGroups

/-!
# E6(4): the inverter

In `W(E6)` there is no element reversing the A5 path (`w₀ ≠ -1`).  Instead the element
`w^P = w₀ · w₀^{A5}` (a word of length 21) acts as the identity on the A5 roots and flips the `α₂`
coordinate of every root.  So in characteristic 2, `ṅ = ṅ_{w^P}` centralises `π(SL₆)` and inverts
the level torus; composing with `π Z` where `Z S⁻¹ Z⁻¹ = S` (reality of `S` in `SL₆`) gives the
inverter `ω`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LocalAnalysis.ComponentInitial

@[expose] def wordE6P : List (Fin Tag.E6.rank) :=
  wordOf Tag.E6 [1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 4, 3, 2, 1, 3, 4, 0, 2, 3, 1]

theorem hflip_E6_fin : ∀ β ∈ rootFinset Tag.E6,
    (wordImage Tag.E6 wordE6P β) levelSpecE6.n = -(β levelSpecE6.n) := by
  decide +kernel

theorem hflip_E6 {β : Fin Tag.E6.rank → ℤ} (hβ : IsRoot Tag.E6 β) :
    (wordImage Tag.E6 wordE6P β) levelSpecE6.n = -(β levelSpecE6.n) :=
  hflip_E6_fin β (mem_rootFinset.2 hβ)

theorem hid_E6 : ∀ i k : Fin 6, i ≠ k →
    wordImage Tag.E6 wordE6P (pathRoot nodeE6A5 i k) = pathRoot nodeE6A5 i k := by
  decide +kernel

variable {K : Type} [Field K] [Finite K] [CharP K 2]

theorem nE6_lev (ζ : Kˣ) :
    nWord Tag.E6 K wordE6P * levelEltG levelSpecE6 K ζ * (nWord Tag.E6 K wordE6P)⁻¹ =
      levelEltG levelSpecE6 K ζ⁻¹ :=
  nWord_levelEltG wordE6P (fun β hβ => hflip_E6 hβ) ζ

theorem nE6_comm_pi {ε₀ : Fin 6 → Fin 6 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}
    (hπ : PathHomSpec nodeE6A5 ε₀ π) (A : Matrix.SpecialLinearGroup (Fin 6) K) :
    nWord Tag.E6 K wordE6P * π A * (nWord Tag.E6 K wordE6P)⁻¹ = π A := by
  let f : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K :=
    (MulAut.conj (nWord Tag.E6 K wordE6P)).toMonoidHom.comp π
  have h : f.eqLocus π = ⊤ := by
    refine CFSG.ClassicalGroups.SpecialLinear.eq_top_of_forall_transvection_mem _ ?_
    intro i k hik c
    show f _ = π _
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hπ.2 i k hik c, nWord_conj_pinnedX _ (pathRoot_isRoot isPath_E6A5 hik), hid_E6 i k hik]
  have : A ∈ f.eqLocus π := by rw [h]; trivial
  exact this

/-- the inverter of `lev ζ' · π S` from the reality of `S` in `SL₆` -/
theorem e6_inverter {ε₀ : Fin 6 → Fin 6 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}
    (hπ : PathHomSpec nodeE6A5 ε₀ π) (S Z : Matrix.SpecialLinearGroup (Fin 6) K)
    (hZ : Z * S⁻¹ * Z⁻¹ = S) (ζ : Kˣ) :
    ∃ ω : adjointGroup Tag.E6 K,
      (ω : ModGL Tag.E6 K) * (e6lev K ζ * π S)⁻¹ * (ω : ModGL Tag.E6 K)⁻¹ = e6lev K ζ * π S := by
  set J := pathSet nodeE6A5 with hJ
  have hπL : ∀ A, π A ∈ parabolicLevi Tag.E6 K J := path_hom_mem_levi isPath_E6A5 hπ
  have hlevC : ∀ ζ, ∀ w ∈ parabolicLevi Tag.E6 K J, e6lev K ζ * w = w * e6lev K ζ := fun ζ w hw =>
    levelTorus_commute J ζ (fun d x hx => e6lev_act ζ d x hx) hw
  have hmem : nWord Tag.E6 K wordE6P * π Z ∈ adjointGroup Tag.E6 K :=
    mul_mem (nWord_mem _) (parabolicLevi_le_adjointGroup Tag.E6 K J (hπL Z))
  refine ⟨⟨_, hmem⟩, ?_⟩
  show (nWord Tag.E6 K wordE6P * π Z) * (e6lev K ζ * π S)⁻¹ * (nWord Tag.E6 K wordE6P * π Z)⁻¹ = _
  set n := nWord Tag.E6 K wordE6P with hn
  have hinv : (e6lev K ζ)⁻¹ = e6lev K ζ⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [e6lev_mul, mul_inv_cancel, e6lev_one])
  have hnl : n * e6lev K ζ⁻¹ * n⁻¹ = e6lev K ζ := by
    have := nE6_lev (K := K) ζ⁻¹
    rw [inv_inv] at this
    exact this
  have hcZ : (e6lev K ζ)⁻¹ * π Z = π Z * (e6lev K ζ)⁻¹ := by
    rw [hinv]; exact hlevC _ _ (hπL Z)
  have hcS : e6lev K ζ * π S = π S * e6lev K ζ := hlevC _ _ (hπL S)
  have hπZ : π (Z * S⁻¹ * Z⁻¹) = π S := by rw [hZ]
  rw [map_mul, map_mul, map_inv, map_inv] at hπZ
  calc n * π Z * (e6lev K ζ * π S)⁻¹ * (n * π Z)⁻¹
      = n * (π Z * (π S)⁻¹ * (π Z)⁻¹ * (π Z * (e6lev K ζ)⁻¹ * (π Z)⁻¹)) * n⁻¹ := by
        rw [mul_inv_rev]; group
    _ = n * (π S * (e6lev K ζ)⁻¹) * n⁻¹ := by
        rw [hπZ, ← hcZ]; group
    _ = (n * π S * n⁻¹) * (n * (e6lev K ζ)⁻¹ * n⁻¹) := by group
    _ = π S * e6lev K ζ := by rw [nE6_comm_pi hπ, hinv, hnl]
    _ = e6lev K ζ * π S := hcS.symm

end CFSG.LeanEval.Ore.ExcResidue
