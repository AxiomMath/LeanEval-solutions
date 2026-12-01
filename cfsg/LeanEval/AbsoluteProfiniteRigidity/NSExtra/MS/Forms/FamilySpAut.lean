module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySpBasic
public import CFSG.LocalAnalysis.ComponentInitial.SymplecticHigherGeneration


/-!
# Forms families: automorphisms, symplectic groups `Sp_{2n}(K)` (corpus model `StatedSp n K`)

`BLUEPRINT-MSForms.md` §4 (family data for `Ŝ = StatedSp n K`).  `B = matForm J id` with
`J = [[0, 1], [-1, 0]]` on `Fin n ⊕ Fin n`; the orbit group is the linear normaliser of `Sp`.

Main result: `statedSp_autSemilinear`, every automorphism of `Sp_{2n}(K)` (`n ≥ 3`) is a
semilinear conjugation normalising `Sp` (`AutSemilinear`), from the automorphism normal forms.
These files supply the symplectic case of the data (`FormFamilyData`, `LargeSimple`) needed to
apply the five natural schemes of `Schemes.lean` (Aschbacher 1984, cf. Kleidman–Liebeck ch. 4) in
the Mann–Shalev class bound used by Nikolov–Segal, Ann. Math. 165 (2007), arXiv 1102.3037.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable (n : ℕ) (K : Type) [Field K]

/-- The automorphism `conjAut A * fieldAut σ` of `PSp_{2n}(K)` is induced by a semilinear
conjugation normalising `Sp`. -/
theorem statedSp_semilinear_of_conjAut_mul_fieldAut
    (A : CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.gsp n K) (σ : K ≃+* K) :
    ∃ (B : GL (Fin n ⊕ Fin n) K) (φ : K ≃+* K), SemiNormalizes (StatedSp n K) B φ ∧
      ∀ x y : StatedSp n K, (y : GL (Fin n ⊕ Fin n) K) = semiConj B φ x →
        (CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.conjAut n K A *
          CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.fieldAut n K σ)
          (projS (StatedSp n K) x) = projS (StatedSp n K) y := by
  have hcoe : ∀ x : StatedSp n K,
      semiConj (A : GL (Fin n ⊕ Fin n) K) σ (x : GL (Fin n ⊕ Fin n) K) =
        ((CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.conjSp n K A
          (CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.fieldSp n K σ x) :
            StatedSp n K) : GL (Fin n ⊕ Fin n) K) := fun x => rfl
  have hnorm : SemiNormalizes (StatedSp n K) (A : GL (Fin n ⊕ Fin n) K) σ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hcoe ⟨x, hx⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [show semiConj (A : GL (Fin n ⊕ Fin n) K) σ x = _ from this]
      exact Subtype.property _
    · intro hy
      refine ⟨(((CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.fieldSp n K σ).symm
        ((CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.conjSp n K A).symm ⟨y, hy⟩) :
          StatedSp n K) : GL (Fin n ⊕ Fin n) K), Subtype.property _, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom]
      rw [hcoe]
      simp
  refine ⟨A, σ, hnorm, fun x y hxy => ?_⟩
  have : y = CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.conjSp n K A
      (CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.fieldSp n K σ x) :=
    Subtype.ext (hxy.trans (hcoe x))
  subst this
  rfl

/-- Every automorphism of `PSp_{2n}(K)`, `n ≥ 3`, is semilinear (corpus
`SymplecticHigherGeneration.automorphism_generation`). -/
theorem statedSp_autSemilinear [Finite K] (hn : 3 ≤ n) : AutSemilinear (StatedSp n K) := by
  intro α
  obtain ⟨-, h⟩ := CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher.automorphism_generation
    (r := n) (K := K) hn
  obtain ⟨A, σ, rfl⟩ := h α
  exact statedSp_semilinear_of_conjAut_mul_fieldAut n K A σ

end NikolovSegal.MS.Forms
