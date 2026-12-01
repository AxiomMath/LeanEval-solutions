module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreKummerDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Geometric
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GeometricFundamentalExactSequence

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The geometric fundamental group of the fibre surjects onto `(ℤ/p)ˣ` via the Kummer character

For a unit `F` of the fibre ring with `F · (w-1)(bw-1) = w` after every field extension, every
`c ∈ (ℤ/p)ˣ` is the Kummer character `φ_F` of an element of
`ker (π₁(Spec famRing b) → π₁(Spec κ))`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace DirichletWeylBound.CharSum

theorem exists_geometric_kummer_character_eq {κ : Type} [Field κ] (b : κ) {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) (famRing b)] [ConnectedSpace (Spec (.of (famRing b)))]
    (x : GeometricPoint (Spec (.of (famRing b)))) (F : (famRing b)ˣ)
    (hF : ∀ (Ω : Type) [Field Ω] [Algebra κ Ω],
      famMap (algebraMap κ Ω) b (F : famRing b) *
          algebraMap (Polynomial Ω) (famRing (algebraMap κ Ω b))
            ((Polynomial.X - 1) * (C (algebraMap κ Ω b) * Polynomial.X - 1)) =
        algebraMap (Polynomial Ω) (famRing (algebraMap κ Ω b)) Polynomial.X)
    (c : (ZMod p)ˣ) (p₀ : (finiteEtaleFiberFunctor x).obj (Kummer.cover (ZMod p) F)) :
    ∃ g : EtaleFundamentalGroup (Spec (.of (famRing b))) x,
      etaleFundamentalGroupMap (famStructure κ b) x g = 1 ∧
      Kummer.character (ZMod p) F x p₀ g = c := by
  let Ω : Type := x.residueField
  let : Algebra κ Ω :=
    (Spec.preimage (x.hom ≫ famStructure κ b)).hom.toAlgebra
  have hι : Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) = x.hom ≫ famStructure κ b := by
    change Spec.map (Spec.preimage (x.hom ≫ famStructure κ b)) = _
    exact Spec.map_preimage _
  have hbc := isPullback_famStructure (R := κ) (K := Ω) (a := b)
  have hcond : x.hom ≫ famStructure κ b = 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) := by
    rw [Category.id_comp, hι]
  let x' : GeometricPoint (Spec (.of (famRing (algebraMap κ Ω b)))) :=
    ⟨Ω, hbc.lift x.hom (𝟙 _) hcond⟩
  set q := Spec.map (CommRingCat.ofHom (famMap (algebraMap κ Ω) b)) with hq
  have hlift : x'.hom ≫ q = x.hom := hbc.lift_fst _ _ _
  have hx : x'.map q = x := by
    change GeometricPoint.mk Ω (x'.hom ≫ q) = x
    rw [hlift]
  have hdom : IsDomain (famRing (algebraMap κ Ω b)) := inferInstance
  have hconn' : ConnectedSpace (Spec (.of (famRing (algebraMap κ Ω b)))) := inferInstance
  have hpull : ConnectedSpace ↥(Limits.pullback (Kummer.coverHom (ZMod p) F) q) := by
    have : IsDomain (AdjoinRoot (Kummer.poly (ZMod p)
        (Units.map (algebraMap (famRing b) (famRing (algebraMap κ Ω b)) : famRing b →* famRing
            (algebraMap κ Ω b)) F))) :=
      isDomain_adjoinRoot_fibre (algebraMap κ Ω b)
        (n := Fintype.card (ZMod p) - 1) (Nat.pos_of_ne_zero (Kummer.card_sub_one_ne_zero (ZMod p)))
        _ (hF Ω)
    exact Kummer.connectedSpace_pullback_coverHom (ZMod p) F (A' := famRing (algebraMap κ Ω b))
  suffices key : ∀ x₁ : GeometricPoint (Spec (.of (famRing b))), x'.map q = x₁ →
      ∀ p₁ : (finiteEtaleFiberFunctor x₁).obj (Kummer.cover (ZMod p) F),
      ∃ g : EtaleFundamentalGroup (Spec (.of (famRing b))) x₁,
        etaleFundamentalGroupMap (famStructure κ b) x₁ g = 1 ∧
        Kummer.character (ZMod p) F x₁ p₁ g = c from key x hx p₀
  intro x₁ h₁ p₁
  subst h₁
  obtain ⟨h, hh⟩ := Kummer.exists_character_eq_of_connected_pullback (ZMod p) F q hpull x' p₁ c
  refine ⟨etaleFundamentalGroupMap q x' h, ?_, hh⟩
  have := range_etaleFundamentalGroupMap_eq_ker_of_isPullback_isAlgClosed κ Ω
    (famStructure κ b) q (famStructure Ω (algebraMap κ Ω b)) hbc x'
  have hmem : etaleFundamentalGroupMap q x' h ∈
      (etaleFundamentalGroupMap q x').toMonoidHom.range := ⟨h, rfl⟩
  rw [this] at hmem
  exact MonoidHom.mem_ker.1 hmem

end DirichletWeylBound.CharSum
