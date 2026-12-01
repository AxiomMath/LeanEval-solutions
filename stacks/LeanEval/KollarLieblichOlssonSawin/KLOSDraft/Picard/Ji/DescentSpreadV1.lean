module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV0Mon
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

set_option maxSynthPendingDepth 3

/-!
# `X`-level description of the spread-out sections

For `g : Y ⟶ Z`, invertible `N` on `Z`, `L` on `Y` and `ι : L ≅ g^* N`, the induced isomorphism
`dIso : L^d ≅ g^*(N^d)` and the induced map `embX : Γ(Z, N^d) → Γ(Y, L^d)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji

section Core

variable {Y Z : Scheme.{u}} (g : Y ⟶ Z) (N : Z.Modules) [IsInvertibleModule Z N]
  (L : Y.Modules) [IsInvertibleModule Y L] (ι : L ≅ (Scheme.Modules.pullback g).obj N)

/-- The `d`-th tensor power of `ι`, as an isomorphism `L^d ≅ g^*(N^d)`. -/
def dIso (d : ℕ) :
    tensorPowModule Y L (d : ℤ) ≅ (Scheme.Modules.pullback g).obj (tensorPowModule Z N (d : ℤ)) :=
  Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L ((Scheme.Modules.pullback g).obj N) ι d ≪≫
    (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N d).symm

/-- The map `Γ(Z, N^d) → Γ(Y, L^d)` induced by `g` and `ι`. -/
def embX (d : ℕ) (x : Γ(tensorPowModule Z N (d : ℤ), ⊤)) : Γ(tensorPowModule Y L (d : ℤ), ⊤) :=
  Scheme.Modules.Hom.app (dIso g N L ι d).inv ⊤ (pullbackGlobalSections g _ x)

theorem embX_eq (d : ℕ) (x : Γ(tensorPowModule Z N (d : ℤ), ⊤)) :
    embX g N L ι d x =
      Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L _ ι d).inv ⊤
        (Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N d).hom ⊤
          (pullbackGlobalSections g _ x)) := by
  unfold embX dIso
  simp only [Iso.trans_inv, Iso.symm_inv, Scheme.Modules.Hom.comp_app]
  rfl

section Mon

variable {m : ℕ} (s : Fin (m + 1) → Γ(L, ⊤)) (σ : Fin (m + 1) → Γ(N, ⊤))
  (hι : ∀ i, Scheme.Modules.Hom.app ι.hom ⊤ (s i) = pullbackGlobalSections g N (σ i))

include hι

/-- `embX` carries a degree-one monomial to a degree-one monomial. -/
theorem embX_one (i : Fin (m + 1)) :
    embX g N L ι 1 ((tensorPowModuleOneIso Z N).inv.app ⊤ (σ i)) =
      (tensorPowModuleOneIso Y L).inv.app ⊤ (s i) := by
  have h1 := ptpm_one_app N g (σ i)
  have h2 := tpmIso_one L ((Scheme.Modules.pullback g).obj N) ι (s i)
  rw [embX_eq, h1, ← hι i, ← h2]
  exact Scheme.Modules.app_inv_app (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L _ ι 1) ⊤ _

set_option maxRecDepth 20000 in
/-- `embX` is multiplicative against a degree-one monomial. -/
theorem embX_mulSec {n : ℕ} (t : Γ(tensorPowModule Z N (n : ℤ), ⊤)) (i : Fin (m + 1)) :
    embX g N L ι (n + 1) (mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ))
        (by push_cast; rfl) t ((tensorPowModuleOneIso Z N).inv.app ⊤ (σ i))) =
      mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl)
        (embX g N L ι n t) ((tensorPowModuleOneIso Y L).inv.app ⊤ (s i)) := by
  set a := embX g N L ι n t with ha
  have hR := tpmIso_mulSec L ((Scheme.Modules.pullback g).obj N) ι n a (s i)
  have hhom : Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L _ ι n).hom
      ⊤ a = Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N n).hom ⊤
        (pullbackGlobalSections g _ t) := by
    rw [ha, embX_eq]
    exact Scheme.Modules.app_inv_app
      (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L _ ι n).symm ⊤ _
  rw [hhom, hι i] at hR
  rw [embX_eq, ptpm_mulSec N g n t (σ i)]
  exact (congrArg (fun z => Scheme.Modules.Hom.app
    (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L _ ι (n + 1)).inv ⊤ z) hR.symm).trans
    (Scheme.Modules.app_inv_app
      (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y L _ ι (n + 1)) ⊤ _)

/-- `embX` carries monomials in `σ` to monomials in `s`. -/
theorem embX_isMonomial {n : ℕ} {t : Γ(tensorPowModule Z N (n : ℤ), ⊤)} (ht : IsMonomial σ n t) :
    IsMonomial s n (embX g N L ι n t) := by
  induction ht with
  | base i => rw [embX_one g N L ι s σ hι i]; exact IsMonomial.base i
  | mul ht i ih => rw [embX_mulSec g N L ι s σ hι]; exact IsMonomial.mul ih i

end Mon

end Core

end KLOS.Ji

end
