module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LinkProofs.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAffineNonvanishing.Basic

set_option maxSynthPendingDepth 3

/-!
# Products and powers of global sections of tensor powers of `L` (helper for `Link/Nodes.lean`)

L-sim's `LayerA.lean` notes that multiplication of sections of tensor powers is missing.  Here it is
built from the graded section ring of Stacks (`Stacks.GradedSections.mul` on `powSections`):

* `toSec`  : degree-`n` elements of the section ring ↦ `Γ(X, L^{⊗ n})`;
* `secMul` : `Γ(L^a) × Γ(L^b) → Γ(L^{a+b})`;
* `IsPow s N t` : `t` is the `N`-th power of `s` (`N ≥ 1`), an inductive *relation* so that no
  degree casts (`a * N` vs `N * a`) appear in statements;
* `zeroSet s` : the zero set `(nonvanishingLocus s)ᶜ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.LP

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- The identification `natTensorPow L n = L^{⊗ n}`. -/
def natPowIso (n : ℕ) :
    (Stacks.TensorPowers.natTensorPow L n : X.Modules) ≅ tensorPowModule X L (n : ℤ) :=
  eqToIso (C := X.Modules) (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L n)

/-- Degree-`n` elements of the section ring as honest global sections of `L^{⊗ n}`. -/
def toSec {n : ℕ} (a : Stacks.GradedSections.powSections L n) :
    Γ(tensorPowModule X L (n : ℤ), ⊤) :=
  (natPowIso L n).hom.app ⊤ (Stacks.SectionProduct.globalSection X _ a)

theorem toSec_surjective (n : ℕ) : Function.Surjective (toSec (X := X) (n := n) L) := by
  intro s
  obtain ⟨a, ha⟩ := (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
    (Stacks.TensorPowers.natTensorPow L n)).surjective ((natPowIso L n).inv.app ⊤ s)
  refine ⟨a, ?_⟩
  unfold toSec
  have : Stacks.SectionProduct.globalSection X _ a = (natPowIso L n).inv.app ⊤ s := ha
  rw [this]
  have h : (natPowIso L n).inv.app ⊤ ≫ (natPowIso L n).hom.app ⊤ = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, (natPowIso L n).inv_hom_id]; rfl
  rw [← ConcreteCategory.comp_apply, h, ConcreteCategory.id_apply]

/-- The zero set of a global section of `L^{⊗ m}`. -/
def zeroSet {m : ℕ} (s : Γ(tensorPowModule X L (m : ℤ), ⊤)) : Set X :=
  (nonvanishingLocus _ s)ᶜ

/-- The product of global sections of tensor powers. -/
def secMul {a b : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤)) : Γ(tensorPowModule X L ((a + b : ℕ) : ℤ), ⊤) :=
  toSec L (Stacks.GradedSections.mul
    (Classical.choose (toSec_surjective L a s)) (Classical.choose (toSec_surjective L b t)))

theorem nonvanishingLocus_toSec {n : ℕ} (a : Stacks.GradedSections.powSections L n) :
    nonvanishingLocus _ (toSec L a) =
      nonvanishingLocus (Stacks.TensorPowers.natTensorPow L n)
        (Stacks.SectionProduct.globalSection X _ a) :=
  nonvanishingLocus_congr (natPowIso L n) _

theorem nonvanishingLocus_secMul {a b : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤)) :
    nonvanishingLocus _ (secMul L s t) = nonvanishingLocus _ s ∩ nonvanishingLocus _ t := by
  have hs := Classical.choose_spec (toSec_surjective L a s)
  have ht := Classical.choose_spec (toSec_surjective L b t)
  unfold secMul
  generalize Classical.choose (toSec_surjective L a s) = A at hs ⊢
  generalize Classical.choose (toSec_surjective L b t) = B at ht ⊢
  subst hs ht
  rw [nonvanishingLocus_toSec, Stacks.SectionProduct.nonvanishingLocus_mul,
    nonvanishingLocus_toSec, nonvanishingLocus_toSec]

theorem zeroSet_secMul {a b : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (b : ℤ), ⊤)) :
    zeroSet L (secMul L s t) = zeroSet L s ∪ zeroSet L t := by
  unfold zeroSet
  rw [nonvanishingLocus_secMul, Set.compl_inter]

/-- `t` is the `N`-th power (`N ≥ 1`) of `s`. -/
inductive IsPow {a : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤)) :
    (N : ℕ) → {d : ℕ} → Γ(tensorPowModule X L (d : ℤ), ⊤) → Prop
  | one : IsPow s 1 s
  | succ {N d : ℕ} {t : Γ(tensorPowModule X L (d : ℤ), ⊤)} :
      IsPow s N t → IsPow s (N + 1) (secMul L t s)

variable {L}

theorem IsPow.degree_eq {a N d : ℕ} {s : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t : Γ(tensorPowModule X L (d : ℤ), ⊤)} (h : IsPow L s N t) : d = a * N := by
  induction h with
  | one => simp
  | succ _ ih => rw [ih]; ring

theorem IsPow.pos {a N d : ℕ} {s : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t : Γ(tensorPowModule X L (d : ℤ), ⊤)} (h : IsPow L s N t) : 0 < N := by
  induction h with
  | one => exact Nat.one_pos
  | succ _ _ => exact Nat.succ_pos _

theorem IsPow.zeroSet_eq {a N d : ℕ} {s : Γ(tensorPowModule X L (a : ℤ), ⊤)}
    {t : Γ(tensorPowModule X L (d : ℤ), ⊤)} (h : IsPow L s N t) : zeroSet L t = zeroSet L s := by
  induction h with
  | one => rfl
  | succ _ ih => rw [zeroSet_secMul, ih, Set.union_self]

theorem exists_isPow {a : ℕ} (s : Γ(tensorPowModule X L (a : ℤ), ⊤)) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (d : ℕ) (t : Γ(tensorPowModule X L (d : ℤ), ⊤)), IsPow L s N t := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨a, s, IsPow.one⟩
  | succ N _ ih =>
    obtain ⟨d, t, ht⟩ := ih
    exact ⟨d + a, secMul L t s, ht.succ⟩

end KLOS.Link.LP

end
