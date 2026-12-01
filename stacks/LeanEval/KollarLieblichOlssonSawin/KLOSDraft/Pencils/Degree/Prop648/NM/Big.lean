module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigEuler
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigBound
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.AmpleTwist
public import Mathlib.Analysis.Polynomial.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper

set_option maxSynthPendingDepth 3

/-!
# Nakai–Moishezon, bigness step (Lazarsfeld, Positivity I, Thm 1.3.1)

If `Y` is an integral projective `k`-scheme of dimension `n ≥ 1`, `L` is ample on every closed
subscheme of dimension `< n` and `(L^n·Y) > 0`, then `L^m` has a nonzero section for some `m ≥ 1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.NM.Big

open AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- The Euler characteristics `χ(L^m)` tend to infinity when `(L^n·Y) > 0`. -/
theorem exists_forall_lt_euler {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (n : ℕ) (hn : 1 ≤ n)
    (hdim : topologicalKrullDim Y = (n : WithBot ℕ∞)) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hpos : 0 < intersectionNumber k f (𝟙 Y) n hdim.le (fun _ => L)) (C : ℚ) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      C < ((@eulerCharacteristic k _ Y f _ (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))
        (SheafOfModules.isCoherent_of_isInvertible k f
          (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))) : ℤ) : ℚ) := by
  obtain ⟨p, hp, hpeval⟩ := exists_eulerPolynomial_tensorPower k f n hdim L
  have hcoeff := selfIntersectionNumber_eq_factorial_mul_coeff k f n hdim L p hp hpeval
  have hpos' : (0 : ℚ) < ((selfIntersectionNumber k f (𝟙 Y) n hdim.le L : ℤ) : ℚ) := by
    exact_mod_cast hpos
  have hfac : (0 : ℚ) < (n.factorial : ℚ) := by positivity
  have hcpos : 0 < p.coeff n := by
    rw [hcoeff] at hpos'
    exact (mul_pos_iff_of_pos_left hfac).1 hpos'
  have hdeg : p.degree = n := Polynomial.degree_eq_of_le_of_coeff_ne_zero hp hcpos.ne'
  have hnat : p.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hlt : 0 < p.degree := by rw [hdeg]; exact_mod_cast hn
  have hlc : 0 ≤ p.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hnat]; exact hcpos.le
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hlt hlc).comp
    (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨M₀, hM₀⟩ := (ht.eventually_gt_atTop C).exists_forall_of_atTop
  refine ⟨M₀, fun m hm => ?_⟩
  have := hM₀ m hm
  have h2 := hpeval (m : ℤ)
  rw [Int.cast_natCast] at h2
  rw [← h2]
  exact this

theorem exists_nonzero_section_aux2 {Y : Scheme.{u}} [IsIntegral Y]
    {k : Type u} [Field k] {g : Y ⟶ Spec (.of k)} [IsProper g]
    (n : ℕ) (hn : 1 ≤ n) (hdim : topologicalKrullDim Y = (n : WithBot ℕ∞)) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hind : ∀ {V : Scheme.{u}} (j : V ⟶ Y) [IsClosedImmersion j],
      topologicalKrullDim V < (n : WithBot ℕ∞) → Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj L))
    (hpos : 0 < intersectionNumber k g (𝟙 Y) n hdim.le (fun _ => L))
    (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    (tM : Γ(M, ⊤)) (htM : tM ≠ 0) (tP : Γ(KLOS.P648.AmpleTwist.tens L M, ⊤)) (htP : tP ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤), s ≠ 0 := by
  obtain ⟨DB, hDB, ⟨eB⟩⟩ := exists_divisor_of_section M tM htM
  obtain ⟨DA, hDA, ⟨eA⟩⟩ := exists_divisor_of_section (KLOS.P648.AmpleTwist.tens L M) tP htP
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hdA : topologicalKrullDim DA.subscheme ≤ (n' : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k g (𝟙 Y) n'
      hdim.le DA
  have hdB : topologicalKrullDim DB.subscheme ≤ (n' : WithBot ℕ∞) :=
    topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k g (𝟙 Y) n'
      hdim.le DB
  have hlt : (n' : WithBot ℕ∞) < ((n' + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.lt_succ_self n'
  have hampA := hind DA.subschemeι (lt_of_le_of_lt hdA hlt)
  have hampB := hind DB.subschemeι (lt_of_le_of_lt hdB hlt)
  have e := negativeTwist_tens_iso L M (KLOS.P648.AmpleTwist.tens L M) DA DB (Iso.refl _) eA eB
  obtain ⟨m₀, hm₀⟩ := finrank_cohomology_shift_eq g L DA DB hampA hampB e
  obtain ⟨C, hC⟩ := exists_euler_le_finrank_add g (n' + 1) m₀ hdim.le L hm₀
  obtain ⟨M₀, hM₀⟩ := exists_forall_lt_euler g (n' + 1) hn hdim L hpos (C : ℚ)
  set m := max (max m₀ M₀) 1 with hm
  have h1 := hM₀ m (by omega)
  have h2 := hC m (by omega)
  refine ⟨m, by omega, ?_⟩
  have h3 : (0 : ℤ) < (Module.finrank k (cohomologyOverField k g
      (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) 0) : ℤ) := by
    have : (C : ℚ) < ((Module.finrank k (cohomologyOverField k g
      (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) 0) : ℤ) : ℚ) + C := by
      refine lt_of_lt_of_le h1 ?_
      exact_mod_cast h2
    have : (0 : ℚ) < ((Module.finrank k (cohomologyOverField k g
      (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)) 0) : ℤ) : ℚ) := by linarith
    exact_mod_cast this
  have h5 := finrank_globalSectionsOverField k g (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))
  have h4 : 0 < Module.finrank k (globalSectionsOverField k g
      (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))) := by omega
  have : Nontrivial (globalSectionsOverField k g (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ))) :=
    Module.nontrivial_of_finrank_pos h4
  obtain ⟨x, hx⟩ := exists_ne (0 : globalSectionsOverField k g
    (tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ)))
  exact ⟨x, hx⟩

theorem exists_nonzero_section_main {Y : Scheme.{u}} [IsIntegral Y]
    {k : Type u} [Field k] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (hY : ∃ (A : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple Y A)
    (n : ℕ) (hn : 1 ≤ n) (hdim : topologicalKrullDim Y = (n : WithBot ℕ∞)) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hind : ∀ {V : Scheme.{u}} (j : V ⟶ Y) [IsClosedImmersion j],
      topologicalKrullDim V < (n : WithBot ℕ∞) → Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj L))
    (hpos : 0 < intersectionNumber k g (𝟙 Y) n hdim.le (fun _ => L)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Γ(tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤), s ≠ 0 := by
  obtain ⟨H, hHinv, hH⟩ := hY
  obtain ⟨a, ⟨tM, htM⟩, ⟨tP, htP⟩⟩ := exists_nonzero_sections_ample_twist (g := g) H hH L
  exact exists_nonzero_section_aux2 n hn hdim L hind hpos
    (tensorPower Y.presheaf Y.ringCatSheaf.2 H (a : ℤ)) tM htM tP htP

end KLOS.P648.NM.Big

namespace KLOS.P648.NM

open AlgebraicGeometry Order Classical

variable {k : Type u} [Field k]

/-- **Bigness step of Nakai–Moishezon (Lazarsfeld, Positivity I, Thm 1.3.1).**  Same statement as
`KLOS.P648.NM.exists_nonzero_section_tensorPower`, proved here without importing `NM.Facts`. -/
theorem exists_nonzero_section_tensorPower_aux {Y : Scheme.{u}} [IsIntegral Y] {g : Y ⟶ Spec (.of k)}
    [IsProper g] (hY : ∃ (A : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A),
      Scheme.Modules.IsAmple Y A)
    (n : ℕ) (hn : 1 ≤ n) (hdim : topologicalKrullDim Y = (n : WithBot ℕ∞)) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hind : ∀ {V : Scheme.{u}} (j : V ⟶ Y) [IsClosedImmersion j],
      topologicalKrullDim V < (n : WithBot ℕ∞) → Scheme.Modules.IsAmple V ((Scheme.Modules.pullback j).obj L))
    (hpos : 0 < intersectionNumber k g (𝟙 Y) n hdim.le (fun _ => L)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ s : Γ(Stacks.SheafOfModules.Invertible.tensorPower Y.presheaf Y.ringCatSheaf.2 L (m : ℤ), ⊤), s ≠ 0 :=
  Big.exists_nonzero_section_main hY n hn hdim L hind hpos

end KLOS.P648.NM

end
