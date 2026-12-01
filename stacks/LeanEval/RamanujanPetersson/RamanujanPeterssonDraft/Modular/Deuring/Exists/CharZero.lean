module

public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.JIntegral
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.ComplexEnd
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Valuation
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.GoodModel
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Reduction
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Bridge
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.HomRelation

set_option maxSynthPendingDepth 3

/-!
# Node EX-0: a CM curve reduced at a prime above `p`

For `t, c ∈ ℤ`, `q > 0` with `t² < 4q`, there is an algebraically closed field `κ` of
characteristic `p` and an elliptic curve over `κ` with an endomorphism `γ`,
`γ² - (t + 2c) γ + m = 0`, `m = c² + tc + q`. Route (sub-blueprint `blueprint/L10-CM.md`):
* over `ℂ`: the lattice `L = ℤπ + ℤ`, `π = (t + √(t² - 4q))/2`, its curve `E_L` (TauCeti
  uniformization) and `γ = π + c` acting by multiplication, a rational endomorphism
  (`CM.exists_rationalHom_cm`);
* `j(E_L)` is integral over `ℤ` (Kronecker, `CM.isIntegral_j_cmLattice`);
* a valuation subring `B ⊆ ℂ` with `j ∈ B`, `p ∈ 𝔪_B` (`CM.exists_valuationSubring_mem_charP`);
  its residue field `κ` is algebraically closed of characteristic `p`
  (`ValuationSubring.isAlgClosed_residueField'`); a model of `E_L` over `B` with unit
  discriminant (`CM.exists_goodModel`, `p ≥ 5`);
* reduction of `γ` with its relation (`CM.exists_reduced_rationalHom`), and the bridge to a TauCeti
  isogeny (`CM.exists_hom_pointMap_eq_of_isRationalHom`, `CM.hom_relation_of_pointMap`).
The hypothesis `p ∤ m` is not needed by this route.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Node EX-0.** -/
theorem exists_reduction_cm (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t c : ℤ) (q : ℕ)
    (ht : t ^ 2 < 4 * (q : ℤ)) (hm : ¬ (p : ℤ) ∣ c ^ 2 + t * c + q) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (_ : DecidableEq κ)
      (W : WeierstrassCurve κ) (_ : W.IsElliptic) (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (q : ℤ)) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
  classical
  -- over `ℂ`: the CM curve, its endomorphism `π + c`, and `j ∈ B`
  set E := (CM.cmLattice ht).weierstrassCurve
  obtain ⟨β, hβ, hrel⟩ := CM.exists_rationalHom_cm ht c
  have hjE : IsIntegral ℤ E.j := CM.isIntegral_j_cmLattice ht
  obtain ⟨B, hjB, hchar⟩ := CM.exists_valuationSubring_mem_charP p E.j hjE
  set v := B.valuation
  have hvB : v.valuationSubring = B := B.valuationSubring_valuation
  rw [← hvB] at hjB hchar
  -- the residue field `κ`
  have hκ : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    ValuationSubring.isAlgClosed_residueField' _
  have hp := (Fact.out : p.Prime)
  have h2 : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) p 2).not.mpr
      (fun h => by have := Nat.le_of_dvd two_pos h; omega)
    exact_mod_cast this
  have h3 : (3 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) p 3).not.mpr
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  -- a good model and the reduction of `β`
  obtain ⟨E₁, C, hC, hΔ⟩ := CM.exists_goodModel v.valuationSubring h2 h3 E hjB
  obtain ⟨W, hW, ν, hν, hνrel⟩ := CM.exists_reduced_rationalHom v E E₁ C hC hΔ hβ _ _ hrel
  -- the TauCeti endomorphism
  obtain ⟨f, hf⟩ := CM.exists_hom_pointMap_eq_of_isRationalHom W hν
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, hκ, hchar, inferInstance,
    W, hW, f, ?_⟩
  exact CM.hom_relation_of_pointMap f _ _ (fun P => by simpa only [hf] using hνrel P)

end RamanujanPetersson
