module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.PB.Lang
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.PB.Natural
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic

set_option maxSynthPendingDepth 3

/-!
# Descent of a purely inseparable endomorphism to the `F_q`-structure

Let `κ` be algebraically closed of characteristic `p`, `W/κ` elliptic and `φ` a purely inseparable
endomorphism of degree `q = pⁿ`.  Writing `φ = λ ∘ F^n` with `λ` an isomorphism, Lang's theorem for
the group of changes of variables gives `β` with `β^σ = β λ`; then `V = β • W` satisfies `V^σ = V`
and `β φ β⁻¹` is the relative Frobenius of `V`, composed with an identity.
-/

@[expose] public section

namespace RamanujanPetersson.PB

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

variable {κ : Type*} [Field κ] [IsAlgClosed κ] (p : ℕ) [ExpChar κ p]

theorem exists_descent (n : ℕ) (hn : 1 ≤ n) (hp : 1 < p)
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : Isogeny W W)
    (hsep : φ.separableDegree = 1) (hdeg : φ.degree = p ^ n) :
    ∃ (C : VariableChange κ) (V : WeierstrassCurve κ) (hC : C • W = V) (hC' : C⁻¹ • V = W)
      (h1 : (1 : VariableChange κ) • V.map (iterateFrobenius κ p n) = V),
      (variableChangeIsogeny C hC).comp (φ.comp (variableChangeIsogeny C⁻¹ hC')) =
        (variableChangeIsogeny 1 h1).comp (iterateRelativeFrobeniusIsogeny p V n) := by
  set σ := iterateFrobenius κ p n with hσdef
  have hins : φ.inseparableDegree = p ^ n := by
    have := separableDegree_mul_inseparableDegree φ
    rw [hsep, one_mul, hdeg] at this
    exact this
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  haveI := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins hχ
  have hχdeg : χ.degree = 1 := by
    rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hsep]
  haveI : (W.map σ).IsElliptic := inferInstance
  obtain ⟨Cl, hl, hχe⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  obtain ⟨β, hβ⟩ := exists_map_eq_mul σ (p ^ n) (Nat.one_lt_pow (by omega) hp)
    (fun x => iterateFrobenius_def p n x) Cl
  have hV : (β • W).map σ = β • W := by
    rw [← map_variableChange, hβ, mul_smul, hl]
  have hC' : β⁻¹ • (β • W) = W := inv_smul_smul β W
  have h1 : (1 : VariableChange κ) • (β • W).map σ = β • W := by rw [one_smul]; exact hV
  refine ⟨β, β • W, rfl, hC', h1, ?_⟩
  have hsub : φ = (variableChangeIsogeny Cl hl).comp (iterateRelativeFrobeniusIsogeny p W n) := by
    rw [hχe]; exact hχ.symm
  have hnat := iterateRelativeFrobeniusIsogeny_comp p (variableChangeIsogeny β⁻¹ hC') n
  have hmap : (β⁻¹).map σ • (β • W).map σ = W.map σ := by
    rw [map_variableChange, hC']
  rw [map_variableChangeIsogeny σ β⁻¹ hC' hmap] at hnat
  rw [hsub, Isogeny.comp_assoc, hnat, ← Isogeny.comp_assoc,
    ← Isogeny.comp_assoc, variableChangeIsogeny_comp, variableChangeIsogeny_comp]
  have hg : β * Cl * (β⁻¹).map σ = 1 := by
    have : (β⁻¹).map σ = (β.map σ)⁻¹ := map_inv (VariableChange.mapHom σ) β
    rw [this, hβ]; group
  congr 1
  exact (variableChangeIsogeny_inj _ _ _ h1).2 hg

end RamanujanPetersson.PB
