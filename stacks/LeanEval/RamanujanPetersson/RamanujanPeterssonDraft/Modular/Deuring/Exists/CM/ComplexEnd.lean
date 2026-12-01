module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Lattice
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Complex.Multiplication

set_option maxSynthPendingDepth 3

/-!
# Node CM-C: the endomorphism `π + c` of `E_L` over `ℂ`

Multiplication by `a = π + c` maps `L = ℤπ + ℤ` into itself (`mul_mem_cmLattice`), so it is a
rational endomorphism `β` of `E_L(ℂ)` with `β (℘-point z) = ℘-point (a z)`
(`PeriodPair.exists_isRationalHom_mul`). Since `a² - (t + 2c) a + (c² + tc + q) = 0` (`cmPi_sq`)
and the `℘`-point map is an additive surjection (`PeriodPair.weierstrassPointHom`,
`PeriodPair.weierstrassPoint_surjective`), `β` satisfies the same relation on points.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

/-- **Node CM-C.** -/
theorem exists_rationalHom_cm {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) (c : ℤ) :
    ∃ β : (cmLattice ht).weierstrassCurve.toAffine.Point →+
        (cmLattice ht).weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom β ∧
        ∀ P, β (β P) - (t + 2 * c) • β P + (c ^ 2 + t * c + (q : ℤ)) • P = 0 := by
  set L := cmLattice ht
  obtain ⟨β, hβ, hβz⟩ := L.exists_isRationalHom_mul (α := cmPi t q + c) (by
    intro l hl
    have := mul_mem_cmLattice ht c 1 l hl
    simpa [add_comm] using this)
  refine ⟨β, hβ, fun P => ?_⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hsq := cmPi_sq ht
  have key : (cmPi t q + c) * ((cmPi t q + c) * z) - ((t + 2 * c : ℤ) : ℂ) * ((cmPi t q + c) * z) +
      ((c ^ 2 + t * c + (q : ℤ) : ℤ) : ℂ) * z = 0 := by
    push_cast; linear_combination z * hsq
  have hz : ∀ (n : ℤ) (w : ℂ), n • L.weierstrassPoint w = L.weierstrassPoint ((n : ℂ) * w) := by
    intro n w
    rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply, ← map_zsmul, zsmul_eq_mul]
  rw [hβz, hβz, hz, hz, ← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply,
    ← L.weierstrassPointHom_apply, ← map_sub, ← map_add, key, map_zero]

end RamanujanPetersson.CM
