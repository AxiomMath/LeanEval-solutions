module

public import LeanEval.Ore.Lie.ExcResidue.SSDatum
public import LeanEval.Ore.Lie.ExcResidue.E64Path
public import LeanEval.Ore.Lie.ExcResidue.E64Lev
public import LeanEval.Ore.Lie.ExcResidue.E64Inv
public import LeanEval.Ore.Lie.ExcResidue.E64Data
public import LeanEval.Ore.Lie.ExcResidue.E6FpfMain
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover6GF4Core

/-!
# E6(4): skeleton (sorried inputs) and the assembly of `commutatorSet (AdjointQuotient E6 K) = univ`

Data (x-rg-w2 Phase A): Levi = A5 path `nodeE6A5` (remove `α2`), `n = 6`;
level torus `e6lev ζ` acting on the radical grade `d` by `ζ ^ d`; source `S` = companion matrix of
`x⁶ + α² x³ + 1` over `F₄ = {0,1,α,α²}` (`e6S`), cyclic semisimple of order 15, real, `ω`-stable;
`ζ₀ = α`.  `K` is any field with four elements, identified with the table field `GF4` by `e`.
Proved here: the torus, the inverter, the reality of `S`, the assembly of the datum.
Sorried: the four fpf statements and the cover of `SL₆(4)` by `S · S`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall

variable {K : Type} [Field K]

/-- the source in `SL₆(GF4)` -/
@[expose] def e6SLgf4 : Matrix.SpecialLinearGroup (Fin 6) GF4 := ⟨e6S GF4.w, det_e6S_gf4⟩

/-- the reality element in `SL₆(GF4)` -/
@[expose] def e6ZLgf4 : Matrix.SpecialLinearGroup (Fin 6) GF4 := ⟨e6Zgf4, det_e6Z_gf4⟩

theorem e6_real_gf4 : e6ZLgf4 * e6SLgf4⁻¹ * e6ZLgf4⁻¹ = e6SLgf4 := by
  have h : e6ZLgf4 = e6SLgf4 * e6ZLgf4 * e6SLgf4 := Subtype.ext e6Z_eq_gf4
  calc e6ZLgf4 * e6SLgf4⁻¹ * e6ZLgf4⁻¹
      = (e6SLgf4 * e6ZLgf4 * e6SLgf4) * e6SLgf4⁻¹ * e6ZLgf4⁻¹ := by rw [← h]
    _ = e6SLgf4 := by group

theorem bitMat4_S6_eq : bitMat4 6 Cover6GF4.S = e6S GF4.w := by
  unfold Cover6GF4.S e6S
  decide +kernel

/-- **Cover** (fac0e429's GF4 pipeline): every element of `SL₆(4)` is a product of two conjugates of `S`. -/
theorem e6_cover_gf4 (A : Matrix.SpecialLinearGroup (Fin 6) GF4) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 6) GF4, A = P * e6SLgf4 * P⁻¹ * (Q * e6SLgf4 * Q⁻¹) := by
  obtain ⟨P, Q, h⟩ := e6_cover_core A
  have hS : (⟨bitMat4 6 Cover6GF4.S, S6_det⟩ : Matrix.SpecialLinearGroup (Fin 6) GF4) = e6SLgf4 :=
    Subtype.ext bitMat4_S6_eq
  rw [hS] at h
  exact ⟨P, Q, h⟩

section Skeleton

variable [Finite K] [CharP K 2]

/-- the source in `SL₆(K)` -/
@[expose] def e6SL (e : GF4 ≃+* K) : Matrix.SpecialLinearGroup (Fin 6) K :=
  Matrix.SpecialLinearGroup.map e.toRingHom e6SLgf4

variable {ε₀ : Fin 6 → Fin 6 → ℤ} {π : Matrix.SpecialLinearGroup (Fin 6) K →* ModGL Tag.E6 K}

theorem e6_real (e : GF4 ≃+* K) :
    ∃ Z : Matrix.SpecialLinearGroup (Fin 6) K, Z * (e6SL e)⁻¹ * Z⁻¹ = e6SL e := by
  refine ⟨Matrix.SpecialLinearGroup.map e.toRingHom e6ZLgf4, ?_⟩
  unfold e6SL
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, e6_real_gf4]

theorem e6_cov2 (e : GF4 ≃+* K) (A : Matrix.SpecialLinearGroup (Fin 6) K) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 6) K, A = P * e6SL e * P⁻¹ * (Q * e6SL e * Q⁻¹) := by
  obtain ⟨P, Q, h⟩ := e6_cover_gf4 (Matrix.SpecialLinearGroup.map e.symm.toRingHom A)
  refine ⟨Matrix.SpecialLinearGroup.map e.toRingHom P, Matrix.SpecialLinearGroup.map e.toRingHom Q, ?_⟩
  have := congrArg (Matrix.SpecialLinearGroup.map e.toRingHom) h
  have hA : Matrix.SpecialLinearGroup.map e.toRingHom
      (Matrix.SpecialLinearGroup.map e.symm.toRingHom A) = A := by
    apply Subtype.ext; ext i j; simp [Matrix.SpecialLinearGroup.map_apply_coe]
  rw [hA] at this
  simpa [e6SL, map_mul, map_inv] using this

/-- `S · S⁻¹` also covers: `S = Z S⁻¹ Z⁻¹` -/
theorem e6_cov1 (e : GF4 ≃+* K) (A : Matrix.SpecialLinearGroup (Fin 6) K) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 6) K,
      A = P * e6SL e * P⁻¹ * (Q * (e6SL e) ^ (-1 : ℤ) * Q⁻¹) := by
  obtain ⟨Z, hZ⟩ := e6_real e
  obtain ⟨P, Q, h⟩ := e6_cov2 e A
  refine ⟨P, Q * Z, ?_⟩
  rw [h, zpow_neg, zpow_one]
  congr 1
  have : e6SL e = Z * (e6SL e)⁻¹ * Z⁻¹ := hZ.symm
  calc Q * e6SL e * Q⁻¹ = Q * (Z * (e6SL e)⁻¹ * Z⁻¹) * Q⁻¹ := by rw [← this]
    _ = Q * Z * (e6SL e)⁻¹ * (Q * Z)⁻¹ := by group

theorem e6SL_val (e : GF4 ≃+* K) :
    ((e6SL e : Matrix.SpecialLinearGroup (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) = E6Smat (e GF4.w) := by
  have h0 : ((e6SLgf4 : Matrix.SpecialLinearGroup (Fin 6) GF4) : Matrix (Fin 6) (Fin 6) GF4) =
      e6S GF4.w := rfl
  ext i j
  unfold e6SL
  rw [Matrix.SpecialLinearGroup.map_apply_coe, h0]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, E6Smat, e6S, Matrix.of_apply]
  split_ifs <;> simp [map_pow]

theorem e6_hα (e : GF4 ≃+* K) : (e GF4.w) ^ 2 + e GF4.w + 1 = 0 := by
  have h : GF4.w ^ 2 + GF4.w + 1 = (0 : GF4) := by decide
  have := congrArg e h
  simpa [map_add, map_pow] using this

/-- fpf on the opposite radical of `α · πS` (`ζ₀ = α`) -/
theorem e6_fpf1_opp (e : GF4 ≃+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) (ζ₀ : Kˣ)
    (hζ₀ : ζ₀ ≠ 1) :
    ∀ y ∈ oppRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K ζ₀ * π (e6SL e)) * y = y * (e6lev K ζ₀ * π (e6SL e)) → y = 1 :=
  e6_fpf_opp (by rw [← Nat.card_congr e.toEquiv, GF4.natCard_eq]) hπ _ (e6_hα e) _ (e6SL_val e) ζ₀ hζ₀

theorem e6_fpf1_rad (e : GF4 ≃+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) (ζ₀ : Kˣ)
    (hζ₀ : ζ₀ ≠ 1) :
    ∀ y ∈ parabolicRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K ζ₀⁻¹ * (π (e6SL e)) ^ (-1 : ℤ)) * y =
        y * (e6lev K ζ₀⁻¹ * (π (e6SL e)) ^ (-1 : ℤ)) → y = 1 :=
  e6_fpf_rad_inv (by rw [← Nat.card_congr e.toEquiv, GF4.natCard_eq]) hπ _ (e6_hα e) _
    (e6SL_val e) ζ₀ hζ₀

theorem e6_fpf2_opp (e : GF4 ≃+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) (ζ : Kˣ) (hζ : ζ ≠ 1) :
    ∀ y ∈ oppRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K (ζ ^ 2) * π (e6SL e)) * y = y * (e6lev K (ζ ^ 2) * π (e6SL e)) → y = 1 := by
  have hK : Nat.card K = 4 := by rw [← Nat.card_congr e.toEquiv, GF4.natCard_eq]
  exact e6_fpf_opp hK hπ _ (e6_hα e) _ (e6SL_val e) (ζ ^ 2) (units_ne_one_pow hK hζ 2 (by norm_num) le_rfl)

theorem e6_fpf2_rad (e : GF4 ≃+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) (ζ : Kˣ) (hζ : ζ ≠ 1) :
    ∀ y ∈ parabolicRadical Tag.E6 K (pathSet nodeE6A5),
      (e6lev K (ζ ^ 2) * π (e6SL e)) * y = y * (e6lev K (ζ ^ 2) * π (e6SL e)) → y = 1 := by
  have hK : Nat.card K = 4 := by rw [← Nat.card_congr e.toEquiv, GF4.natCard_eq]
  exact e6_fpf_rad hK hπ _ (e6_hα e) _ (e6SL_val e) (ζ ^ 2) (units_ne_one_pow hK hζ 2 (by norm_num) le_rfl)

/-- the `SourceSpec` of `S` (assembled from the pieces above) -/
theorem e6_sourceSpec (e : GF4 ≃+* K) (hπ : PathHomSpec nodeE6A5 ε₀ π) :
    ∃ (S : Matrix.SpecialLinearGroup (Fin 6) K) (ζ₀ : Kˣ),
      SourceSpec (pathSet nodeE6A5) π (e6lev K) S ζ₀ := by
  obtain ⟨Z, hZ⟩ := e6_real e
  have hw : (e GF4.w : K) ≠ 0 := by
    intro h; have := e.injective (h.trans (map_zero e).symm); exact absurd this (by decide)
  have hw1 : (e GF4.w : K) ≠ 1 := by
    intro h; have := e.injective (h.trans (map_one e).symm); exact absurd this (by decide)
  let ζ₀ : Kˣ := Units.mk0 (e GF4.w) hw
  have hζ₀1 : ζ₀ ≠ 1 := fun h => hw1 (by simpa [ζ₀] using congrArg Units.val h)
  refine ⟨e6SL e, ζ₀, ⟨?_, ?_, ?_, e6_cov1 e, ?_, ?_, ?_, e6_cov2 e⟩⟩
  · intro h
    exact hw1 (by simpa [ζ₀] using congrArg Units.val h)
  · exact e6_fpf1_opp e hπ ζ₀ hζ₀1
  · exact e6_fpf1_rad e hπ ζ₀ hζ₀1
  · intro ζ hζ; exact e6_fpf2_opp e hπ ζ hζ
  · intro ζ hζ; exact e6_fpf2_rad e hπ ζ hζ
  · intro ζ hζ; exact e6_inverter hπ _ Z hZ (ζ ^ 2)

theorem e6_adjointQuotient_four (e : GF4 ≃+* K) :
    commutatorSet (AdjointQuotient Tag.E6 K) = Set.univ := by
  classical
  have hK : Nat.card K = 4 := by
    rw [← Nat.card_congr e.toEquiv, GF4.natCard_eq]
  obtain ⟨ε₀, π, hπ⟩ := exists_pathHom_E6A5 (K := K)
  obtain ⟨S, ζ₀, hS⟩ := e6_sourceSpec e hπ
  exact ss_adjointQuotient isPath_E6A5 pathRootsOK_E6A5 hπ hK (e6lev K) e6lev_mem e6lev_mul
    e6lev_one e6lev_act (e6_hsplit hK hπ) S ζ₀ hS

end Skeleton

end CFSG.LeanEval.Ore.ExcResidue
