module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.InvariantLine
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementDegree
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteFieldFrobeniusDense
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# NS-a (V3a): a geometrically stable line splits the trace into two characters

If `L ⊆ ℚ_ℓ²` is stable under the geometric fundamental group `ker (π₁(U) → Gal(𝔽̄_p/𝔽_p))`, then
after a
finite coefficient extension `E/ℚ_ℓ` and passing to a subgroup `H` of index `m ∈ {1,2}` (containing
`F_y^k` whenever `m ∣ deg y · k`), `σ|_H` has a stable line, and
`charpoly σ(g) = (X − κ_K g)(X − κ_Q g)`
for continuous characters `κ_K, κ_Q : H → Eˣ` (action on the line and on the quotient).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Polynomial

namespace DirichletWeylBound.CharSum.NoStableLine

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f] (x : GeometricPoint U)
  (ℓ : ℕ) [Fact ℓ.Prime]

section Core

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- Continuity of the matrix entries of a representation continuous after restriction of scalars
along the singleton basis. -/
lemma continuous_entry_of_restrictScalarsRep
    {σ : Γ →* GL (Fin 2) ℚ_[ℓ]}
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (i j : Fin 2) : Continuous fun g => ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2)
        ℚ_[ℓ]) i j := by
  have h1 : Continuous fun g => ((restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ g :
      GL (Fin (2 * 1)) ℚ_[ℓ]) : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ_[ℓ]) :=
    (Units.continuous_val (M := Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℚ_[ℓ])).comp hσ
  have h := h1.matrix_elem (finProdFinEquiv (i, (0 : Fin 1))) (finProdFinEquiv (j, (0 : Fin 1)))
  refine h.congr fun g => ?_
  show (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ g).val _ _ = _
  rw [restrictScalarsRep_val, restrictScalarsMatrix_apply]
  simp [Algebra.leftMulMatrix_eq_repr_mul]

lemma continuous_toHomUnits {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {E : Type*} [Field E] [TopologicalSpace E] (A : H →* E) (hA : Continuous A) :
    Continuous A.toHomUnits := by
  rw [Units.continuous_iff]
  refine ⟨hA, ?_⟩
  have : (fun x => (↑((A.toHomUnits x)⁻¹) : E)) = fun x => A x⁻¹ := by
    ext x; simp [← map_inv]
  rw [this]
  exact hA.comp continuous_inv

/-- A `2 × 2` matrix with an eigenvector has the corresponding quadratic characteristic
polynomial. -/
lemma charpoly_eq_of_mulVec_eq {E : Type*} [Field E] (M : Matrix (Fin 2) (Fin 2) E) (v : Fin 2 → E)
    (hv : v ≠ 0) (a : E) (h : M.mulVec v = a • v) (hd : M.det ≠ 0) :
    a ≠ 0 ∧ M.charpoly = (Polynomial.X - C a) * (Polynomial.X - C (M.det / a)) := by
  have hz : (M - a • (1 : Matrix (Fin 2) (Fin 2) E)).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hdet : (M - a • (1 : Matrix (Fin 2) (Fin 2) E)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hz⟩
  have ha : a ≠ 0 := by
    rintro rfl
    apply hd
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, by simpa using h⟩
  refine ⟨ha, ?_⟩
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    smul_eq_mul, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    mul_one, mul_zero, sub_zero, one_ne_zero] at hdet
  rw [Matrix.charpoly_fin_two]
  have htr : M.trace = a + M.det / a := by
    field_simp
    rw [Matrix.det_fin_two, Matrix.trace_fin_two] at *
    linear_combination (-1) * hdet
  have hb : a * (M.det / a) = M.det := by field_simp
  have hC : C M.det = C a * C (M.det / a) := by rw [← map_mul, hb]
  rw [htr, hC, map_add]
  ring

/-- **Core of NS-a.**  If `v ≠ 0` is an eigenvector (over `E`) of all `σ g`, `g ∈ H`, then the
characteristic polynomial of `σ g` splits as `(X - κ_K g)(X - κ_Q g)` with continuous characters
`κ_K, κ_Q : H →* Eˣ`. -/
lemma exists_characters_of_eigenvector {E : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    (σ : Γ →* GL (Fin 2) ℚ_[ℓ])
    (hent : ∀ i j, Continuous fun g => ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i
        j)
    (H : Subgroup Γ) (v : Fin 2 → E) (hv : v ≠ 0)
    (heig : ∀ g ∈ H, ∃ c : E,
      (((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map (algebraMap ℚ_[ℓ] E)).mulVec v
        = c • v) :
    ∃ κK κQ : H →* Eˣ, Continuous κK ∧ Continuous κQ ∧
      (∀ g : H, (((σ (g : Γ) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly).map
          (algebraMap ℚ_[ℓ] E) =
        (Polynomial.X - C ((κK g : Eˣ) : E)) * (Polynomial.X - C ((κQ g : Eˣ) : E))) ∧
      ∀ g : H,
        (((σ (g : Γ) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
          (algebraMap ℚ_[ℓ] E)).mulVec v = ((κK g : Eˣ) : E) • v ∧
        ((κK g : Eˣ) : E) * ((κQ g : Eˣ) : E) =
          algebraMap ℚ_[ℓ] E (((σ (g : Γ) : GL (Fin 2) ℚ_[ℓ]) :
            Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det) := by
  classical
  let Mx : Γ →* Matrix (Fin 2) (Fin 2) E :=
    (RingHom.mapMatrix (algebraMap ℚ_[ℓ] E)).toMonoidHom.comp
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) ℚ_[ℓ])).comp σ)
  have hMx : ∀ g i j, Mx g i j = algebraMap ℚ_[ℓ] E
      (((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j) := fun _ _ _ => rfl
  have hMxc : ∀ i j, Continuous fun g => Mx g i j := fun i j => by
    simp only [hMx]; exact (continuous_algebraMap ℚ_[ℓ] E).comp (hent i j)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv (funext hcon)
  let a₀ : Γ → E := fun g => (Mx g).mulVec v i₀ / v i₀
  have ha₀c : Continuous a₀ := by
    refine Continuous.div_const ?_ _
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => (hMxc i₀ j).mul continuous_const
  have ha₀ : ∀ g ∈ H, (Mx g).mulVec v = a₀ g • v := by
    intro g hg
    obtain ⟨c, hc⟩ := heig g hg
    have : a₀ g = c := by
      simp only [a₀]
      have : (Mx g).mulVec v = c • v := hc
      rw [this]; simp [hi₀]
    rw [this]; exact hc
  have hmul : ∀ g h : H, a₀ ((g * h : H) : Γ) = a₀ g * a₀ h := by
    intro g h
    have e : (Mx ((g * h : H) : Γ)).mulVec v = (a₀ g * a₀ h) • v := by
      rw [Subgroup.coe_mul, map_mul, ← Matrix.mulVec_mulVec, ha₀ h h.2, Matrix.mulVec_smul,
        ha₀ g g.2, smul_smul, mul_comm]
    have : a₀ ((g * h : H) : Γ) = (Mx ((g * h : H) : Γ)).mulVec v i₀ / v i₀ := rfl
    rw [this, e]; simp [hi₀]
  have hone : a₀ ((1 : H) : Γ) = 1 := by
    show (Mx 1).mulVec v i₀ / v i₀ = 1
    rw [map_one Mx, Matrix.one_mulVec]; exact div_self hi₀
  let A : H →* E := { toFun := fun g => a₀ g, map_one' := hone, map_mul' := hmul }
  have hAc : Continuous A := ha₀c.comp continuous_subtype_val
  have hA0 : ∀ g, A g ≠ 0 := fun g h0 => by
    have := map_mul A g g⁻¹
    rw [h0, zero_mul, mul_inv_cancel, map_one] at this
    exact one_ne_zero this
  let Dm : H →* E :=
    (Matrix.detMonoidHom (n := Fin 2) (R := E)).comp (Mx.comp H.subtype)
  have hDc : Continuous Dm := by
    have : ∀ g : H, Dm g = (Mx g) 0 0 * (Mx g) 1 1 - (Mx g) 0 1 * (Mx g) 1 0 := fun g => by
      simp [Dm, Matrix.det_fin_two]
    have h2 : Continuous fun g : H => (Mx g) 0 0 * (Mx g) 1 1 - (Mx g) 0 1 * (Mx g) 1 0 :=
      (((hMxc 0 0).comp continuous_subtype_val).mul ((hMxc 1 1).comp continuous_subtype_val)).sub
        (((hMxc 0 1).comp continuous_subtype_val).mul ((hMxc 1 0).comp continuous_subtype_val))
    exact h2.congr fun g => (this g).symm
  have hD0 : ∀ g, Dm g ≠ 0 := fun g h0 => by
    have := map_mul Dm g g⁻¹
    rw [h0, zero_mul, mul_inv_cancel, map_one] at this
    exact one_ne_zero this
  let B : H →* E :=
    { toFun := fun g => Dm g * (A g)⁻¹
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, mul_inv]; ring }
  have hBc : Continuous B := by
    have : ∀ g, B g = Dm g * (A g)⁻¹ := fun g => rfl
    exact (hDc.mul (hAc.inv₀ hA0)).congr fun g => (this g).symm
  refine ⟨A.toHomUnits, B.toHomUnits, continuous_toHomUnits A hAc, continuous_toHomUnits B hBc,
    ?_, fun g => ?_⟩
  swap
  · refine ⟨ha₀ g g.2, ?_⟩
    have hdet : Dm g = algebraMap ℚ_[ℓ] E (((σ (g : Γ) : GL (Fin 2) ℚ_[ℓ]) :
        Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det) := by
      change (Mx (g : Γ)).det = _
      exact (RingHom.map_det (algebraMap ℚ_[ℓ] E) _).symm
    rw [← hdet]
    have h0 : A g ≠ 0 := hA0 g
    have hB : B g = Dm g * (A g)⁻¹ := rfl
    simp only [MonoidHom.coe_toHomUnits]
    rw [hB]
    field_simp
  intro g
  have hM : ((σ (g : Γ) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly.map
      (algebraMap ℚ_[ℓ] E) = (Mx g).charpoly := by
    rw [← Matrix.charpoly_map]; rfl
  rw [hM]
  obtain ⟨-, hc⟩ := charpoly_eq_of_mulVec_eq (Mx g) v hv (a₀ g) (ha₀ g g.2) (hD0 g)
  rw [hc]
  simp [A, B, Dm, div_eq_mul_inv]

/-- `w` is proportional to `v ≠ 0` in `E²` iff the cross product vanishes. -/
lemma exists_smul_iff {E : Type*} [Field E] (v w : Fin 2 → E) (hv : v ≠ 0) :
    (∃ c : E, w = c • v) ↔ w 0 * v 1 = w 1 * v 0 := by
  constructor
  · rintro ⟨c, rfl⟩; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
      refine ⟨w 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp only [h0, mul_zero] at h
        have : w 0 * v 1 = 0 := h
        simp [h0, (mul_eq_zero.mp this).resolve_right h1]
      · simp [h1]
    · refine ⟨w 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination (-1) * h

/-- If `N ⊔ ⟨φ⟩` is dense, `N` acts by scalars and `v` is an eigenvector of `φ`, then `v` is an
eigenvector of every `σ g` (the set of such `g` is a closed subgroup). -/
lemma eigenvector_of_dense {E : Type*} [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    (σ : Γ →* GL (Fin 2) ℚ_[ℓ])
    (hent : ∀ i j, Continuous fun g => ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i
        j)
    (N : Subgroup Γ) (φ : Γ) (hdense : Dense ((N ⊔ Subgroup.zpowers φ : Subgroup Γ) : Set Γ))
    (hscal : ∀ n ∈ N, ∃ c : ℚ_[ℓ],
      ((σ n : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) = c • 1)
    (v : Fin 2 → E) (hv : v ≠ 0)
    (hφ : ∃ c : E, (((σ φ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
      (algebraMap ℚ_[ℓ] E)).mulVec v = c • v) (g : Γ) :
    ∃ c : E, (((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
      (algebraMap ℚ_[ℓ] E)).mulVec v = c • v := by
  let Mx : Γ →* Matrix (Fin 2) (Fin 2) E :=
    (RingHom.mapMatrix (algebraMap ℚ_[ℓ] E)).toMonoidHom.comp
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) ℚ_[ℓ])).comp σ)
  have hMx : ∀ g, Mx g = ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
      (algebraMap ℚ_[ℓ] E) := fun _ => rfl
  have hMxc : ∀ i j, Continuous fun g => Mx g i j := fun i j => by
    simp only [hMx, Matrix.map_apply]; exact (continuous_algebraMap ℚ_[ℓ] E).comp (hent i j)
  simp only [← hMx] at hφ ⊢
  let S : Subgroup Γ :=
    { carrier := {g | ∃ c : E, (Mx g).mulVec v = c • v}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c * d, ?_⟩
        rw [map_mul, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, hc, smul_smul, mul_comm]
      inv_mem' := by
        rintro a ⟨c, hc⟩
        have hinv : (Mx a⁻¹ * Mx a).mulVec v = v := by
          rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [zero_smul] at hc
          rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_zero] at hinv
          exact hv hinv.symm
        refine ⟨c⁻¹, ?_⟩
        rw [← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul] at hinv
        calc (Mx a⁻¹).mulVec v = c⁻¹ • (c • (Mx a⁻¹).mulVec v) := by
              rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = c⁻¹ • v := by rw [hinv] }
  have hclosed : IsClosed (S : Set Γ) := by
    have hset : (S : Set Γ) = {g | (Mx g).mulVec v 0 * v 1 = (Mx g).mulVec v 1 * v 0} := by
      ext g
      exact exists_smul_iff v _ hv
    rw [hset]
    refine isClosed_eq ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum _ fun j _ => (hMxc 0 j).mul continuous_const).mul continuous_const
    · simp only [Matrix.mulVec, dotProduct]
      exact (continuous_finsetSum _ fun j _ => (hMxc 1 j).mul continuous_const).mul continuous_const
  have hsub : ((N ⊔ Subgroup.zpowers φ : Subgroup Γ) : Set Γ) ⊆ S := by
    have : N ⊔ Subgroup.zpowers φ ≤ S := by
      refine sup_le (fun n hn => ?_) ((Subgroup.zpowers_le).mpr hφ)
      obtain ⟨c, hc⟩ := hscal n hn
      refine ⟨algebraMap ℚ_[ℓ] E c, ?_⟩
      rw [hMx, hc]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
    exact this
  have hall : (S : Set Γ) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hdense.closure_eq]
    exact closure_minimal hsub hclosed
  have : g ∈ (S : Set Γ) := hall ▸ Set.mem_univ g
  exact this

/-- Swap lemma for `2 × 2` matrices: if `Mh` and `Mh' = Mg Mh Mg⁻¹` have the common eigenvector `v`
(eigenvalues `a`, `a'`) which `Mg` does not preserve, with `a b = det Mh`, `a' b' = det Mh'`,
then `b' = a` and `a' = b`. -/
lemma swap_aux {F : Type*} [Field F] (Mg Mh Mh' : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F)
    (hv : v ≠ 0) (hw : ¬ ∃ c : F, Mg.mulVec v = c • v) (hconj : Mh' * Mg = Mg * Mh)
    (hdg : Mg.det ≠ 0) (hdh0 : Mh.det ≠ 0) (a b a' b' : F)
    (hh : Mh.mulVec v = a • v) (hh' : Mh'.mulVec v = a' • v)
    (hdh : a * b = Mh.det) (hdh' : a' * b' = Mh'.det) : b' = a ∧ a' = b := by
  have hdet : Mh'.det = Mh.det := by
    have := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Mg.det)] at this
    exact mul_right_cancel₀ hdg (by linear_combination this)
  set w := Mg.mulVec v with hwdef
  have hw' : Mh'.mulVec w = a • w := by
    rw [hwdef, Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, hh, Matrix.mulVec_smul]
  have hP : w 0 * v 1 ≠ w 1 * v 0 := fun h => hw ((exists_smul_iff v w hv).mpr h)
  let P : Matrix (Fin 2) (Fin 2) F := !![v 0, w 0; v 1, w 1]
  have hPdet : P.det ≠ 0 := by
    simp only [P, Matrix.det_fin_two_of]
    intro h; apply hP; linear_combination (-1) * h
  have e1 : ∀ i, Mh' i 0 * v 0 + Mh' i 1 * v 1 = a' * v i := fun i => by
    have := congrFun hh' i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have e2 : ∀ i, Mh' i 0 * w 0 + Mh' i 1 * w 1 = a * w i := fun i => by
    have := congrFun hw' i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hM : Mh' * P = P * Matrix.diagonal ![a', a] := by
    ext i j
    fin_cases j
    · have := e1 i
      fin_cases i <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at this ⊢ <;>
        linear_combination this
    · have := e2 i
      fin_cases i <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at this ⊢ <;>
        linear_combination this
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm P.det] at hd
  have hd' : Mh'.det = a' * a := by
    simpa [Fin.prod_univ_two] using mul_right_cancel₀ hPdet hd
  have ha : a ≠ 0 := fun h => hdh0 (by rw [← hdh, h, zero_mul])
  have ha' : a' ≠ 0 := fun h => by
    rw [hd', h, zero_mul] at hdet; exact hdh0 hdet.symm
  rw [hdet] at hdh' hd'
  constructor
  · exact mul_left_cancel₀ ha' (hdh'.trans hd')
  · exact mul_right_cancel₀ ha (by rw [← hd', ← hdh]; ring)

end Core

/-- **(NS-a)** Splitting of the trace along a geometrically stable line.

Proof sketch.  `N = ker` is normal in `Γ = π₁(U,x)`, and `N` stabilises `L`.  By
`InvariantLine.exists_stable_line_of_normal` either some subgroup `Γ' ⊇ N` of index `≤ 2`
stabilises a
line (take `m = |Γ/Γ'|`, `E = ℚ_ℓ`; `H = Γ'`; `κ_K, κ_Q` from
`exists_characters_trace_of_stable_line`; continuity: they are matrix coefficients of the continuous
`σ` in a basis adapted to `L`), or `N` acts by scalars; then `σ(Γ)` is topologically generated by
the
scalars and `σ(F)` for one Frobenius `F`; take `E` the splitting field of the charpoly of `σ(F)`
(`m = 1`, `H = ⊤`) and the eigenline of `σ(F)`, which is stable under all of `σ(Γ)`.
**swap clause (sorried leaf, index-two branch).** The returned `Γ'` must be chosen so that, if
`Γ'.index = 2`, `L'` is *not* stable under `Γ` (else take `Γ' = ⊤`, index one): then `V = L' ⊕ gL'`
for `g ∉ Γ'`, `ghg⁻¹` acts on `gL' ≅ V/L'` by `κ_K(h)`, hence `κ_Q(ghg⁻¹) = κ_K(h)` and (comparing
traces) `κ_K(ghg⁻¹) = κ_Q(h)`.
`F_y^k ∈ H` when `m ∣ deg y · k`: `F_y` maps to `Frob^{deg y}` in `Gal`
(`exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv`), and `H ⊇ N` is the preimage of the
index-`m` subgroup.  The extra hypothesis `ConnectedSpace` of the base change to `𝔽̄_p` (geometric
connectedness) gives
the surjectivity `π₁(U) → Gal`, without which the index-2 clause fails.  `ι'` exists since `E/ℚ_ℓ`
is algebraic and `ℂ` algebraically closed
(`IsAlgClosed.lift`). -/
theorem exists_splitting_of_stableLine
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))]
    (ι : ℚ_[ℓ] →+* ℂ)
    (σ : EtaleFundamentalGroup U x →* GL (Fin 2) ℚ_[ℓ])
    (hσ : Continuous (restrictScalarsRep (Module.Basis.singleton (Fin 1) ℚ_[ℓ]) σ))
    (L : Submodule ℚ_[ℓ] (Fin 2 → ℚ_[ℓ])) (hL : Module.finrank ℚ_[ℓ] L = 1)
    (hstab : ∀ h ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, ∀ w ∈ L,
      matrixRepresentation σ h w ∈ L) :
    ∃ (m : ℕ) (E : Type) (_ : NormedField E) (_ : NormedAlgebra ℚ_[ℓ] E)
      (_ : FiniteDimensional ℚ_[ℓ] E) (ι' : E →+* ℂ)
      (_ : ∀ q, ι' (algebraMap ℚ_[ℓ] E q) = ι q)
      (H : Subgroup (EtaleFundamentalGroup U x)) (κK κQ : H →* Eˣ),
      (m = 1 ∨ m = 2) ∧ (etaleFundamentalGroupMap f
          x).toMonoidHom.ker ≤ H ∧ H.index = m ∧ Continuous κK ∧ Continuous κQ ∧
      (∀ (y : closedPoints U) (k : ℕ), m ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f x y ^ k ∈ H) ∧
      (∀ g : H, (((σ (g : EtaleFundamentalGroup U x) : GL (Fin 2) ℚ_[ℓ]) :
          Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly).map (algebraMap ℚ_[ℓ] E) =
        (Polynomial.X - C ((κK g : Eˣ) : E)) * (Polynomial.X - C ((κQ g : Eˣ) : E))) ∧
      -- if `H` has index two, conjugation by `g ∉ H` swaps the two constituents
      ∀ (g h : EtaleFundamentalGroup U x) (_ : g ∉ H) (hh : h ∈ H) (hh' : g * h * g⁻¹ ∈ H),
        κK ⟨g * h * g⁻¹, hh'⟩ = κQ ⟨h, hh⟩ ∧ κQ ⟨g * h * g⁻¹, hh'⟩ = κK ⟨h, hh⟩ := by
  classical
  have hcard : Fintype.card (ZMod p) = p ^ 1 := by simp [ZMod.card]
  obtain ⟨φ, hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p 1 hcard f x
    (AlgebraicClosure (ZMod p))
  have hent := continuous_entry_of_restrictScalarsRep ℓ hσ
  set N := (etaleFundamentalGroupMap f x).toMonoidHom.ker with hN
  have hV : Module.finrank ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) = 2 := by simp
  have hNstab : ∃ L : Submodule ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]), Module.finrank ℚ_[ℓ] L = 1 ∧
      ∀ n ∈ N, L.map (matrixRepresentation σ n) ≤ L :=
    ⟨L, hL, fun n hn => by rintro _ ⟨w, hw, rfl⟩; exact hstab n hn w hw⟩
  -- Frobenius elements lie in `Γ'` whenever the index divides `deg y * k`
  have hFrob : ∀ (Γ' : Subgroup (EtaleFundamentalGroup U x)) [Γ'.Normal], N ≤ Γ' →
      ∀ (y : closedPoints U) (k : ℕ), Γ'.index ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f x y ^ k ∈ Γ' := by
    intro Γ' _ hNΓ' y k hk
    haveI := finite_residueField f y.1 y.2
    set d := residueDegree f y.1
    have h0 : (φ ^ d)⁻¹ * geometricFrobeniusFamily f x y ∈ N :=
      inv_pow_mul_geometricFrobeniusFamily_mem_ker p 1 hcard f x y φ hφ
    have e : (etaleFundamentalGroupMap f x).toMonoidHom (geometricFrobeniusFamily f x y) =
        (etaleFundamentalGroupMap f x).toMonoidHom (φ ^ d) := by
      rw [hN, MonoidHom.mem_ker, map_mul, map_inv] at h0
      exact (inv_mul_eq_one.mp h0).symm
    have h1 : (φ ^ (d * k))⁻¹ * geometricFrobeniusFamily f x y ^ k ∈ N := by
      rw [hN, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, e, map_pow, ← pow_mul,
        inv_mul_cancel]
    have h2 : φ ^ (d * k) ∈ Γ' := by
      obtain ⟨t, ht⟩ := hk
      rw [ht, pow_mul]
      exact pow_mem (Subgroup.pow_index_mem Γ' φ) t
    have := Γ'.mul_mem h2 (hNΓ' h1)
    simpa using this
  rcases exists_stable_line_of_normal hV (matrixRepresentation σ) N hNstab with hscal |
      ⟨Γ', hNΓ', hidx, L', hL', hstab', hns⟩
  · -- `N` acts by scalars
    have hscalMat : ∀ n ∈ N, ∃ c : ℚ_[ℓ],
        ((σ n : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) = c • 1 := by
      intro n hn
      obtain ⟨c, hc⟩ := hscal n hn
      refine ⟨c, Matrix.ext fun i j => ?_⟩
      have h := congrArg (fun w => w i) (LinearMap.congr_fun hc (Pi.single j 1))
      simp only [matrixRepresentation_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Pi.smul_apply] at h
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
    have hdense := dense_ker_sup_zpowers_of_etaleFundamentalGroupMap_eq_inv p 1 hcard f x φ hφ
    set M₀ : Matrix (Fin 2) (Fin 2) ℚ_[ℓ] := ((σ φ : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2)
        ℚ_[ℓ])
    let E := M₀.charpoly.SplittingField
    letI : NormedField E := spectralNorm.normedField ℚ_[ℓ] E
    letI : NormedAlgebra ℚ_[ℓ] E := spectralNorm.normedAlgebra ℚ_[ℓ] E
    have hdeg : (M₀.charpoly.map (algebraMap ℚ_[ℓ] E)).degree ≠ 0 := by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M₀).ne_zero,
        Matrix.charpoly_natDegree_eq_dim]
      simp
    obtain ⟨c, hc⟩ := (Polynomial.SplittingField.splits M₀.charpoly).exists_eval_eq_zero hdeg
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly] at hc
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hc
    have hMv : (M₀.map (algebraMap ℚ_[ℓ] E)).mulVec v = c • v := by
      have hsc : (Matrix.scalar (Fin 2) c).mulVec v = c • v := by
        ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      rw [Matrix.sub_mulVec, hsc] at hv
      exact (sub_eq_zero.mp hv).symm
    have heig := eigenvector_of_dense ℓ σ hent N φ hdense hscalMat v hv0 ⟨c, hMv⟩
    obtain ⟨κK, κQ, cK, cQ, hch, hev⟩ := exists_characters_of_eigenvector ℓ σ hent (⊤ : Subgroup
        _) v hv0
      (fun g _ => heig g)
    letI : Algebra ℚ_[ℓ] ℂ := ι.toAlgebra
    let ι'a : E →ₐ[ℚ_[ℓ]] ℂ := IsAlgClosed.lift
    exact ⟨1, E, inferInstance, inferInstance, inferInstance, ι'a.toRingHom,
      fun q => ι'a.commutes q, ⊤, κK, κQ, Or.inl rfl, le_top, by simp, cK, cQ, fun _ _ _ =>
          Subgroup.mem_top _, hch,
      fun g _ hg => absurd (Subgroup.mem_top g) hg⟩
  · -- an index `1` or `2` subgroup stabilises a line
    haveI : Γ'.Normal := by
      rcases hidx with h | h
      · rw [Subgroup.index_eq_one.mp h]; infer_instance
      · exact Subgroup.normal_of_index_eq_two h
    obtain ⟨v, hvL, hv0⟩ : ∃ v ∈ L', v ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot (fun h => by rw [h] at hL'; simp at hL')
    have heig : ∀ g ∈ Γ', ∃ c : ℚ_[ℓ],
        (((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).map
          (algebraMap ℚ_[ℓ] ℚ_[ℓ])).mulVec v = c • v := by
      intro g hg
      obtain ⟨c, hc⟩ := exists_eigen_of_stable_line hL' (matrixRepresentation σ g) (hstab' g hg)
      refine ⟨c, ?_⟩
      have := hc v hvL
      rw [matrixRepresentation_apply] at this
      simpa using this
    obtain ⟨κK, κQ, cK, cQ, hch, hev⟩ := exists_characters_of_eigenvector ℓ σ hent Γ' v hv0 heig
    refine ⟨Γ'.index, ℚ_[ℓ], inferInstance, inferInstance, inferInstance, ι, fun q => by simp, Γ',
      κK, κQ, hidx, hNΓ', rfl, cK, cQ, fun y k hk => hFrob Γ' hNΓ' y k hk, hch, ?_⟩
    intro g h hg hh hh'
    have hid : ∀ M : Matrix (Fin 2) (Fin 2) ℚ_[ℓ], M.map (algebraMap ℚ_[ℓ] ℚ_[ℓ]) = M :=
      fun M => by ext; simp
    have hdetU : ∀ x, (((σ x : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det) ≠ 0 :=
      fun x => ((Matrix.isUnit_iff_isUnit_det _).mp (σ x).isUnit).ne_zero
    obtain ⟨hev1, hd1⟩ := hev ⟨h, hh⟩
    obtain ⟨hev2, hd2⟩ := hev ⟨g * h * g⁻¹, hh'⟩
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hev1 hd1 hev2 hd2
    have hw : ¬ ∃ c : ℚ_[ℓ], ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).mulVec v
        = c • v := by
      rintro ⟨c, hc⟩
      apply hns g hg
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvL⟩ : L') (fun h => hv0 (by
        simpa using congrArg Subtype.val h))).mp hL' ⟨x, hx⟩
      have hx' : x = d • v := by simpa using (congrArg Subtype.val hd).symm
      rw [matrixRepresentation_apply, hx', Matrix.mulVec_smul, hc, smul_comm]
      exact L'.smul_mem _ (L'.smul_mem _ hvL)
    have hconj : ((σ (g * h * g⁻¹) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) *
        ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) =
        ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) *
        ((σ h : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
      congr 2; group
    have key := swap_aux _ _ _ v hv0 hw hconj (hdetU g) (hdetU h) _ _ _ _ hev1 hev2 hd1 hd2
    exact ⟨Units.ext key.2, Units.ext key.1⟩

end DirichletWeylBound.CharSum.NoStableLine
