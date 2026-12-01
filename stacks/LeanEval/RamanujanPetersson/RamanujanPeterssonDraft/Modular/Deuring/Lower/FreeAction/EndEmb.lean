module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Defs
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.EndIndex

set_option maxSynthPendingDepth 3

/-!
# L-P4a: the embedding `End(E_y) ↪ Frac O` attached to an isogeny `φ : E_x → E_y`
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti
open TauCeti.Isogeny (Hom)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

section Aux

variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (φ : Isogeny W W')

/-- `β ↦ φ̂ β φ`. -/
def sandwich (β : Hom W' W') : Hom W W :=
  (Hom.ofIsogeny φ).dual.comp (β.comp (Hom.ofIsogeny φ))

theorem sandwich_add (β β' : Hom W' W') : sandwich φ (β + β') = sandwich φ β + sandwich φ β' := by
  unfold sandwich
  rw [Hom.add_comp, Hom.comp_add]

theorem sandwich_one : sandwich φ 1 = (φ.degree : ℤ) • (1 : Hom W W) := by
  unfold sandwich
  rw [Hom.one_def, Hom.id_comp, Hom.dual_comp_self, Hom.degree_ofIsogeny, Hom.one_def,
    natCast_zsmul]

theorem sandwich_mul (β β' : Hom W' W') :
    sandwich φ β * sandwich φ β' = (φ.degree : ℤ) • sandwich φ (β * β') := by
  unfold sandwich
  have hc : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = (φ.degree : ℤ) • Hom.id W' := by
    rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, natCast_zsmul]
  rw [Hom.mul_def, Hom.mul_def, Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (Hom.ofIsogeny φ),
    hc, Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.comp_zsmul, ← Hom.comp_assoc β]

theorem sandwich_eq_zero (β : Hom W' W') : sandwich φ β = 0 ↔ β = 0 := by
  unfold sandwich
  rw [Hom.comp_eq_zero_iff, Hom.comp_eq_zero_iff]
  have h1 : (Hom.ofIsogeny φ).dual ≠ 0 := by
    rw [Ne, Hom.dual_eq_zero_iff]; exact Hom.ofIsogeny_ne_zero φ
  simp [h1, Hom.ofIsogeny_ne_zero φ]

end Aux

/-- **Node L-P4a (embedding).** For an isogeny `φ : E_x → E_y` the map `β ↦ φ̂βφ/deg φ` embeds
`End(E_y)` in `K = Frac O`, `π_y ↦ π_x`. -/
theorem exists_endEmbedding (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ ι : Isogeny.Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+*
        FractionRing (OrdinaryEnd hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (OrdinaryEnd hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm (frobEnd x)) := by
  classical
  set e := OrdinaryEnd.ringEquiv hW with he
  set K := FractionRing (OrdinaryEnd hW) with hK
  let T : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+ K :=
    { toFun := fun β => algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ β))
      map_zero' := by
        have : sandwich φ 0 = 0 := (sandwich_eq_zero φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_add] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    show algebraMap _ K (e.symm (sandwich φ β)) * algebraMap _ K (e.symm (sandwich φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwich φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mul, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    show algebraMap _ K (e.symm (sandwich φ 1)) = _
    rw [sandwich_one, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        show T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
        rw [div_mul_div_comm, hTmul]
        exact (mul_div_mul_left _ _ hN).symm
      map_zero' := by simp
      map_add' := fun β β' => by simp [add_div] }
  refine ⟨ι, ?_, ?_, ?_⟩
  · intro β β' h
    have h1 : T β = T β' := by
      have := congrArg (fun z => z * (φ.degree : K)) h
      simpa [ι, hN] using this
    have h2 : T (β - β') = 0 := by rw [map_sub, h1, sub_self]
    have h3 : sandwich φ (β - β') = 0 := by
      have : algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zero φ _).1 h3)
  · intro β
    show algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    show T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwich φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        (φ.degree : ℤ) • frobEnd x := by
      unfold sandwich frobEnd
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    show T _ / (φ.degree : K) = _
    show algebraMap _ K (e.symm (sandwich φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]

end RamanujanPetersson
