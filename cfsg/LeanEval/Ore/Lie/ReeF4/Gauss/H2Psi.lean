module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiS
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiA

/-!
# `ree4_h2` P5: coordinates of `y q y⁻¹` for `y` in the opposite rank-one groups (owner 00345e2a)

`q` ranges over the radical of the *other* parabolic: for `Y_S`, `q ∈ radS` (coordinates `x 1 = x 2 = 0`).
The output `y q y⁻¹ ∈ U` has polynomial coordinates.  The critical consumer needs **coordinate 0** of the
`Y_S`-conjugate; the descent (P7) needs all 12 coordinates of both `Y_A`- and `Y_S`-conjugates of the
relevant radicals.  Replace the `∃`-statements below by explicit `psiS`/`psiA : List Poly` definitions
with a `polyEval`-form specification (as `mulZ`/`mulCoord`), and a kernel-checked certificate.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee CFSG.LieType.Ree.LargeReeInvolution
  CFSG.LieType.Ree.ReeTag

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
variable (hK : Nat.card K = 2 ^ (2 * m + 1))

/-- `Y_S`-conjugation on the radical `radS`, in coordinates: variables are `x_0..x_11`, `σ x_0..σ x_11`
(indices 0..23) and the parameters of `y = n X_S(t,v) n⁻¹`: `t, v, σ t, σ v` (indices 24..27). -/
theorem ree4_YS_conj_coords :
    ∃ P : List Poly, P.length = 12 ∧ ∀ (t v : K) (x : Fin 12 → K), x 1 = 0 → x 2 = 0 →
      (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹) * ucElt hK x *
          (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹)⁻¹ =
        ucElt hK (fun k => polyEval
          (fun i => if h : i < 12 then x ⟨i, h⟩ else if h2 : i < 24 then
              largeReeSigma m (x ⟨i - 12, by omega⟩)
            else if i = 24 then t else if i = 25 then v else if i = 26 then largeReeSigma m t
            else largeReeSigma m v) (P.getD k [])) := by
  refine ⟨ZS.take 12, by decide +kernel, fun t v x h1 h2 => ?_⟩
  rw [psiS_spec hK t v x h1 h2]
  congr 1
  funext k
  have : (ZS.take 12).getD k [] = ZS.getD k [] := by
    have hk := k.2
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk]
  rw [this]
  rfl

/-- `Y_A`-conjugation on the radical `radA` (`x 0 = 0`); extra variables `c, σ c` at indices 24, 25. -/
theorem ree4_YA_conj_coords :
    ∃ P : List Poly, P.length = 12 ∧ ∀ (c : K) (x : Fin 12 → K), x 0 = 0 →
      reeF4Y hK c * ucElt hK x * (reeF4Y hK c)⁻¹ =
        ucElt hK (fun k => polyEval
          (fun i => if h : i < 12 then x ⟨i, h⟩ else if h2 : i < 24 then
              largeReeSigma m (x ⟨i - 12, by omega⟩)
            else if i = 24 then c else largeReeSigma m c) (P.getD k [])) := by
  refine ⟨ZA.take 12, by decide +kernel, fun c x h0 => ?_⟩
  rw [reeF4Y_eq hK c, psiA_spec hK c x h0]
  congr 1
  funext k
  have : (ZA.take 12).getD k [] = ZA.getD k [] := by
    have hk := k.2
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk]
  rw [this]
  rfl

/-- Coordinate `0` of the `Y_S`-conjugate, in the `HasC0` form consumed by the Sz S-step. -/
theorem psiS0_spec (hK : Nat.card K = 2 ^ (2 * m + 1)) (t v : K) (x : Fin 12 → K)
    (h1 : x 1 = 0) (h2 : x 2 = 0) :
    HasC0 hK ((relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹) *
        ucElt hK x * (relNrepHom K m (blockGen 1) * reeXS hK t v *
          (relNrepHom K m (blockGen 1))⁻¹)⁻¹)
      (x 0 + x 3 * t + x 5 * (t * largeReeSigma m t + v) +
        x 9 * (t ^ 2 * largeReeSigma m t + t * v + largeReeSigma m v)) := by
  obtain ⟨y, hy, h0⟩ := psiS_coord0 hK t v x h1 h2
  exact ⟨y, hy, h0⟩

end CFSG.LeanEval.Ore
