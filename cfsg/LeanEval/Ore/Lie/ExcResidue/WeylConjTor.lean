module

public import LeanEval.Ore.Lie.ExcResidue.WeylConjSign
public import CFSG.LieType.Chevalley.ToralCentralizerBruhat
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords

/-!
# Torus conjugation by products of simple Weyl elements (any field, any type)

`nWord w` acts on `rootDiagUnit a` by `torAct w a`; the inverse by `torActInv w a`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- `s_i` on torus parameters -/
@[expose] def torPhi (τ : Tag) {K : Type} [Field K] (i : Fin τ.rank) (a : Fin τ.rank → Kˣ) :
    Fin τ.rank → Kˣ := fun j => a j * a i ^ (-τ.cartan i j)

theorem weylElt_conj_rootDiagUnit' (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) :
    weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹ = rootDiagUnit τ (torPhi τ i a) := by
  have h := rootDiagUnit_conj_weylElt_one (K := K) a i
  have h2 : weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹ =
      (torusElt τ K i (a i))⁻¹ * rootDiagUnit τ a := by
    rw [eq_inv_mul_iff_mul_eq]
    calc torusElt τ K i (a i) * (weylElt τ K i 1 * rootDiagUnit τ a * (weylElt τ K i 1)⁻¹) =
        (rootDiagUnit τ a * weylElt τ K i 1 * (rootDiagUnit τ a)⁻¹) * rootDiagUnit τ a *
          (weylElt τ K i 1)⁻¹ := by rw [h]; group
      _ = rootDiagUnit τ a := by group
  rw [h2, torusElt_eq_rootDiagUnit, rootDiagUnit_inv, ← rootDiagUnit_mul]
  congr 1
  funext j
  simp [torPhi, mul_comm, zpow_neg]

theorem weylElt_inv_conj_rootDiagUnit (a : Fin τ.rank → Kˣ) (i : Fin τ.rank) :
    (weylElt τ K i 1)⁻¹ * rootDiagUnit τ a * weylElt τ K i 1 = rootDiagUnit τ (torPhi τ i a) := by
  have hP : weylElt τ K i 1 * weylElt τ K i 1 = torusElt τ K i (-1) := weylElt_mul_self τ K i 1
  have e1 := weylElt_conj_rootDiagUnit' (K := K) a i
  -- n⁻¹ T n = P⁻¹ (n T n⁻¹) P with P = n²
  have : (weylElt τ K i 1)⁻¹ * rootDiagUnit τ a * weylElt τ K i 1 =
      (weylElt τ K i 1 * weylElt τ K i 1)⁻¹ * (weylElt τ K i 1 * rootDiagUnit τ a *
        (weylElt τ K i 1)⁻¹) * (weylElt τ K i 1 * weylElt τ K i 1) := by group
  rw [this, hP, e1, torusElt_eq_rootDiagUnit, rootDiagUnit_inv, ← rootDiagUnit_mul,
    ← rootDiagUnit_mul]
  congr 1
  funext j
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [mul_comm, mul_inv_cancel_left]

/-- action of `nWord w` on torus parameters -/
@[expose] def torAct (τ : Tag) {K : Type} [Field K] :
    List (Fin τ.rank) → (Fin τ.rank → Kˣ) → (Fin τ.rank → Kˣ)
  | [], a => a
  | i :: w, a => torPhi τ i (torAct τ w a)

/-- action of `(nWord w)⁻¹` on torus parameters -/
@[expose] def torActInv (τ : Tag) {K : Type} [Field K] :
    List (Fin τ.rank) → (Fin τ.rank → Kˣ) → (Fin τ.rank → Kˣ)
  | [], a => a
  | i :: w, a => torActInv τ w (torPhi τ i a)

theorem nWord_conj_rootDiagUnit (w : List (Fin τ.rank)) (a : Fin τ.rank → Kˣ) :
    nWord τ K w * rootDiagUnit τ a * (nWord τ K w)⁻¹ = rootDiagUnit τ (torAct τ w a) := by
  induction w with
  | nil => simp [nWord, torAct]
  | cons i w ih =>
    have h1 : nWord τ K (i :: w) = weylElt τ K i 1 * nWord τ K w := by simp [nWord]
    rw [h1, _root_.mul_inv_rev]
    calc weylElt τ K i 1 * nWord τ K w * rootDiagUnit τ a *
          ((nWord τ K w)⁻¹ * (weylElt τ K i 1)⁻¹)
        = weylElt τ K i 1 * (nWord τ K w * rootDiagUnit τ a * (nWord τ K w)⁻¹) *
            (weylElt τ K i 1)⁻¹ := by group
      _ = _ := by rw [ih, weylElt_conj_rootDiagUnit']; rfl

theorem nWord_inv_conj_rootDiagUnit (w : List (Fin τ.rank)) (a : Fin τ.rank → Kˣ) :
    (nWord τ K w)⁻¹ * rootDiagUnit τ a * nWord τ K w = rootDiagUnit τ (torActInv τ w a) := by
  induction w generalizing a with
  | nil => simp [nWord, torActInv]
  | cons i w ih =>
    have h1 : nWord τ K (i :: w) = weylElt τ K i 1 * nWord τ K w := by simp [nWord]
    rw [h1, _root_.mul_inv_rev]
    calc (nWord τ K w)⁻¹ * (weylElt τ K i 1)⁻¹ * rootDiagUnit τ a *
          (weylElt τ K i 1 * nWord τ K w)
        = (nWord τ K w)⁻¹ * ((weylElt τ K i 1)⁻¹ * rootDiagUnit τ a * weylElt τ K i 1) *
            nWord τ K w := by group
      _ = _ := by rw [weylElt_inv_conj_rootDiagUnit, ih]; rfl

theorem nRefl_conj_rootDiagUnit (u : List (Fin τ.rank)) (i : Fin τ.rank)
    (a : Fin τ.rank → Kˣ) :
    nRefl τ K u i * rootDiagUnit τ a * (nRefl τ K u i)⁻¹ =
      rootDiagUnit τ (torAct τ u (torPhi τ i (torActInv τ u a))) := by
  calc nRefl τ K u i * rootDiagUnit τ a * (nRefl τ K u i)⁻¹
      = nWord τ K u * (weylElt τ K i 1 * ((nWord τ K u)⁻¹ * rootDiagUnit τ a * nWord τ K u) *
          (weylElt τ K i 1)⁻¹) * (nWord τ K u)⁻¹ := by simp only [nRefl]; group
    _ = _ := by
        rw [nWord_inv_conj_rootDiagUnit, weylElt_conj_rootDiagUnit', nWord_conj_rootDiagUnit]

end CFSG.LeanEval.Ore.ExcResidue
