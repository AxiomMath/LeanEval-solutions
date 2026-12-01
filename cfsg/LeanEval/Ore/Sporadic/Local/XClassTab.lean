module

public import LeanEval.Ore.Sporadic.Local.XClassMain

/-!
# `class_covered` with the model hypotheses stated on the tables alone

So that per-class certificates (`decide +kernel`) only mention concrete tables `gT qT iT iiT`.
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.XCalc

variable {n m : ℕ}

/-- the model commutator, from the tables -/
@[expose] def commT (g : Fin n → Fin n → Bool) (q : Fin n → Bool) (p p' : ℕ × Bool) : ℕ × Bool :=
  mulN g q (mulN g q (mulN g q p p') (invN g q p)) (invN g q p')

/-- the `Z`-bits `[f_i, c]`, from the tables -/
@[expose] def bvecT (g : Fin n → Fin n → Bool) (q : Fin n → Bool) (img imgInv : Fin m → Fin n → ℕ × Bool)
    (x y : SW m) {k : ℕ} (fN : Fin k → ℕ × Bool) (i : Fin k) : Bool :=
  (mulN g q (fN i) (actSWT g q img imgInv (XData.wordC x y) (invN g q (fN i)))).2

variable {G : Type*} [Group G]

theorem class_covered_tab (D : XData G n m) (gT : Fin n → Fin n → Bool) (qT : Fin n → Bool)
    (iT iiT : Fin m → Fin n → ℕ × Bool) (hgT : D.g = gT) (hqT : D.q = qT) (hiT : D.img = iT)
    (hiiT : D.imgInv = iiT)
    (x y : SW m) (pre : Fin n → (ℕ × Bool) × (ℕ × Bool))
    (hpre : ∀ j : Fin n, (XData.WtT gT qT iT iiT x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ))
    {k : ℕ} (fN uN : Fin k → ℕ × Bool)
    (hfix : ∀ i, (mulN gT qT (fN i) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN i)))).1 = 0)
    (hdual : ∀ i j, commT gT qT (fN i) (uN j) = (0, decide (j = i)))
    (hu2 : ∀ j, (mulN gT qT (uN j) (uN j)).1 = 0)
    (eRed : Fin n → ℕ × Bool) (aRed : Fin n → Fin k → Bool)
    (hred : ∀ j : Fin n, (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y)) (eRed j))
      (2 ^ (j : ℕ), false)) (invN gT qT (eRed j))).1 = (XData.uprodT gT qT uN (aRed j)).1)
    (w₁ w₂ : (ℕ × Bool) × (ℕ × Bool))
    (hw₁ : XData.WtT gT qT iT iiT x y w₁.1 w₁.2 = XData.uprodT gT qT uN (bvecT gT qT iT iiT x y fN))
    (hw₂ : XData.WtT gT qT iT iiT x y w₂.1 w₂.2 =
      mulN gT qT (XData.uprodT gT qT uN (bvecT gT qT iT iiT x y fN)) (0, true)) :
    ∀ v ∈ D.E, D.eval (XData.wordC x y) * v ∈ commutatorSet G := by
  obtain ⟨E, z, s, gH, g, q, img, imgInv, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := D
  simp only at hgT hqT hiT hiiT
  subst hgT hqT hiT hiiT
  exact XData.class_covered _ x y pre hpre fN uN hfix hdual hu2 eRed aRed hred w₁ w₂ hw₁ hw₂

end CFSG.LeanEval.Ore.Sporadic.Local.XCalc
