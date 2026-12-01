module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.ZeroDiv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.PowersProofs.Coord

set_option maxSynthPendingDepth 3

/-!
# Powers of sections and orders of vanishing (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- The `k`-th power of a global section of `L^{⊗ n}`, a global section of `L^{⊗ (n k)}`. -/
def secPow (n : ℕ) (t : Γ(tpow X L n, ⊤)) (k : ℕ) : Γ(tpow X L (n * k), ⊤) :=
  PowersProofs.secPowAux L n t k

variable {L}

theorem genVal_secPow_ne_zero {n : ℕ} {t : Γ(tpow X L n, ⊤)}
    (ht : genVal (tpow X L n) t ≠ 0) (k : ℕ) :
    genVal (tpow X L (n * k)) (secPow L n t k) ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := PowersProofs.exists_coord_secPowAux L n t k (genericPoint X)
  have hr0 : r ≠ 0 := hr.ne_zero ht
  obtain ⟨m, hm, hsm⟩ := hr'
  have hb := IsStalkBasis.toGenericStalk (isTrivializedNear_of_isInvertible (tpow X L (n * k)) _) hm
  intro h0
  have : genVal (tpow X L (n * k)) (secPow L n t k) = (r ^ k) • toGenericStalk _ _ m := hsm
  rw [h0] at this
  have h1 : (r ^ k) • toGenericStalk (tpow X L (n * k)) _ m =
      (0 : X.functionField) • toGenericStalk (tpow X L (n * k)) _ m := by
    rw [← this, zero_smul]
  exact pow_ne_zero k hr0 (hb.injective h1)

theorem ordAt_secPow (n : ℕ) (t : Γ(tpow X L n, ⊤)) (k : ℕ) (y : X) :
    ordAt (tpow X L (n * k)) (genVal (tpow X L (n * k)) (secPow L n t k)) y =
      k * ordAt (tpow X L n) (genVal (tpow X L n) t) y := by
  obtain ⟨r, hr, hr'⟩ := PowersProofs.exists_coord_secPowAux L n t k y
  have e1 : ordAt (tpow X L n) (genVal (tpow X L n) t) y = X.ord r y := ordAt_eq hr
  have e2 : ordAt (tpow X L (n * k)) (genVal (tpow X L (n * k)) (secPow L n t k)) y =
      X.ord (r ^ k) y := ordAt_eq hr'
  rw [e1, e2]
  by_cases h0 : r = 0
  · cases k with
    | zero => simp [Scheme.ord_one]
    | succ k => simp [h0, Scheme.ord_zero]
  · exact Scheme.ord_pow h0 k y

theorem exists_sec_cast {a b : ℕ} (h : a = b) (σ : Γ(tpow X L a, ⊤)) :
    ∃ σ' : Γ(tpow X L b, ⊤), (genVal (tpow X L b) σ' ≠ 0 ↔ genVal (tpow X L a) σ ≠ 0) ∧
      ∀ y, ordAt (tpow X L b) (genVal (tpow X L b) σ') y =
        ordAt (tpow X L a) (genVal (tpow X L a) σ) y := by
  subst h
  exact ⟨σ, Iff.rfl, fun _ => rfl⟩

/-- For sections `t` of `L^n` and `s` of `L^m`, `t^m / s^n` is a rational function with divisor
`m div t - n div s`. -/
theorem exists_ratio_pow (n m : ℕ) (t : Γ(tpow X L n, ⊤)) (s : Γ(tpow X L m, ⊤))
    (ht : genVal (tpow X L n) t ≠ 0) (hs : genVal (tpow X L m) s ≠ 0) :
    ∃ f : X.functionField, f ≠ 0 ∧ ∀ y : X,
      m * ordAt (tpow X L n) (genVal (tpow X L n) t) y =
        n * ordAt (tpow X L m) (genVal (tpow X L m) s) y + X.ord f y := by
  obtain ⟨σ, hσ, hσo⟩ := exists_sec_cast (L := L) (Nat.mul_comm m n) (secPow L m s n)
  have h1 := genVal_secPow_ne_zero (L := L) ht m
  have h2 := hσ.2 (genVal_secPow_ne_zero (L := L) hs n)
  obtain ⟨f, hf, hf'⟩ := exists_ratio (L := tpow X L (n * m)) (secPow L n t m) σ h1 h2
  refine ⟨f, hf, fun y => ?_⟩
  rw [← ordAt_secPow n t m y, ← ordAt_secPow m s n y, ← hσo y]
  exact hf' y

end KLOS.Lsim

end
