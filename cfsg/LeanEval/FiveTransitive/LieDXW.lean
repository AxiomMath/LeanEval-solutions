module

public import LeanEval.FiveTransitive.LieBXHeis
public import CFSG.LieType.Universal.Spin.Forms

public section

/-! Even-dimensional (hyperbolic-coordinate) orthogonal spaces: rank-one `SL₂`'s acting on four
coordinates `(a, b | c, d)` (a dual pair `(a,c)`, `(b,d)`), used as the Levi family `ψ` for `PΩ^±`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open Matrix CFSG.Applications.LeanEval.FiveTransitive.BX CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {I : Type} [DecidableEq I]

/-- `γ` acts on `(w a, w b)` and `γ^{-T}` on `(w c, w d)`; identity elsewhere. -/
@[expose] noncomputable def quad4Map (a b c d : I) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    (I → K) →ₗ[K] (I → K) where
  toFun w := fun x =>
    if x = a then ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b]) 0
    else if x = b then ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b]) 1
    else if x = c then (rmat γ *ᵥ ![w c, w d]) 0
    else if x = d then (rmat γ *ᵥ ![w c, w d]) 1
    else w x
  map_add' w w' := by
    funext x
    have h1 : (![(w + w') a, (w + w') b] : Fin 2 → K) = ![w a, w b] + ![w' a, w' b] := by
      funext k; fin_cases k <;> simp
    have h2 : (![(w + w') c, (w + w') d] : Fin 2 → K) = ![w c, w d] + ![w' c, w' d] := by
      funext k; fin_cases k <;> simp
    simp only [Pi.add_apply, h1, h2, Matrix.mulVec_add]
    split_ifs <;> simp <;> ring
  map_smul' t w := by
    funext x
    have h1 : (![(t • w) a, (t • w) b] : Fin 2 → K) = t • ![w a, w b] := by
      funext k; fin_cases k <;> simp
    have h2 : (![(t • w) c, (t • w) d] : Fin 2 → K) = t • ![w c, w d] := by
      funext k; fin_cases k <;> simp
    simp only [Pi.smul_apply, h1, h2, Matrix.mulVec_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring

theorem quad4Map_apply (a b c d : I) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    quad4Map a b c d γ w = fun x =>
    if x = a then ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b]) 0
    else if x = b then ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b]) 1
    else if x = c then (rmat γ *ᵥ ![w c, w d]) 0
    else if x = d then (rmat γ *ᵥ ![w c, w d]) 1
    else w x := rfl

/-- Four pairwise distinct coordinates. -/
structure Dist4 (a b c d : I) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

variable {a b c d : I}

theorem quad4_a (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    quad4Map a b c d γ w a = ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b]) 0 := by
  simp [quad4Map_apply]

theorem quad4_b (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    quad4Map a b c d γ w b = ((γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b]) 1 := by
  simp [quad4Map_apply, hd.ab.symm]

theorem quad4_c (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    quad4Map a b c d γ w c = (rmat γ *ᵥ ![w c, w d]) 0 := by
  simp [quad4Map_apply, hd.ac.symm, hd.bc.symm]

theorem quad4_d (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    quad4Map a b c d γ w d = (rmat γ *ᵥ ![w c, w d]) 1 := by
  simp [quad4Map_apply, hd.ad.symm, hd.bd.symm, hd.cd.symm]

theorem quad4_other (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) (x : I)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) : quad4Map a b c d γ w x = w x := by
  simp [quad4Map_apply, hxa, hxb, hxc, hxd]

theorem quad4_pair_ab (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    (![quad4Map a b c d γ w a, quad4Map a b c d γ w b] : Fin 2 → K) =
      (γ : Matrix (Fin 2) (Fin 2) K) *ᵥ ![w a, w b] := by
  funext k; fin_cases k
  · exact quad4_a hd γ w
  · exact quad4_b hd γ w

theorem quad4_pair_cd (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    (![quad4Map a b c d γ w c, quad4Map a b c d γ w d] : Fin 2 → K) =
      rmat γ *ᵥ ![w c, w d] := by
  funext k; fin_cases k
  · exact quad4_c hd γ w
  · exact quad4_d hd γ w

theorem quad4_mul (hd : Dist4 a b c d) (γ γ' : Matrix.SpecialLinearGroup (Fin 2) K) :
    (quad4Map a b c d γ).comp (quad4Map a b c d γ') = quad4Map a b c d (γ * γ') := by
  apply LinearMap.ext
  intro w
  funext x
  rw [LinearMap.comp_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [quad4_a hd, quad4_pair_ab hd, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      ← quad4_a hd]
  by_cases hxb : x = b
  · subst hxb
    rw [quad4_b hd, quad4_pair_ab hd, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      ← quad4_b hd]
  by_cases hxc : x = c
  · subst hxc
    rw [quad4_c hd, quad4_pair_cd hd, Matrix.mulVec_mulVec, ← rmat_mul, ← quad4_c hd]
  by_cases hxd : x = d
  · subst hxd
    rw [quad4_d hd, quad4_pair_cd hd, Matrix.mulVec_mulVec, ← rmat_mul, ← quad4_d hd]
  rw [quad4_other γ _ x hxa hxb hxc hxd, quad4_other γ' _ x hxa hxb hxc hxd,
    quad4_other (γ * γ') _ x hxa hxb hxc hxd]

theorem quad4_one : quad4Map a b c d (1 : Matrix.SpecialLinearGroup (Fin 2) K) = LinearMap.id := by
  apply LinearMap.ext
  intro w
  funext x
  by_cases hxa : x = a
  · subst hxa; simp [quad4Map_apply]
  by_cases hxb : x = b
  · subst hxb; simp [quad4Map_apply, hxa]
  by_cases hxc : x = c
  · subst hxc; simp [quad4Map_apply, hxa, hxb, rmat_one]
  by_cases hxd : x = d
  · subst hxd; simp [quad4Map_apply, hxa, hxb, hxc, rmat_one]
  simp [quad4Map_apply, hxa, hxb, hxc, hxd]

/-- The `quad4` map as a linear automorphism. -/
@[expose] noncomputable def quad4Equiv (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    (I → K) ≃ₗ[K] (I → K) :=
  LinearEquiv.ofLinear (quad4Map a b c d γ) (quad4Map a b c d γ⁻¹)
    (by rw [quad4_mul hd, mul_inv_cancel, quad4_one])
    (by rw [quad4_mul hd, inv_mul_cancel, quad4_one])

/-- The homomorphism `SL₂ → Aut`. -/
@[expose] noncomputable def quad4Hom (hd : Dist4 a b c d) :
    Matrix.SpecialLinearGroup (Fin 2) K →* ((I → K) ≃ₗ[K] (I → K)) where
  toFun γ := quad4Equiv hd γ
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    exact quad4_one
  map_mul' x y := by
    apply LinearEquiv.toLinearMap_injective
    exact (quad4_mul hd x y).symm

theorem quad4Hom_apply (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K) (w : I → K) :
    quad4Hom hd γ w = quad4Map a b c d γ w := rfl

theorem quad4_preserves (hd : Dist4 a b c d) (γ : Matrix.SpecialLinearGroup (Fin 2) K)
    (Q S : (I → K) → K) (hQ : ∀ w, Q w = w a * w c + w b * w d + S w)
    (hS : ∀ w w' : I → K, (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → w x = w' x) → S w = S w')
    (w : I → K) : Q (quad4Map a b c d γ w) = Q w := by
  have hdet : (γ : Matrix (Fin 2) (Fin 2) K) 0 0 * (γ : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) K) 0 1 * (γ : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
    have := γ.2
    rw [Matrix.det_fin_two] at this
    exact this
  rw [hQ (quad4Map a b c d γ w), hQ w, hS (quad4Map a b c d γ w) w
    (fun x hxa hxb hxc hxd => quad4_other γ w x hxa hxb hxc hxd), quad4_a hd, quad4_b hd,
    quad4_c hd, quad4_d hd]
  simp only [rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  linear_combination (w a * w c + w b * w d) * hdet

theorem quad4_tU_sub (hd : Dist4 a b c d) (t : K) (w : I → K) :
    quad4Map a b c d (tU t) w - w = (t * w b) • (Pi.single a 1 : I → K) - (t * w c) • (Pi.single d 1 : I → K) := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    rw [Pi.sub_apply, quad4_a hd]
    simp [tU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hd.ab, hd.ac, hd.ad]
  by_cases hxb : x = b
  · subst hxb
    rw [Pi.sub_apply, quad4_b hd]
    simp [tU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hxa, hd.bc, hd.bd]
  by_cases hxc : x = c
  · subst hxc
    rw [Pi.sub_apply, quad4_c hd]
    simp [tU, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hxa, hxb, hd.cd]
  by_cases hxd : x = d
  · subst hxd
    rw [Pi.sub_apply, quad4_d hd]
    simp [tU, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hxa, hxb, hxc]
  rw [Pi.sub_apply, quad4_other _ _ x hxa hxb hxc hxd]
  simp [Pi.single_apply, hxa, hxd]

theorem quad4_tL_sub (hd : Dist4 a b c d) (t : K) (w : I → K) :
    quad4Map a b c d (tL t) w - w = (t * w a) • (Pi.single b 1 : I → K) - (t * w d) • (Pi.single c 1 : I → K) := by
  funext x
  by_cases hxa : x = a
  · subst hxa
    rw [Pi.sub_apply, quad4_a hd]
    simp [tL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hd.ab, hd.ac]
  by_cases hxb : x = b
  · subst hxb
    rw [Pi.sub_apply, quad4_b hd]
    simp [tL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hxa, hd.bc, hd.bd]
  by_cases hxc : x = c
  · subst hxc
    rw [Pi.sub_apply, quad4_c hd]
    simp [tL, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hxa, hxb, hd.cd]
  by_cases hxd : x = d
  · subst hxd
    rw [Pi.sub_apply, quad4_d hd]
    simp [tL, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, hxa, hxb, hxc]
  rw [Pi.sub_apply, quad4_other _ _ x hxa hxb hxc hxd]
  simp [Pi.single_apply, hxb, hxc]

end CFSG.Applications.LeanEval.FiveTransitive.DX
