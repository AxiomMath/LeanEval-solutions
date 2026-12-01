module

public import LeanEval.Ore.Lie.PSU.Small2.OddFullSwap2

/-!
# Full swap (odd `n`), part 3: assembly
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix Polynomial CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.GLNielsen
  CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem Wog_conj_levEltO (hσ : ∀ x, σ (σ x) = x) (x : GL (Fin m) K) :
    Wog K m * levEltO σ m x 1 * (Wog K m)⁻¹ = levEltO σ m (twGL σ x) 1 := by
  apply Units.ext
  apply (rrO K m).injective
  rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Wog_inv, rrO_Wog, rrO_levEltO, rrO_levEltO]
  exact Wob_levBlkO hσ x

theorem fullswap_levi_odd (hσ : ∀ x, σ (σ x) = x) (hc : (-1 : K) = 1) (l : GL (Fin m) K)
    (a : Matrix (Fin m) (Fin m) K) (f : K[X]) (hu : IsUnit a.det) (hA : IsCyc a f)
    (hB : IsCyc (a⁻¹ * (l : Matrix (Fin m) (Fin m) K)) (f.map σ)) (hur : UReg σ f)
    (hf0σ : σ (f.coeff 0) = f.coeff 0)
    (hfix : ∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K, Commute Z a ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  obtain ⟨a', rfl⟩ : ∃ a' : GL (Fin m) K, Units.val a' = a := ⟨Matrix.nonsingInvUnit a hu, rfl⟩
  have hB' : IsCyc ((a'⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (f.map σ) := by
    simpa [Matrix.coe_units_inv] using hB
  have hfm : f.Monic := hA.monic
  have hdeta : (a' : Matrix (Fin m) (Fin m) K).det = (-1) ^ m * f.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hA.1]; simp
  have hf0 : f.coeff 0 ≠ 0 := by
    intro h0
    have := (Matrix.isUnit_iff_isUnit_det (a' : Matrix (Fin m) (Fin m) K)).1 a'.isUnit
    rw [hdeta, h0, mul_zero] at this
    exact not_isUnit_zero this
  have ha : (a' : Matrix (Fin m) (Fin m) K).det = σ (a' : Matrix (Fin m) (Fin m) K).det := by
    rw [hdeta, map_mul, map_pow, map_neg, map_one, hf0σ]
  have hTa := isCyc_tw hσ hA
  obtain ⟨g, hg⟩ := isCyc_conj hTa hB'
  have hgd : (g : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨Z, hZc, hZu, hZs⟩ := hfix (Units.mk0 (σ (g : Matrix (Fin m) (Fin m) K).det)
    ((map_ne_zero σ).2 hgd))
  have hZ'det : (tw σ m Z).det = σ Z.det := det_tw Z
  have hZ'u : IsUnit (tw σ m Z).det := by
    rw [hZ'det]; exact hZu.map σ
  set Z' : GL (Fin m) K := (Matrix.nonsingInvUnit (tw σ m Z) hZ'u) with hZ'
  have hZ'v : (Z' : Matrix (Fin m) (Fin m) K) = tw σ m Z := rfl
  set y : GL (Fin m) K := twGL σ a'⁻¹ with hy
  have hyv : (y : Matrix (Fin m) (Fin m) K) = tw σ m (a' : Matrix (Fin m) (Fin m) K) := by
    rw [hy, twGL_val, inv_inv]
  have hZ'y : Z' * y = y * Z' := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hyv, hZ'v, ← tw_mul, ← tw_mul]
    exact congrArg (tw σ m) (hZc.eq.symm)
  set g' : GL (Fin m) K := g * Z' with hg'
  have hkey : g' * y * g'⁻¹ = a'⁻¹ * l := by
    have e1 : g' * y * g'⁻¹ = g * (Z' * y * Z'⁻¹) * g⁻¹ := by rw [hg']; group
    have e2 : Z' * y * Z'⁻¹ = y := by rw [hZ'y]; group
    rw [e1, e2]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hyv]
    exact hg.symm
  have hdetg' : (g' : Matrix (Fin m) (Fin m) K).det = σ (g' : Matrix (Fin m) (Fin m) K).det := by
    have e : (g' : Matrix (Fin m) (Fin m) K).det =
        (g : Matrix (Fin m) (Fin m) K).det * σ Z.det := by
      rw [hg', Units.val_mul, Matrix.det_mul, hZ'v, hZ'det]
    have hZs' : σ (σ (g : Matrix (Fin m) (Fin m) K).det * Z.det) =
        σ (g : Matrix (Fin m) (Fin m) K).det * Z.det := by simpa using hZs
    rw [map_mul, hσ] at hZs'
    rw [e, map_mul, hσ]
    exact hZs'
  clear_value g'
  set k : GL (Fin (m + 1 + m)) K := levEltO σ m g' 1 * Wog K m with hk
  have hd1 : ((1 : Kˣ) : K) * σ ((1 : Kˣ) : K) = 1 := by simp
  have hkm : k ∈ SUn σ (m + 1 + m) :=
    (SUn σ (m + 1 + m)).mul_mem ((levEltO_mem_SUn_iff hσ g' 1 hd1).2 (by simpa using hdetg'))
      (Wog_mem_SUn hσ hc)
  have hconj : k * (levEltO σ m a' 1)⁻¹ * k⁻¹ = (levEltO σ m a' 1)⁻¹ * levEltO σ m l 1 := by
    have h1 : (levEltO σ m a' 1)⁻¹ = levEltO σ m a'⁻¹ 1 := levEltO_inv_one a'
    have hmul : ∀ u v : GL (Fin m) K, levEltO σ m (u * v) 1 = levEltO σ m u 1 * levEltO σ m v 1 :=
      fun u v => by simpa using levEltO_mul (σ := σ) u v 1 1
    have hinv : ∀ u : GL (Fin m) K, (levEltO σ m u 1)⁻¹ = levEltO σ m u⁻¹ 1 := levEltO_inv_one
    calc k * (levEltO σ m a' 1)⁻¹ * k⁻¹
        = levEltO σ m g' 1 * (Wog K m * levEltO σ m a'⁻¹ 1 * (Wog K m)⁻¹) * (levEltO σ m g' 1)⁻¹ := by
          rw [hk, h1]; group
      _ = levEltO σ m g' 1 * levEltO σ m y 1 * (levEltO σ m g' 1)⁻¹ := by
          rw [Wog_conj_levEltO hσ]
      _ = levEltO σ m (g' * y * g'⁻¹) 1 := by rw [hmul, hmul, hinv]
      _ = levEltO σ m (a'⁻¹ * l) 1 := by rw [hkey]
      _ = (levEltO σ m a' 1)⁻¹ * levEltO σ m l 1 := by rw [hmul, hinv]
  have hfmm : (f.map σ).Monic := hfm.map σ
  have hfm0 : (f.map σ).coeff 0 ≠ 0 := by rw [coeff_map]; exact (map_ne_zero σ).2 hf0
  have hFm := frev_monic hfmm hfm0
  have hF0 : (frev (f.map σ)).coeff 0 ≠ 0 := by
    rw [coeff_zero_frev hfmm hfm0]; exact inv_ne_zero hfm0
  have hurF := ureg_frev_map hσ hfm hf0 hur
  have hBF : ((a'⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).charpoly =
      frev (frev (f.map σ)) := by rw [hB'.1, frev_frev hfmm hfm0]
  exact leviFactorO_of_k_det hσ a' l k ha hkm hconj
    (fun X h => hU_of_ureg σ a' f hA.1 hur X h)
    (fun Y h => hV_of_ureg σ a' l _ hFm hF0 hBF hurF Y h)
    (det_sub_one_a σ a' f hA.1 hur) (det_sub_one_b σ a' l _ hFm hF0 hBF hurF)

end CFSG.LeanEval.Ore.SUn.Cell
