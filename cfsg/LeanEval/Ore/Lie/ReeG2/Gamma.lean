module

public import LeanEval.Ore.Lie.ReeG2.Ident
public import LeanEval.Ore.Lie.ReeG2.Fpf
public import LeanEval.Ore.Lie.ReeG2.TorusW
public import CFSG.LieType.Ree.SmallReeBorelCosetAction
public import CFSG.LieType.Ree.G2PrimeFieldWords
public import CFSG.LieType.Ree.NormalPositiveGeneration
public import CFSG.LieType.Ree.BorelSelfNormalizers

/-!
# Coordinates and Weyl element in `Γ = ²G₂(K)`

Defines the root-subgroup elements `uG t b c` of the Ree group `RG a K` (as a subgroup of the
ambient Chevalley group), the long-element representative `wG` with `wG² = 1`, the torus action
(`tG_mul`, `wG_tG`, `tG_uG`) and integer-coordinate abbreviations `uz` used by `ReeG2.Main`.
-/

public section
namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Ree CFSG.LieType.Chevalley
open CFSG.LeanEval.Ore.ReeEval

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]

/-- The group `Γ = ²G₂(K)` (fixed points of the Ree–Steinberg map in the adjoint group). -/
abbrev RG (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime] : Type :=
  ↥(ReeTag.G2.reeGamma K a)

theorem three_eq_zero : (3 : K) = 0 := by
  have : CharP K 3 := inferInstanceAs (CharP K ReeTag.G2.prime)
  exact_mod_cast CharP.cast_eq_zero K 3

/-- A longest element of the Weyl group of `G₂`. -/
theorem exists_longest : ∃ w₀ : WeylGroup ReeTag.G2.tag,
    ∀ w, (coxeterSystem ReeTag.G2.tag).length w ≤ (coxeterSystem ReeTag.G2.tag).length w₀ :=
  Finite.exists_max _

theorem canonicalRep_longest_eq_wordU {w₀ : WeylGroup ReeTag.G2.tag}
    (hw₀ : ∀ w, (coxeterSystem ReeTag.G2.tag).length w ≤ (coxeterSystem ReeTag.G2.tag).length w₀) :
    canonicalRep (coxeterSystem ReeTag.G2.tag) K w₀ = wordU K Wd := by
  rw [ReeTag.longest_eq_fixedOrbitElement hw₀, ReeTag.fixedOrbitElement,
    canonicalRep_wordProd ReeTag.isReduced_g2Long]
  simp [wordU, Wd, letterU, I0, I1, ReeTag.fixedOrbitWord]
  rfl

variable (hK : Nat.card K = 3 ^ (2 * a + 1))
include hK

theorem coord_mem (t b c : K) :
    (smallReeCoord a K t b c : ModGL ReeTag.G2.tag K) ∈ ReeTag.G2.reeFixedPosUnipotent K a := by
  have := (ReeTag.bijOn_smallReeCoord (a := a) hK).1 (Set.mem_univ ((t, b, c) : K × K × K))
  exact this

/-- The coordinate element `x(t,b,c)` of the unipotent radical, as an element of `Γ`. -/
@[expose] noncomputable def uG (t b c : K) : RG a K :=
  ⟨smallReeCoord a K t b c, (Subgroup.mem_inf.1 (coord_mem hK t b c)).2⟩

theorem coe_uG (t b c : K) :
    ((uG hK t b c : RG a K) : ModGL ReeTag.G2.tag K) = smallReeCoord a K t b c := rfl

theorem uG_mul (t b c s d e : K) :
    uG hK t b c * uG hK s d e = uG hK (t + s) (b + d + smallReeSigma a t * s)
      (c + e - b * s + smallReeSigma a t * s ^ 2) := by
  apply Subtype.ext
  exact smallReeCoord_mul hK t b c s d e

theorem uG_zero : uG hK 0 0 0 = (1 : RG a K) := by
  apply Subtype.ext
  exact smallReeCoord_zero

theorem wU_mem : (wordU K Wd : ModGL ReeTag.G2.tag K) ∈ ReeTag.G2.reeGamma K a := by
  obtain ⟨w₀, hw₀⟩ := exists_longest
  rw [← canonicalRep_longest_eq_wordU hw₀]
  exact ReeTag.canonicalRep_longest_mem_reeGamma hw₀

/-- The longest Weyl element `W = (n₀ n₁)³`, as an element of `Γ`. -/
@[expose] noncomputable def wG : RG a K := ⟨wordU K Wd, wU_mem hK⟩

theorem coe_wG : ((wG hK : RG a K) : ModGL ReeTag.G2.tag K) = wordU K Wd := rfl

theorem wG_sq : wG hK * wG hK = (1 : RG a K) := by
  apply Subtype.ext
  exact id_WW K three_eq_zero

theorem wG_inv : (wG hK)⁻¹ = (wG hK : RG a K) := inv_eq_of_mul_eq_one_right (wG_sq hK)

theorem tG_mul (s r : Kˣ) : reeTorusΓ hK s * reeTorusΓ hK r = (reeTorusΓ hK (s * r) : RG a K) := by
  apply Subtype.ext
  exact (smallReeTorusElt_mul s r).symm

theorem tG_one : reeTorusΓ hK 1 = (1 : RG a K) := by
  apply Subtype.ext
  exact smallReeTorusElt_one

theorem tG_comm (s r : Kˣ) : reeTorusΓ hK s * reeTorusΓ hK r = (reeTorusΓ hK r * reeTorusΓ hK s : RG a K) := by
  rw [tG_mul, tG_mul, mul_comm]

theorem wG_tG (s : Kˣ) : wG hK * reeTorusΓ hK s * wG hK = (reeTorusΓ hK s⁻¹ : RG a K) := by
  apply Subtype.ext
  have h := conj_W_Hh K s (s ^ 3 ^ a)
  have e : smallReeTorusElt a K s = Hh K s (s ^ 3 ^ a) := rfl
  have e' : smallReeTorusElt a K s⁻¹ = Hh K s⁻¹ ((s ^ 3 ^ a)⁻¹) := by
    show Hh K s⁻¹ (s⁻¹ ^ 3 ^ a) = _
    rw [inv_pow]
  have hW : (wordU K Wd)⁻¹ = wordU K Wd := by
    apply inv_eq_of_mul_eq_one_right; exact id_WW K three_eq_zero
  rw [hW] at h
  show wordU K Wd * smallReeTorusElt a K s * wordU K Wd = smallReeTorusElt a K s⁻¹
  rw [e, e', ← h]

theorem tG_uG (s : Kˣ) (t b c : K) :
    reeTorusΓ hK s * uG hK t b c * (reeTorusΓ hK s)⁻¹ =
      uG hK (((s ^ (2 * 3 ^ a - 1) : Kˣ) : K) * t) (((s ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K) * b)
        ((s : K) ^ 3 ^ a * c) := by
  apply Subtype.ext
  exact ReeTag.smallReeTorusElt_conj_smallReeCoord hK s t b c

/-- Integer-parametrised coordinate elements (for constants `0, ±1`). -/
@[expose] noncomputable def uz (t b c : ℤ) : RG a K := uG hK (t : K) (b : K) (c : K)

theorem coe_uz (t b c : ℤ) (ht : t = 0 ∨ t = 1 ∨ t = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    ((uz hK t b c : RG a K) : ModGL ReeTag.G2.tag K) = wordU K (cw t b c) :=
  smallReeCoord_int K a three_eq_zero t b c ht hb hc

theorem coe_iota : ((reeTorusΓ hK (-1) : RG a K) : ModGL ReeTag.G2.tag K) = wordU K iw :=
  smallReeTorusElt_neg_one K a three_eq_zero

theorem coe_uz_inv (t b c : ℤ) (ht : t = 0 ∨ t = 1 ∨ t = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) :
    (((uz hK t b c : RG a K)⁻¹ : RG a K) : ModGL ReeTag.G2.tag K) = wordU K (invW (cw t b c)) := by
  rw [Subgroup.coe_inv, coe_uz hK t b c ht hb hc]
  exact (wordU_invW K three_eq_zero _).symm

theorem cU_001 : ((uz hK 0 0 1 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 0 0 1) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_10m1 : ((uz hK 1 0 (-1) : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 1 0 (-1)) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_110 : ((uz hK 1 1 0 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 1 1 0) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_100 : ((uz hK 1 0 0 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 1 0 0) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_1m1m1 : ((uz hK 1 (-1) (-1) : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 1 (-1) (-1)) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_m1m11 : ((uz hK (-1) (-1) 1 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw (-1) (-1) 1) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_010 : ((uz hK 0 1 0 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 0 1 0) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_11m1 : ((uz hK 1 1 (-1) : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 1 1 (-1)) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_0m1m1 : ((uz hK 0 (-1) (-1) : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 0 (-1) (-1)) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_0m10 : ((uz hK 0 (-1) 0 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw 0 (-1) 0) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cU_m1m10 : ((uz hK (-1) (-1) 0 : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (cw (-1) (-1) 0) :=
  coe_uz hK _ _ _ (by decide) (by decide) (by decide)

theorem cUi_001 : (((uz hK 0 0 1 : RG a K)⁻¹ : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (invW (cw 0 0 1)) :=
  coe_uz_inv hK _ _ _ (by decide) (by decide) (by decide)

theorem cUi_m1m11 : (((uz hK (-1) (-1) 1 : RG a K)⁻¹ : RG a K) : ModGL ReeTag.G2.tag K) =
    wordU K (invW (cw (-1) (-1) 1)) :=
  coe_uz_inv hK _ _ _ (by decide) (by decide) (by decide)

theorem G_N1 : wG hK * uz hK 0 0 1 * wG hK = uz hK 1 0 (-1) * wG hK * uz hK 1 1 0 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_wG, coe_iota hK, cU_001 hK, cU_10m1 hK, cU_110 hK]
  exact id_N1 K three_eq_zero

theorem G_N2 : wG hK * reeTorusΓ hK (-1) * uz hK 1 0 0 * wG hK =
    uz hK 1 (-1) (-1) * wG hK * uz hK 1 0 0 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_wG, coe_iota hK, cU_100 hK, cU_1m1m1 hK]
  exact id_N2 K three_eq_zero

theorem G_F : uz hK 0 0 1 * wG hK * (uz hK (-1) (-1) 1)⁻¹ * wG hK * uz hK (-1) (-1) 1 * wG hK *
    (uz hK 0 0 1)⁻¹ = reeTorusΓ hK (-1) * wG hK := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_wG, coe_iota hK, cU_001 hK, cU_m1m11 hK, cUi_001 hK, cUi_m1m11 hK]
  exact id_F K three_eq_zero

theorem G_Bp : uz hK 0 0 1 * wG hK * reeTorusΓ hK (-1) * uz hK 0 1 0 * wG hK * (uz hK 0 0 1)⁻¹ =
    uz hK 1 1 (-1) * (wG hK * uz hK 0 (-1) (-1) * wG hK) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_wG, coe_iota hK, cU_001 hK, cU_010 hK, cUi_001 hK, cU_11m1 hK, cU_0m1m1 hK]
  exact id_Bp K three_eq_zero

theorem G_Bm : uz hK 0 0 1 * wG hK * reeTorusΓ hK (-1) * uz hK 0 (-1) 0 * wG hK * (uz hK 0 0 1)⁻¹ =
    uz hK 0 (-1) (-1) * (wG hK * uz hK (-1) (-1) 0 * wG hK) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_wG, coe_iota hK, cU_001 hK, cU_0m10 hK, cUi_001 hK, cU_0m1m1 hK, cU_m1m10 hK]
  exact id_Bm K three_eq_zero

end CFSG.LeanEval.Ore
