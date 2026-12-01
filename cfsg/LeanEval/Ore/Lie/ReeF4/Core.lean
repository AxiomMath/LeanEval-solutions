module

public import LeanEval.Ore.Lie.ReeF4.Assembly
public import LeanEval.Ore.Lie.ReeF4.Torus
public import LeanEval.Ore.Lie.ReeF4.BorelCore
public import LeanEval.Ore.Lie.ReeF4.Gauss.Steps
public import LeanEval.Ore.Lie.ReeF4.Gauss.GaussTorus
public import CFSG.LieType.Simplicity.ReeLarge

/-!
# Ore for `²F₄(K)`, `m ≥ 2`

Ellers–Gordeev route for the large Ree groups of type `F₄`.  Ingredients:

* `ree4_regular_torus`: a torus element acting fixed-point-freely on the unipotent radical `U`;
* `ree4_gauss_cell` / `ree4_gauss`: every element outside the Borel is conjugate into `U · w₀ U w₀⁻¹`
  (Gauss decomposition up to conjugacy, from the Bruhat decomposition);
* the Borel part (`BorelCore`) and the abstract assembly `ore_of_gauss_borel` (`Assembly`).

The case `m = 1` (`²F₄(8)`) is treated separately in `Small`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- The Borel subgroup `B ∩ ²F₄(K)` of the fixed group. -/
abbrev reeF4B (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) := reeBorelPart ReeTag.F4 K m

/-- The unipotent radical `U ∩ ²F₄(K)`. -/
abbrev reeF4U (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) := reeUnipPart ReeTag.F4 K m

/-- **(T) [m ≥ 2].** A torus element of `²F₄(K)` acting fixed-point-freely on `U`.
For `q = 8` (`m = 1`) no such element exists (the torus `(ℤ/7)²` has no regular element for the
24 positive-root characters) — see report. -/
theorem ree4_regular_torus (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    ∃ h : reeFixed ReeTag.F4 K m, h ∈ reeTorusPart ReeTag.F4 K m ∧
      ∀ u ∈ reeF4U m K, h * u * h⁻¹ = u → u = 1 := by
  obtain ⟨u, hu⟩ := ReeTag.exists_orderOf_eq_card_sub_one (K := K)
  refine ⟨⟨reeRegT m u, reeRegT_mem_reeFixed m hK u⟩, reeRegT_mem_H m u, fun x hx hc => ?_⟩
  have := reeRegT_fpf m hm hK hu hx (congrArg Subtype.val hc)
  exact Subtype.ext this

/-- **(G0).** Gauss decomposition for a Bruhat-cell representative: for `w ≠ 1` in the
relative Weyl group (the dihedral group of order 16) and `b ∈ B ∩ Γ`, the element `ẇ b` is
conjugate to an element of `U · (w₀ U w₀⁻¹)`.  This is the actual root-group computation. -/
theorem ree4_gauss_cell (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {w : WeylGroup ReeTag.F4.tag} (hw : w ∈ ReeTag.F4.relWeylRee) (hw1 : w ≠ 1)
    (b : reeFixed ReeTag.F4 K m) (hb : b ∈ reeF4B m K) :
    ∃ c x z : reeFixed ReeTag.F4 K m, x ∈ reeF4U m K ∧
      z ∈ (reeF4U m K).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom ∧
      c * (nrepFixed ReeTag.F4 K m hw * b) * c⁻¹ = x * z := by
  obtain ⟨c, v, β, hv, hβ, h⟩ := ree4_gauss_bigcell (m := m) (K := K) hw b hb
  have hne : v * β ≠ 1 := fun h1 => nrepFixed_not_mem_B hw hw1 b hb (by
    have := congrArg (fun x => c⁻¹ * x * c) (h.trans h1); simpa [mul_assoc] using this)
  obtain ⟨d, v', u', hv', hu', h2⟩ := ree4_gauss_torus hm hK hv hβ hne
  refine ⟨u' * d * c, u', v', hu', hv', ?_⟩
  calc _ = u' * (d * (c * (nrepFixed ReeTag.F4 K m hw * b) * c⁻¹) * d⁻¹) * u'⁻¹ := by group
    _ = _ := by rw [h, h2]; group

/-- Gauss decomposition up to conjugacy outside the Borel: every `g ∉ B` is conjugate to an
element of `U · (w₀ U w₀⁻¹)` where `w₀ = reeLongRep`.  Reduced to `ree4_gauss_cell` by the Bruhat
decomposition `reeFixed_bruhat`. -/
theorem ree4_gauss (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    (g : reeFixed ReeTag.F4 K m) (hg : g ∉ reeF4B m K) :
    ∃ c x z : reeFixed ReeTag.F4 K m, x ∈ reeF4U m K ∧
      z ∈ (reeF4U m K).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom ∧
      c * g * c⁻¹ = x * z := by
  obtain ⟨w, hw, b₁, hb₁, hb₁F, b₂, hb₂, hb₂F, e⟩ := reeFixed_bruhat ReeTag.F4 K m g g.2
  have hw1 : w ≠ 1 := by
    rintro rfl
    apply hg
    have : g = ⟨b₁, hb₁F⟩ * ⟨b₂, hb₂F⟩ := Subtype.ext (by rw [e, nrep_one, mul_one]; rfl)
    rw [this]
    exact mul_mem hb₁ hb₂
  have hg' : g = ⟨b₁, hb₁F⟩ * (nrepFixed ReeTag.F4 K m hw * ⟨b₂, hb₂F⟩) :=
    Subtype.ext (by rw [e]; simp [mul_assoc])
  obtain ⟨c, x, z, hx, hz, h⟩ := ree4_gauss_cell hm hK hw hw1 (⟨b₂, hb₂F⟩ * ⟨b₁, hb₁F⟩)
    (mul_mem hb₂ hb₁)
  refine ⟨c * ⟨b₁, hb₁F⟩⁻¹, x, z, hx, hz, ?_⟩
  rw [← h, hg']
  group

/-- Ore for `²F₄(K)`, `|K| = 2^(2m+1)`, `m ≥ 2`. -/
theorem ore_reeFixed_F4 (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) :
    commutatorSet (reeFixed ReeTag.F4 K m) = Set.univ := by
  obtain ⟨h, hhT, hfix⟩ := ree4_regular_torus hm hK
  set w := reeLongRep ReeTag.F4 K m with hw
  have hhB : h ∈ reeF4B m K := ((nativeData ReeTag.F4.tag K).H_le_B hhT)
  have hnorm : ∀ b ∈ reeF4B m K, ∀ u ∈ reeF4U m K, b * u * b⁻¹ ∈ reeF4U m K := fun b hb u hu =>
    (Subgroup.mem_normalizer_iff.mp ((nativeRootSubgroups ReeTag.F4.tag K).B_le_normalizer_U hb) _).mp hu
  have hw0 : ∀ α : Root ReeTag.F4.tag,
      ((coxeterSystem ReeTag.F4.tag).wordProd ReeTag.F4.longWord • α).1 = -α.1 := fun α =>
    congrArg Subtype.val (wordProd_longWord_smul ReeTag.F4 α)
  have hconjH : ∀ x : reeFixed ReeTag.F4 K m, x ∈ reeTorusPart ReeTag.F4 K m → w * x * w⁻¹ = x⁻¹ :=
    fun x hx => Subtype.ext (nrep_conj_of_mem_H hw0 hx)
  have hwh : w⁻¹ * h * w = h⁻¹ := by
    have e := hconjH h⁻¹ (inv_mem hhT)
    rw [inv_inv] at e
    calc w⁻¹ * h * w = w⁻¹ * (w * h⁻¹ * w⁻¹) * w := by rw [e]
      _ = h⁻¹ := by group
  have hnon := nonB_of_gauss (reeF4B m K) (reeF4U m K) h w (hnorm h hhB)
    (hnorm h⁻¹ (inv_mem hhB)) hfix hwh (ree4_gauss hm hK)
  exact Set.eq_univ_of_forall (ree4_borel_of_nonBorel (by omega) hK hnon)

end CFSG.LeanEval.Ore
