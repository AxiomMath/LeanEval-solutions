module

public import LeanEval.Ore.Sporadic.MLoc.C5B.InstanceFinal
public import LeanEval.Ore.Sporadic.BD.P5B.No25Q
public import LeanEval.Ore.Sporadic.BD.P5B.No25Gam
public import LeanEval.Ore.Sporadic.BD.P5B.No25Core
public import LeanEval.Ore.Sporadic.BD.P5B.No25Syl

/-!
# `C(gz) = 5^{1+6}:2.J₂`: the two finite facts behind `|C_M(25A)|₂ = 2`

`H = C(gz)` (`HG`) has the normal `5`-subgroup `Q = Qfull DG` and `H = Q · ⟨a, b⟩`, `Γ = H/Q ≅ 2.J₂`
(order `1209600`) acting faithfully on `Q/Z = 𝔽₅⁶` by the matrices `MA0, MB0` (`JS : JSetup DG`).
`w = JS.w` is the involution of `Cs = C_H(w) = ⟨a,b⟩ · ⟨z⟩` acting by `-1` on `Q/Z`.

* `gamma_no_V4_avoiding_neg` : `Γ` (computation in `2.J₂ ⊂ Sp₆(5)`): a subgroup of order `4`
  (Klein four group or `ℤ/4`) of `C_Γ(ω)`, `ω` of order `5`, contains `-1 = w̄`.  (Every `5`-element `ω` of `Γ` has
  Jordan type `(4,2)` or `(3,3)` on `𝔽₅⁶`: `|C_Γ(ω)| = 100` resp. `600` with Sylow `2`-subgroup of order
  `4` containing `-1`, resp. `Q₈`.)
* `Cs_pow_five_eq_one` : an element of `C_H(w)` whose fifth power lies in `⟨z⟩` has fifth power `1`
  (`C_H(w) = ⟨z⟩ × 2.J₂`; equivalently the lifts of `5`-elements of `2.J₂` have order `5`; also because
  `w` is `2B`, `C_M(w) = 2^{1+24}.Co₁` and `Co₁` has no element of order `25`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal

theorem JS_w_negM : Act DG JS.w negM := by
  have h : T2.wm T2.Ww = negM := by decide +kernel
  rw [← h]; exact JS_aw

/-- **`Γ`-fact**: finite computation in `2.J₂` (`No25Core`, `No25Dec`). -/
theorem gamma_no_V4_avoiding_neg (ω x y : HG) (hω5 : ω ^ 5 ∈ Qfull DG) (hω : ω ∉ Qfull DG)
    (hxω : x * ω = ω * x) (hyω : y * ω = ω * y) (hxy : x * y = y * x)
    (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1 ∨ y ^ 2 = x) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hyx : y ≠ x) :
    x * JS.w⁻¹ ∈ Qfull DG ∨ y * JS.w⁻¹ ∈ Qfull DG ∨ x * y * JS.w⁻¹ ∈ Qfull DG :=
  JS.no_V4_avoiding_neg_G (JS_hCs (le_of_eq card_inf_gz_gw))
    (fun ω x y => JS.gam_no_V4 JS_T2 (JS_hCs (le_of_eq card_inf_gz_gw)) JS_w_negM ω x y)
    (le_of_eq card_centralizer_gz) ω x y hω5 hω hxω hyω hxy hx2 hy2 hx1 hy1 hyx

/-- **`C_H(w)`-fact** (from `exists_Lat5_lifts` and the Sylow-`5` argument `pow_five_of_lifts`). -/
theorem Cs_pow_five_eq_one (c : HG) (hc : c * JS.w = JS.w * c) (h : c ^ 5 ∈ Subgroup.zpowers DG.z) :
    c ^ 5 = 1 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h1, h2, hcomm, hind⟩ := exists_Lat5_lifts
  haveI : Finite Gmat := finite_Gmat'
  let z' : JS.Cs := ⟨DG.z, JS.z_mem_Cs⟩
  have hzmem : ∀ x : JS.Cs, (x : HG) ∈ Subgroup.zpowers DG.z → x ∈ Subgroup.zpowers z' := by
    intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
    exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  have hzmem' : ∀ x : JS.Cs, x ∈ Subgroup.zpowers z' → (x : HG) ∈ Subgroup.zpowers DG.z := by
    intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hx
    exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hz5 : z' ^ 5 = 1 := by
    apply Subtype.ext
    have := pow_orderOf_eq_one DG.z
    rw [DG.orderOf_z] at this
    simpa using this
  have hz1 : z' ≠ 1 := by
    intro h1'
    have h0 : ((z' : JS.Cs) : HG) = 1 := by rw [h1']; exact Subgroup.coe_one _
    have : DG.z = 1 := h0
    have h5 := DG.orderOf_z
    rw [this, orderOf_one] at h5
    omega
  have hcard : Nat.card JS.Cs = 125 * 48384 := by
    rw [JS.card_Cs (JS_hCs (le_of_eq card_inf_gz_gw))]
  have hz : ∀ g : JS.Cs, g * z' = z' * g := fun g => by
    apply Subtype.ext
    first | exact (DG.hzc g.1) | exact (DG.hzc g.1).symm
  have key := CFSG.LeanEval.Ore.BD.P5B.pow_five_of_lifts (z := z') (c₁ := ⟨c₁, hc₁⟩) (c₂ := ⟨c₂, hc₂⟩)
    hz hz5 hz1 (Subtype.ext (by simpa using h1)) (Subtype.ext (by simpa using h2))
    (hzmem _ (by simpa using hcomm))
    (fun a b ha hb hab => hind a b ha hb (hzmem' _ hab))
    hcard (by norm_num)
  let c' : JS.Cs := ⟨c, Subgroup.mem_centralizer_singleton_iff.2 hc⟩
  have hc'5 : c' ^ 5 ∈ Subgroup.zpowers z' := hzmem _ (by simpa using h)
  have hc'25 : c' ^ (5 ^ 2) = 1 := by
    rw [show 5 ^ 2 = 5 * 5 by norm_num, pow_mul]
    exact CFSG.LeanEval.Ore.BD.P5B.zpowers_pow_five hz5 hc'5
  have := key c' ⟨2, hc'25⟩
  simpa using congrArg Subtype.val this

end CFSG.LeanEval.Ore.M.C5B.Gmat
