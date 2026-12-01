module

public import LeanEval.Ore.Sporadic.Fi24.FixCount
public import LeanEval.Ore.Sporadic.Fi24Big.Cls

/-!
# Fi24' × CertKitBig: `Fix(t) = F` from an exact fixed-point count

`hF_of_fix`: if `t = wordElt w` has exactly `c = |F|` fixed points (corpus checker `fixOK`, `fi24_fix_sound`)
and the distinct points of `F` (relabelled coordinates) are fixed by `img t`, then every fixed point of
`img t` lies in `F`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl
  CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

set_option maxRecDepth 100000

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem card_fixset (t : J) :
    Nat.card {x : Fin 306936 // t • x = x} =
      ((Finset.range 306936).filter fun i => idx 306936 t i = i).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_map Fin.valEmbedding]
  refine congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.isLt, ?_⟩
    rw [idx_of_lt t x.isLt, hx]
  · rintro ⟨hi, he⟩
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    rw [idx_of_lt t hi] at he
    exact Fin.ext he

theorem hF_of_card (t : J) {c : ℕ} (hc : Nat.card {x : Fin 306936 // t • x = x} = c)
    (F : List ℕ) (hnd : F.Nodup) (hlen : F.length = c)
    (hF : ∀ a ∈ F, a < 306936 ∧ app (fi24T.img t) a = a) :
    ∀ y < 306936, app (fi24T.img t) y = y → y ∈ F := by
  classical
  rw [card_fixset] at hc
  -- relabelled fixed set
  let R : Finset ℕ := (Finset.range 306936).filter fun y => app (fi24T.img t) y = y
  have hR : R.card = c := by
    rw [← hc]
    refine Finset.card_bij (fun y _ => app fi24T.π⁻¹ y) ?_ ?_ ?_
    · intro y hy
      simp only [R, Finset.mem_filter, Finset.mem_range] at hy ⊢
      refine ⟨app_lt _ hy.1, ?_⟩
      have := hy.2
      rw [fi24T.app_img t hy.1] at this
      have h2 := congrArg (app fi24T.π⁻¹) this
      rwa [app_inv_app] at h2
    · intro a ha b hb hab
      simp only [R, Finset.mem_filter, Finset.mem_range] at ha hb
      have := congrArg (app fi24T.π) hab
      rwa [app_app_inv, app_app_inv] at this
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_range] at hz
      refine ⟨app fi24T.π z, ?_, ?_⟩
      · simp only [R, Finset.mem_filter, Finset.mem_range]
        refine ⟨app_lt _ hz.1, ?_⟩
        rw [fi24T.app_img t (app_lt _ hz.1), app_inv_app, hz.2]
      · exact app_inv_app fi24T.π z
  have hsub : F.toFinset ⊆ R := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨h1, h2⟩ := hF a ha
    simp only [R, Finset.mem_filter, Finset.mem_range]
    exact ⟨h1, h2⟩
  have hcard : F.toFinset.card = R.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen, hR]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  intro y hy hfix
  have : y ∈ R := by
    simp only [R, Finset.mem_filter, Finset.mem_range]
    exact ⟨hy, hfix⟩
  rw [← heq, List.mem_toFinset] at this
  exact this

theorem hF_of_fix (t : J) {w : List ℕ} (hw : ∀ l ∈ w, l < 26) (ht : t = wordElt w) {c : ℕ}
    (h : fixOK (planeL CFSG.KD.Fi24Net.NW) w c = true) (F : List ℕ) (hnd : F.Nodup)
    (hlen : F.length = c)
    (hF : ∀ a ∈ F, a < 306936 ∧ app (fi24T.img t) a = a) :
    ∀ y < 306936, app (fi24T.img t) y = y → y ∈ F := by
  have hc := CFSG.LeanEval.Ore.Fi24Fix.fi24_fix_sound hw h
  rw [← ht] at hc
  exact hF_of_card t hc F hnd hlen hF

/-- fixed points are conjugation invariant -/
theorem card_fix_conj (c t : J) :
    Nat.card {x : Fin 306936 // (c * t * c⁻¹) • x = x} = Nat.card {x : Fin 306936 // t • x = x} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAction.toPerm c⁻¹) fun x => ?_)
  simp only [MulAction.toPerm_apply, mul_smul]
  constructor
  · intro h
    have := congrArg (fun z => c⁻¹ • z) h
    simpa [smul_smul] using this
  · intro h
    rw [h]; simp [smul_smul]

theorem img_one : fi24T.img 1 = 1 := by
  unfold Fi24Tables.img
  simp

theorem img_pow (g : J) (m : ℕ) : fi24T.img (g ^ m) = fi24T.img g ^ m := by
  induction m with
  | zero => simpa using img_one
  | succ m ih => rw [pow_succ, fi24T.img_mul, ih, pow_succ]

theorem card_centralizer_conj_le (c g : J) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤
      Nat.card (Subgroup.centralizer ({c * g * c⁻¹} : Set J)) := by
  let f : Subgroup.centralizer ({g} : Set J) → Subgroup.centralizer ({c * g * c⁻¹} : Set J) :=
    fun x => ⟨c * x.1 * c⁻¹, by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      have := Subgroup.mem_centralizer_iff.1 x.2 g (Set.mem_singleton _)
      calc (c * g * c⁻¹) * (c * x.1 * c⁻¹) = c * (g * x.1) * c⁻¹ := by group
        _ = c * (x.1 * g) * c⁻¹ := by rw [this]
        _ = (c * x.1 * c⁻¹) * (c * g * c⁻¹) := by group⟩
  refine Nat.card_le_card_of_injective f fun a b hab => ?_
  have h1 : c * a.1 * c⁻¹ = c * b.1 * c⁻¹ := congrArg (fun z => z.1) hab
  exact Subtype.ext (by simpa using h1)

end CFSG.LeanEval.Ore.Fi24S
