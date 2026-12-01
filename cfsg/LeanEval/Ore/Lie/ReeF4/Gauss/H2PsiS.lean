module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiDataS
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs

/-!
# P5 (orbit `S`): `x ↦ y x y⁻¹` for `y = n X_S(t,v) n⁻¹` on `radS`, in coordinates
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee CFSG.LieType.Ree.LargeReeInvolution
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Chevalley.RootOps

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Valuation of the 28 variables: `x_k, σ x_k` (0..23), `t, v, σ t, σ v` (24..27). -/
@[expose] def xiS (m : ℕ) (t v : K) (x : Fin 12 → K) (i : ℕ) : K :=
  if h : i < 12 then x ⟨i, h⟩ else if h2 : i < 24 then largeReeSigma m (x ⟨i - 12, by omega⟩)
  else if i = 24 then t else if i = 25 then v else if i = 26 then largeReeSigma m t
  else largeReeSigma m v

theorem polyEval_sigmaS (σ : K →+* K) (hσσ : ∀ c, σ (σ c) = c ^ 2) (ξ : ℕ → K)
    (h1 : ∀ i < 12, ξ (i + 12) = σ (ξ i)) (h24 : ξ 26 = σ (ξ 24)) (h25 : ξ 27 = σ (ξ 25))
    {p : Poly} (hp : varsBelow 28 p = true) :
    polyEval ξ (polySubst sigmaVarS p) = σ (polyEval ξ p) := by
  rw [polyEval_polySubst, map_polyEval]
  refine LargeReeInvolution.polyEval_congr fun mo hmo i hi => ?_
  have hi' : i < 28 := by
    simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at hp
    exact hp mo hmo i hi
  unfold sigmaVarS
  have hs : ∀ a : ℕ, polyEval ξ [[a]] = ξ a := fun a => by
    simp [polyEval, monoEval]
  have hs2 : ∀ a : ℕ, polyEval ξ [[a, a]] = ξ a ^ 2 := fun a => by
    simp [polyEval, monoEval, sq]
  by_cases a : i < 12
  · simp only [a, if_true, hs]; exact h1 i a
  by_cases b : i < 24
  · simp only [a, b, if_false, if_true, hs2]
    have e : ξ i = σ (ξ (i - 12)) := by
      have := h1 (i - 12) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
    rw [e, hσσ]
  by_cases c : i = 24
  · subst c; simp [hs, h24]
  by_cases d : i = 25
  · subst d; simp [hs, h25]
  by_cases e : i = 26
  · subst e; simp [hs2, h24, hσσ]
  · have : i = 27 := by omega
    subst this; simp [hs2, h25, hσσ]

theorem psiS_spec (hK : Nat.card K = 2 ^ (2 * m + 1)) (t v : K) (x : Fin 12 → K)
    (h1 : x 1 = 0) (h2 : x 2 = 0) :
    (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹) *
        ucElt hK x *
        (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹)⁻¹ =
      ucElt hK (fun k => polyEval (xiS m t v x) (ZS.getD k [])) := by
  obtain ⟨σ, hσ, hσσ⟩ := exists_sigma hK
  set ξ := xiS m t v x with hξ
  have tw : ∀ i < 12, ξ (i + 12) = σ (ξ i) := by
    intro i hi
    simp only [hξ, xiS, show ¬ (i + 12 < 12) by omega, show i + 12 < 24 by omega, hi, dif_pos,
      dif_neg, not_false_eq_true, Nat.add_sub_cancel, hσ]
  have t24 : ξ 26 = σ (ξ 24) := by simp [hξ, xiS, hσ]
  have t25 : ξ 27 = σ (ξ 25) := by simp [hξ, xiS, hσ]
  have hzs : ∀ w ∈ zsS, ξ w = 0 := by
    intro w hw
    simp only [zsS, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · simpa [hξ, xiS] using h1
    · simpa [hξ, xiS] using h2
    · have := tw 1 (by norm_num); simp only [Nat.reduceAdd] at this
      rw [this, show ξ 1 = 0 by simpa [hξ, xiS] using h1, map_zero]
    · have := tw 2 (by norm_num); simp only [Nat.reduceAdd] at this
      rw [this, show ξ 2 = 0 by simpa [hξ, xiS] using h2, map_zero]
  -- the radical element
  have hQ : sylowVec m K x = wordEval K ξ WqS := by
    have e1 : sylowVec m K x = wordEval K ξ sylowWord :=
      (sylowVec_eq_wordEval' x).trans
        (wordEval_congr_below (fun i hi => by
          interval_cases i <;> simp [coordVal, hξ, xiS]) sylowWord_vars)
    rw [e1]
    exact (wordEval_dropWord ξ zsS hzs sylowWord).symm
  -- the Sz element
  have hX : sylowVec m K (Pi.single 1 t + Pi.single 2 v) = wordEval K ξ XwS := by
    have e0 : ∀ k : Fin 12, (Pi.single 1 t + Pi.single 2 v : Fin 12 → K) k =
        if k = 1 then t else if k = 2 then v else 0 := by
      intro k
      by_cases a : k = 1
      · subst a; simp
      · by_cases b : k = 2
        · subst b; simp
        · simp [Pi.single_apply, a, b]
    simp only [sylowVec, e0, sylowV, sylowA, sylowB, sylowD, sylowF, sylowH, sylowJ, sylowK, sylowL,
      sylowX, XwS, wordEval, polyEval, monoEval, hξ, xiS]
    norm_num [LargeReeInvolution.largeReeSigma_zero, pinnedX_zero]
    simp only [LargeReeInvolution.monoEval_cons, LargeReeInvolution.monoEval_nil, mul_one, mul_assoc]
    simp [xiS]
    rw [add_comm (largeReeSigma m v)]
    ring_nf
  set n := relNrepHom K m (blockGen 1) with hn
  set N : ModGL ReeTag.F4.tag K := (((n : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) with hN
  have hNc : N = canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.blockElt (blockIdx 1)) := rfl
  have hnn : n * n = 1 := relNrepHom_blockGen_mul_self 1
  have hNN : N * N = 1 := congrArg (fun g : reeFixed ReeTag.F4 K m =>
    ((g : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)) hnn
  have hNi : N⁻¹ = N := inv_eq_of_mul_eq_one_right hNN
  have hpermR : ∀ r : ℕ, 24 ≤ r → r ≤ 47 → orbitCertRoot ReeTag.F4.tag (permS.getD (r - 24) 0) =
      ReeTag.F4.blockElt (blockIdx 1) • orbitCertRoot ReeTag.F4.tag r := by
    intro r h1 h2
    have := permS_ok ⟨r - 24, by omega⟩
    simp only [show 24 + (r - 24) = r by omega] at this
    rw [this, ReeTag.blockElt, CFSG.LieType.Ree.wordProd_smul]
    rfl
  have hc1 : N * wordEval K ξ WqS * N⁻¹ = wordEval K ξ (permWordF permS WqS) := by
    rw [hNc]
    exact wordEval_conj ξ _ permS WqS (fun f hf => ⟨(WqS_range f hf).1, (WqS_range f hf).2,
      fun _ => hpermR f.1 (WqS_range f hf).1 (WqS_range f hf).2⟩)
  have hc2 : N * wordEval K ξ (posWord 24 T1S) * N⁻¹ = wordEval K ξ W2S := by
    rw [hNc]
    exact wordEval_conj ξ _ permS (posWord 24 T1S) (fun f hf => ⟨(T1S_range f hf).1,
      (T1S_range f hf).2, fun _ => hpermR f.1 (T1S_range f hf).1 (T1S_range f hf).2⟩)
  have step1 : ∀ Xv Qv : ModGL ReeTag.F4.tag K,
      N * Xv * N⁻¹ * Qv * (N * Xv * N⁻¹)⁻¹ = N * (Xv * (N * Qv * N⁻¹) * Xv⁻¹) * N⁻¹ := by
    intro Xv Qv
    simp only [mul_inv_rev, inv_inv, hNi]
    group
  have hmid : sylowVec m K (Pi.single 1 t + Pi.single 2 v) * (N * sylowVec m K x * N⁻¹) *
      (sylowVec m K (Pi.single 1 t + Pi.single 2 v))⁻¹ = wordEval K ξ W1S := by
    rw [hQ, hc1, hX, wordEval_inv, W1S, wordEval_append, wordEval_append]
  have key : N * sylowVec m K (Pi.single 1 t + Pi.single 2 v) * N⁻¹ * sylowVec m K x *
      (N * sylowVec m K (Pi.single 1 t + Pi.single 2 v) * N⁻¹)⁻¹ =
        sylowVec m K (fun k => polyEval ξ (ZS.getD k [])) := by
    rw [step1, hmid, wordEval_eq_posWord c1S ξ, hc2, wordEval_of_collectCheck c2S ξ]
    set z : Fin 12 → K := fun k => polyEval ξ (ZS.getD k []) with hz
    rw [sylowVec_eq_wordEval', wordEval_of_collectCheck sylowT_check]
    refine congrArg List.prod (List.ofFn_inj.2 (funext fun i => ?_))
    congr 1
    set ζ : ℕ → K := fun j => polyEval ξ (substOf ZsubstS j) with hζ
    have h1' : polyEval ξ (T2S.getD i []) = polyEval ζ (sylowT.getD i []) := by
      rw [← c3S i, polyEval_polySubst]
    rw [h1']
    refine LargeReeInvolution.polyEval_congr fun mo hmo j hj => ?_
    have hj24 : j < 24 := by
      have := sylowT_vars i
      simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at this
      exact this mo hmo j hj
    simp only [hζ]
    rw [substOf_ZS ⟨j, hj24⟩]
    have hkey : ∀ k : Fin 12, polyEval ξ (ZS.getD (k + 12) []) =
        largeReeSigma m (polyEval ξ (ZS.getD k [])) := by
      intro k
      rw [← sigS k, polyEval_sigmaS σ hσσ ξ tw t24 t25 (varsS ⟨k, by omega⟩), hσ]
    have hcv : ∀ k : Fin 12, coordVal m (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8)
        (z 9) (z 10) (z 11) (k + 12) = largeReeSigma m (z k) := by
      intro k; fin_cases k <;> simp [coordVal]
    by_cases hj12 : j < 12
    · simp only [hz]
      interval_cases j <;> simp [coordVal]
    · obtain ⟨k, hk⟩ : ∃ k : Fin 12, j = k + 12 := ⟨⟨j - 12, by omega⟩, by simp; omega⟩
      subst hk
      rw [hkey k, hcv k]
  refine Subtype.ext (Subtype.ext ?_)
  rw [ucElt_val hK]
  change N * ((reeXS hK t v : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) * N⁻¹ *
      ((ucElt hK x : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) *
        (N * ((reeXS hK t v : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) * N⁻¹)⁻¹ = _
  unfold reeXS
  rw [ucElt_val hK, ucElt_val hK]
  exact key

/-- Coordinate `0` of the `Y_S`-conjugate: `x₀ + x₃ t + x₅ (t σt + v) + x₉ (t² σt + t v + σv)`. -/
theorem ZS_zero : ZS.getD 0 [] =
    [[0], [3, 24], [5, 24, 26], [5, 25], [9, 24, 24, 26], [9, 24, 25], [9, 27]] := by decide +kernel

theorem psiS_coord0 (hK : Nat.card K = 2 ^ (2 * m + 1)) (t v : K) (x : Fin 12 → K)
    (h1 : x 1 = 0) (h2 : x 2 = 0) :
    ∃ y : Fin 12 → K,
      (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹) *
        ucElt hK x *
        (relNrepHom K m (blockGen 1) * reeXS hK t v * (relNrepHom K m (blockGen 1))⁻¹)⁻¹ =
          ucElt hK y ∧
      y 0 = x 0 + x 3 * t + x 5 * (t * largeReeSigma m t + v) +
        x 9 * (t ^ 2 * largeReeSigma m t + t * v + largeReeSigma m v) := by
  refine ⟨_, psiS_spec hK t v x h1 h2, ?_⟩
  show polyEval (xiS m t v x) (ZS.getD 0 []) = _
  rw [ZS_zero]
  simp only [LargeReeInvolution.polyEval_cons, LargeReeInvolution.polyEval_nil,
    LargeReeInvolution.monoEval_cons, LargeReeInvolution.monoEval_nil]
  simp [xiS]
  ring

end CFSG.LeanEval.Ore
