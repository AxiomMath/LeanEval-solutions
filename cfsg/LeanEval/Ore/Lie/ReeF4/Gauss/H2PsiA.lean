module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2PsiDataA
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Defs
public import LeanEval.Ore.Lie.ReeF4.Gauss.RankOneSL2

/-!
# P5 (orbit `A`): `x ↦ y x y⁻¹` for `y = n_A X_A(c) n_A⁻¹` on `radA`, in coordinates
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee CFSG.LieType.Ree.LargeReeInvolution
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Chevalley.RootOps

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- Valuation of the 26 variables: `x_k, σ x_k` (0..23), `c, σ c` (24, 25). -/
@[expose] def xiA (m : ℕ) (c : K) (x : Fin 12 → K) (i : ℕ) : K :=
  if h : i < 12 then x ⟨i, h⟩ else if h2 : i < 24 then largeReeSigma m (x ⟨i - 12, by omega⟩)
  else if i = 24 then c else largeReeSigma m c

theorem polyEval_sigmaA (σ : K →+* K) (hσσ : ∀ c, σ (σ c) = c ^ 2) (ξ : ℕ → K)
    (h1 : ∀ i < 12, ξ (i + 12) = σ (ξ i)) (h24 : ξ 25 = σ (ξ 24))
    {p : Poly} (hp : varsBelow 26 p = true) :
    polyEval ξ (polySubst sigmaVarA p) = σ (polyEval ξ p) := by
  rw [polyEval_polySubst, map_polyEval]
  refine LargeReeInvolution.polyEval_congr fun mo hmo i hi => ?_
  have hi' : i < 26 := by
    simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at hp
    exact hp mo hmo i hi
  unfold sigmaVarA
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
  · have : i = 25 := by omega
    subst this; simp [hs2, h24, hσσ]

theorem psiA_spec (hK : Nat.card K = 2 ^ (2 * m + 1)) (c : K) (x : Fin 12 → K)
    (h0 : x 0 = 0) :
    (relNrepHom K m (blockGen 0) * reeUA hK c * (relNrepHom K m (blockGen 0))⁻¹) *
        ucElt hK x *
        (relNrepHom K m (blockGen 0) * reeUA hK c * (relNrepHom K m (blockGen 0))⁻¹)⁻¹ =
      ucElt hK (fun k => polyEval (xiA m c x) (ZA.getD k [])) := by
  obtain ⟨σ, hσ, hσσ⟩ := exists_sigma hK
  set ξ := xiA m c x with hξ
  have tw : ∀ i < 12, ξ (i + 12) = σ (ξ i) := by
    intro i hi
    simp only [hξ, xiA, show ¬ (i + 12 < 12) by omega, show i + 12 < 24 by omega, hi, dif_pos,
      dif_neg, not_false_eq_true, Nat.add_sub_cancel, hσ]
  have t24 : ξ 25 = σ (ξ 24) := by simp [hξ, xiA, hσ]
  have hzs : ∀ w ∈ zsA, ξ w = 0 := by
    intro w hw
    simp only [zsA, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa [hξ, xiA] using h0
    · have := tw 0 (by norm_num); simp only [Nat.reduceAdd] at this
      rw [this, show ξ 0 = 0 by simpa [hξ, xiA] using h0, map_zero]
  -- the radical element
  have hQ : sylowVec m K x = wordEval K ξ WqA := by
    have e1 : sylowVec m K x = wordEval K ξ sylowWord :=
      (sylowVec_eq_wordEval' x).trans
        (wordEval_congr_below (fun i hi => by
          interval_cases i <;> simp [coordVal, hξ, xiA]) sylowWord_vars)
    rw [e1]
    exact (wordEval_dropWord ξ zsA hzs sylowWord).symm
  -- the Sz element
  have hX : sylowVec m K (Pi.single 0 c) = wordEval K ξ XwA := by
    have e0 : ∀ k : Fin 12, (Pi.single 0 c : Fin 12 → K) k = if k = 0 then c else 0 := by
      intro k
      by_cases a : k = 0
      · subst a; simp
      · simp [Pi.single_apply, a]
    simp only [sylowVec, e0, sylowV, sylowA, sylowB, sylowD, sylowF, sylowH, sylowJ, sylowK, sylowL,
      sylowX, XwA, wordEval, polyEval, monoEval, hξ, xiA]
    norm_num [LargeReeInvolution.largeReeSigma_zero, pinnedX_zero]
    simp only [LargeReeInvolution.monoEval_cons, LargeReeInvolution.monoEval_nil, mul_one, mul_assoc]
    simp [xiA]
  set n := relNrepHom K m (blockGen 0) with hn
  set N : ModGL ReeTag.F4.tag K := (((n : reeFixed ReeTag.F4 K m) : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) with hN
  have hNc : N = canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.blockElt (blockIdx 0)) := rfl
  have hnn : n * n = 1 := relNrepHom_blockGen_mul_self 0
  have hNN : N * N = 1 := congrArg (fun g : reeFixed ReeTag.F4 K m =>
    ((g : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)) hnn
  have hNi : N⁻¹ = N := inv_eq_of_mul_eq_one_right hNN
  have hpermR : ∀ r : ℕ, 24 ≤ r → r ≤ 47 → orbitCertRoot ReeTag.F4.tag (permA.getD (r - 24) 0) =
      ReeTag.F4.blockElt (blockIdx 0) • orbitCertRoot ReeTag.F4.tag r := by
    intro r h1 h2
    have := permA_ok ⟨r - 24, by omega⟩
    simp only [show 24 + (r - 24) = r by omega] at this
    rw [this, ReeTag.blockElt, CFSG.LieType.Ree.wordProd_smul]
    rfl
  have hc1 : N * wordEval K ξ WqA * N⁻¹ = wordEval K ξ (permWordF permA WqA) := by
    rw [hNc]
    exact wordEval_conj ξ _ permA WqA (fun f hf => ⟨(WqA_range f hf).1, (WqA_range f hf).2,
      fun _ => hpermR f.1 (WqA_range f hf).1 (WqA_range f hf).2⟩)
  have hc2 : N * wordEval K ξ (posWord 24 T1A) * N⁻¹ = wordEval K ξ W2A := by
    rw [hNc]
    exact wordEval_conj ξ _ permA (posWord 24 T1A) (fun f hf => ⟨(T1A_range f hf).1,
      (T1A_range f hf).2, fun _ => hpermR f.1 (T1A_range f hf).1 (T1A_range f hf).2⟩)
  have step1 : ∀ Xv Qv : ModGL ReeTag.F4.tag K,
      N * Xv * N⁻¹ * Qv * (N * Xv * N⁻¹)⁻¹ = N * (Xv * (N * Qv * N⁻¹) * Xv⁻¹) * N⁻¹ := by
    intro Xv Qv
    simp only [mul_inv_rev, inv_inv, hNi]
    group
  have hmid : sylowVec m K (Pi.single 0 c) * (N * sylowVec m K x * N⁻¹) *
      (sylowVec m K (Pi.single 0 c))⁻¹ = wordEval K ξ W1A := by
    rw [hQ, hc1, hX, wordEval_inv, W1A, wordEval_append, wordEval_append]
  have key : N * sylowVec m K (Pi.single 0 c) * N⁻¹ * sylowVec m K x *
      (N * sylowVec m K (Pi.single 0 c) * N⁻¹)⁻¹ =
        sylowVec m K (fun k => polyEval ξ (ZA.getD k [])) := by
    rw [step1, hmid, wordEval_eq_posWord c1A ξ, hc2, wordEval_of_collectCheck c2A ξ]
    set z : Fin 12 → K := fun k => polyEval ξ (ZA.getD k []) with hz
    rw [sylowVec_eq_wordEval', wordEval_of_collectCheck sylowT_check]
    refine congrArg List.prod (List.ofFn_inj.2 (funext fun i => ?_))
    congr 1
    set ζ : ℕ → K := fun j => polyEval ξ (substOf ZsubstA j) with hζ
    have h1' : polyEval ξ (T2A.getD i []) = polyEval ζ (sylowT.getD i []) := by
      rw [← c3A i, polyEval_polySubst]
    rw [h1']
    refine LargeReeInvolution.polyEval_congr fun mo hmo j hj => ?_
    have hj24 : j < 24 := by
      have := sylowT_vars i
      simp only [varsBelow, List.all_eq_true, Nat.blt_eq] at this
      exact this mo hmo j hj
    simp only [hζ]
    rw [substOf_ZA ⟨j, hj24⟩]
    have hkey : ∀ k : Fin 12, polyEval ξ (ZA.getD (k + 12) []) =
        largeReeSigma m (polyEval ξ (ZA.getD k [])) := by
      intro k
      rw [← sigA k, polyEval_sigmaA σ hσσ ξ tw t24 (varsA ⟨k, by omega⟩), hσ]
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
  change N * ((reeUA hK c : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) * N⁻¹ *
      ((ucElt hK x : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) *
        (N * ((reeUA hK c : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) * N⁻¹)⁻¹ = _
  unfold reeUA
  rw [ucElt_val hK, ucElt_val hK]
  exact key

theorem neg_root_eq_permA :
    (-orbitCertRoot ReeTag.F4.tag 24 = (ReeTag.F4.reeOrbitWord (0 : Fin 4)).foldr
        (reflect ReeTag.F4.tag) (orbitCertRoot ReeTag.F4.tag 24)) ∧
    (-orbitCertRoot ReeTag.F4.tag 33 = (ReeTag.F4.reeOrbitWord (0 : Fin 4)).foldr
        (reflect ReeTag.F4.tag) (orbitCertRoot ReeTag.F4.tag 33)) := by
  decide +kernel

theorem reeF4Y_eq (hK : Nat.card K = 2 ^ (2 * m + 1)) (c : K) :
    reeF4Y hK c = relNrepHom K m (blockGen 0) * reeUA hK c * (relNrepHom K m (blockGen 0))⁻¹ := by
  haveI : CharP K 2 := ‹CharP K ReeTag.F4.prime›
  refine Subtype.ext (Subtype.ext ?_)
  have hN : (((relNrepHom K m (blockGen 0) : reeFixed ReeTag.F4 K m) :
      adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K) =
        canonicalRep (coxeterSystem ReeTag.F4.tag) K (ReeTag.F4.blockElt (blockIdx 0)) := rfl
  have e : ∀ c' a b : ModGL ReeTag.F4.tag K, c' * (a * b) * c'⁻¹ = (c' * a * c'⁻¹) * (c' * b * c'⁻¹) :=
    fun c' a b => by group
  show (((reeLongRep ReeTag.F4 K m : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K)) *
      ((ucElt hK (Pi.single 0 c) : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) *
      (((reeLongRep ReeTag.F4 K m : adjointGroup ReeTag.F4.tag K) : ModGL ReeTag.F4.tag K))⁻¹ = _
  change _ = ((relNrepHom K m (blockGen 0) : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) *
      ((reeUA hK c : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K) *
      (((relNrepHom K m (blockGen 0) : reeFixed ReeTag.F4 K m).1.1 : ModGL ReeTag.F4.tag K))⁻¹
  unfold reeUA
  rw [ucElt_val hK, hN, sylowVec_single_zero, sylowA, sylowX, sylowX, e, e,
    w0_conj_pinnedX _ (sylowRoot_pos (by norm_num) (by norm_num)).1,
    w0_conj_pinnedX _ (sylowRoot_pos (by norm_num) (by norm_num)).1,
    canonicalRep_mul_pinnedX_mul_inv_of_two CharTwo.two_eq_zero _
      (sylowRoot_pos (by norm_num) (by norm_num)).1,
    canonicalRep_mul_pinnedX_mul_inv_of_two CharTwo.two_eq_zero _
      (sylowRoot_pos (by norm_num) (by norm_num)).1]
  obtain ⟨n1, n2⟩ := neg_root_eq_permA
  have hb : ∀ β : Fin ReeTag.F4.tag.rank → ℤ, ReeTag.F4.blockElt (blockIdx 0) • β =
      (ReeTag.F4.reeOrbitWord (0 : Fin 4)).foldr (reflect ReeTag.F4.tag) β := fun β => by
    rw [ReeTag.blockElt, CFSG.LieType.Ree.wordProd_smul]; rfl
  rw [hb, hb, ← n1, ← n2]

end CFSG.LeanEval.Ore
