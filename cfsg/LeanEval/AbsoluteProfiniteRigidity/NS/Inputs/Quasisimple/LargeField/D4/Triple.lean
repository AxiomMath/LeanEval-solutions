module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.D4.Perm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.FG.Block

/-!
# Node `lf-D4-triple`: three corrected automorphisms produce one scalar map on `X_k`/`Y_k`

Abstract data `γ (rootElt sg j t) = rootElt sg (π j) (α (π j) * σ t)`.  One of: a single slot fixes
`k`, a consecutive pair or the triple returns `k`; correction `h(lam)` on the last used slot, the
earlier used slots uncorrected, unused slots `x = 1`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.D4

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.FG

variable {τ : Tag} {K : Type} [Field K]

/-- Data of an automorphism acting on simple root elements. -/
@[expose] def Act (sg : Bool) (γ : MulAut (adjointGroup τ K)) (π : Equiv.Perm (Fin τ.rank))
    (α : Fin τ.rank → K) (σ : K ≃+* K) : Prop :=
  ∀ j t, γ (rootElt τ K sg j t) = rootElt τ K sg (π j) (α (π j) * σ t)

theorem act_corr {sg : Bool} {γ : MulAut (adjointGroup τ K)} {π : Equiv.Perm (Fin τ.rank)}
    {α : Fin τ.rank → K} {σ : K ≃+* K} (h : Act sg γ π α σ) (c : adjointGroup τ K)
    (χ : Fin τ.rank → K) (hc : ∀ j t, c * rootElt τ K sg j t * c⁻¹ = rootElt τ K sg j (χ j * t))
    (j : Fin τ.rank) (t : K) :
    (MulAut.conj c * γ) (rootElt τ K sg j t) =
      rootElt τ K sg (π j) (χ (π j) * (α (π j) * σ t)) :=
  fg_conj_act sg c χ hc γ π α (fun _ => σ) j t (h j t)

theorem act_one {sg : Bool} {γ : MulAut (adjointGroup τ K)} {π : Equiv.Perm (Fin τ.rank)}
    {α : Fin τ.rank → K} {σ : K ≃+* K} (h : Act sg γ π α σ) (j : Fin τ.rank) (t : K) :
    (MulAut.conj (1 : adjointGroup τ K) * γ) (rootElt τ K sg j t) =
      rootElt τ K sg (π j) (α (π j) * σ t) := by
  have := act_corr h 1 (fun _ => 1) (fun j t => by simp) j t
  simpa using this

theorem single_gen (d : ℕ) {sg : Bool} {k : Fin τ.rank} {γ : MulAut (adjointGroup τ K)}
    {π : Equiv.Perm (Fin τ.rank)} {α : Fin τ.rank → K} {σ : K ≃+* K} (h : Act sg γ π α σ)
    (hk : π k = k) (lam : K) (c : adjointGroup τ K)
    (hc : ∀ (j : Fin τ.rank) (t : K), c * rootElt τ K sg j t * c⁻¹ =
      rootElt τ K sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj c * γ) (rootElt τ K sg k t) =
      rootElt τ K sg k ((α k * lam ^ d) * σ t - t) := by
  unfold twComm
  rw [act_corr h c _ hc k t, hk, rootElt_neg, ← rootElt_add]
  congr 1
  simp only [if_true]
  ring

theorem pair_gen (d : ℕ) {sg : Bool} {k : Fin τ.rank} {γa γb : MulAut (adjointGroup τ K)}
    {πa πb : Equiv.Perm (Fin τ.rank)} {αa αb : Fin τ.rank → K} {σa σb : K ≃+* K}
    (ha : Act sg γa πa αa σa) (hb : Act sg γb πb αb σb) (hk : πb (πa k) = k)
    (lam : K) (c : adjointGroup τ K)
    (hc : ∀ (j : Fin τ.rank) (t : K), c * rootElt τ K sg j t * c⁻¹ =
      rootElt τ K sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t) *
      twComm (MulAut.conj c * γb) ((MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t)) =
      rootElt τ K sg k ((αb k * σb (αa (πa k)) * lam ^ d) * (σa.trans σb) t - t) := by
  rw [← twComm_mul]
  unfold twComm
  rw [MulAut.mul_apply, act_one ha, act_corr hb c _ hc, hk, rootElt_neg, ← rootElt_add]
  congr 1
  simp only [if_true, map_mul, RingEquiv.trans_apply]
  ring

theorem triple_step (d : ℕ) {sg : Bool} {k : Fin τ.rank} {γa γb γc : MulAut (adjointGroup τ K)}
    {πa πb πc : Equiv.Perm (Fin τ.rank)} {αa αb αc : Fin τ.rank → K} {σa σb σc : K ≃+* K}
    (ha : Act sg γa πa αa σa) (hb : Act sg γb πb αb σb) (hc : Act sg γc πc αc σc)
    (hk : πc (πb (πa k)) = k) (lam : K) (c : adjointGroup τ K)
    (hch : ∀ (j : Fin τ.rank) (t : K), c * rootElt τ K sg j t * c⁻¹ =
      rootElt τ K sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t) *
      twComm (MulAut.conj (1 : adjointGroup τ K) * γb)
        ((MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t)) *
      twComm (MulAut.conj c * γc) ((MulAut.conj (1 : adjointGroup τ K) * γb)
        ((MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t))) =
      rootElt τ K sg k ((αc k * σc (αb (πb (πa k))) * σc (σb (αa (πa k))) * lam ^ d) *
        ((σa.trans σb).trans σc) t - t) := by
  have e : ∀ (x : adjointGroup τ K) (δa δb δc : MulAut (adjointGroup τ K)),
      twComm δa x * twComm δb (δa x) * twComm δc (δb (δa x)) = twComm (δc * (δb * δa)) x := by
    intro x δa δb δc
    rw [twComm_mul δc (δb * δa), twComm_mul δb δa]
    rfl
  rw [e]
  have key : ((MulAut.conj c * γc) * ((MulAut.conj (1 : adjointGroup τ K) * γb) *
      (MulAut.conj (1 : adjointGroup τ K) * γa))) (rootElt τ K sg k t) =
      rootElt τ K sg k (lam ^ d * (αc k * σc (αb (πb (πa k)) * σb (αa (πa k) * σa t)))) := by
    show (MulAut.conj c * γc) ((MulAut.conj (1 : adjointGroup τ K) * γb)
      ((MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t))) = _
    rw [act_one ha, act_one hb, act_corr hc c _ hch, hk]
    simp only [if_true]
  unfold twComm
  rw [key, rootElt_neg, ← rootElt_add]
  congr 1
  simp only [map_mul, RingEquiv.trans_apply]
  ring

theorem triple_gen (d : ℕ) (sg : Bool) (k : Fin τ.rank)
    (htor : ∀ lam : Kˣ, ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * rootElt τ K sg j t * h⁻¹ = rootElt τ K sg j ((if j = k then ((lam : K) ^ d) else 1) * t))
    (γa γb γc : MulAut (adjointGroup τ K)) (πa πb πc : Equiv.Perm (Fin τ.rank))
    (αa αb αc : Fin τ.rank → K) (σa σb σc : K ≃+* K)
    (hαa : ∀ j, αa j ≠ 0) (hαb : ∀ j, αb j ≠ 0) (hαc : ∀ j, αc j ≠ 0)
    (ha : Act sg γa πa αa σa) (hb : Act sg γb πb αb σb) (hc : Act sg γc πc αc σc)
    (hcases : πa k = k ∨ πb k = k ∨ πc k = k ∨ πb (πa k) = k ∨ πc (πb k) = k ∨
      πc (πb (πa k)) = k) :
    ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ lam : Kˣ,
      ∃ ca cb cc : adjointGroup τ K, ∀ t : K, ∃ xa xb xc : adjointGroup τ K,
        twComm (MulAut.conj ca * γa) xa * twComm (MulAut.conj cb * γb) xb *
          twComm (MulAut.conj cc * γc) xc =
          rootElt τ K sg k ((μ * (lam : K) ^ d) * φ t - t) := by
  have t1 : ∀ (γ : MulAut (adjointGroup τ K)), twComm (MulAut.conj (1 : adjointGroup τ K) * γ)
      (1 : adjointGroup τ K) = 1 := fun γ => by simp [twComm]
  rcases hcases with h | h | h | h | h | h
  · refine ⟨αa k, hαa k, σa, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨c, 1, 1, fun t => ⟨rootElt τ K sg k t, 1, 1, ?_⟩⟩
    rw [single_gen d ha h (lam : K) c hh t, t1, t1, mul_one, mul_one]
  · refine ⟨αb k, hαb k, σb, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, c, 1, fun t => ⟨1, rootElt τ K sg k t, 1, ?_⟩⟩
    rw [single_gen d hb h (lam : K) c hh t, t1, t1, one_mul, mul_one]
  · refine ⟨αc k, hαc k, σc, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, 1, c, fun t => ⟨1, 1, rootElt τ K sg k t, ?_⟩⟩
    rw [single_gen d hc h (lam : K) c hh t, t1, t1, one_mul, one_mul]
  · refine ⟨αb k * σb (αa (πa k)), mul_ne_zero (hαb k) ((map_ne_zero σb).2 (hαa _)),
      σa.trans σb, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, c, 1, fun t => ⟨rootElt τ K sg k t,
      (MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t), 1, ?_⟩⟩
    rw [pair_gen d ha hb h (lam : K) c hh t, t1, mul_one]
  · refine ⟨αc k * σc (αb (πb k)), mul_ne_zero (hαc k) ((map_ne_zero σc).2 (hαb _)),
      σb.trans σc, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, 1, c, fun t => ⟨1, rootElt τ K sg k t,
      (MulAut.conj (1 : adjointGroup τ K) * γb) (rootElt τ K sg k t), ?_⟩⟩
    rw [t1, one_mul, pair_gen d hb hc h (lam : K) c hh t]
  · refine ⟨αc k * σc (αb (πb (πa k))) * σc (σb (αa (πa k))),
      mul_ne_zero (mul_ne_zero (hαc k) ((map_ne_zero σc).2 (hαb _)))
        ((map_ne_zero σc).2 ((map_ne_zero σb).2 (hαa _))),
      (σa.trans σb).trans σc, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, 1, c, fun t => ⟨rootElt τ K sg k t,
      (MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t),
      (MulAut.conj (1 : adjointGroup τ K) * γb)
        ((MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t)), ?_⟩⟩
    exact triple_step d ha hb hc h (lam : K) c hh t

end NikolovSegal.Quasisimple.LargeField.D4
