module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QS.CoverQ
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.D4.Perm
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.D4.Main

/-!
# Node `lf-QS-d4q`: `AutCover` for a central cover of the adjoint `D4` group (triality)

Abstract triple-slot block lemma (`D4/Triple` for an `AbsFam`) and the cover theorem for `QCtx .D4`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.E NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.D4

open scoped Pointwise

variable {G : Type} [Group G] {K : Type} [Field K] {r : ℕ} {F : AbsFam G K r}

/-- Data of an automorphism acting on simple root elements. -/
@[expose] def AbAct (F : AbsFam G K r) (sg : Bool) (γ : MulAut G) (π : Equiv.Perm (Fin r))
    (α : Fin r → K) (σ : K ≃+* K) : Prop :=
  ∀ j t, γ (F.elt sg j t) = F.elt sg (π j) (α (π j) * σ t)

theorem ab_corr {sg : Bool} {γ : MulAut G} {π : Equiv.Perm (Fin r)}
    {α : Fin r → K} {σ : K ≃+* K} (h : AbAct F sg γ π α σ) (c : G)
    (χ : Fin r → K) (hc : ∀ j t, c * F.elt sg j t * c⁻¹ = F.elt sg j (χ j * t))
    (j : Fin r) (t : K) :
    (MulAut.conj c * γ) (F.elt sg j t) =
      F.elt sg (π j) (χ (π j) * (α (π j) * σ t)) :=
  by rw [MulAut.mul_apply, h j t, MulAut.conj_apply, hc]

theorem ab_one {sg : Bool} {γ : MulAut G} {π : Equiv.Perm (Fin r)}
    {α : Fin r → K} {σ : K ≃+* K} (h : AbAct F sg γ π α σ) (j : Fin r) (t : K) :
    (MulAut.conj (1 : G) * γ) (F.elt sg j t) =
      F.elt sg (π j) (α (π j) * σ t) := by
  have := ab_corr h 1 (fun _ => 1) (fun j t => by simp) j t
  simpa using this

theorem ab_single (d : ℕ) {sg : Bool} {k : Fin r} {γ : MulAut G}
    {π : Equiv.Perm (Fin r)} {α : Fin r → K} {σ : K ≃+* K} (h : AbAct F sg γ π α σ)
    (hk : π k = k) (lam : K) (c : G)
    (hc : ∀ (j : Fin r) (t : K), c * F.elt sg j t * c⁻¹ =
      F.elt sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj c * γ) (F.elt sg k t) =
      F.elt sg k ((α k * lam ^ d) * σ t - t) := by
  unfold twComm
  rw [ab_corr h c _ hc k t, hk, F.neg, ← F.add]
  congr 1
  simp only [if_true]
  ring

theorem ab_pair (d : ℕ) {sg : Bool} {k : Fin r} {γa γb : MulAut G}
    {πa πb : Equiv.Perm (Fin r)} {αa αb : Fin r → K} {σa σb : K ≃+* K}
    (ha : AbAct F sg γa πa αa σa) (hb : AbAct F sg γb πb αb σb) (hk : πb (πa k) = k)
    (lam : K) (c : G)
    (hc : ∀ (j : Fin r) (t : K), c * F.elt sg j t * c⁻¹ =
      F.elt sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj (1 : G) * γa) (F.elt sg k t) *
      twComm (MulAut.conj c * γb) ((MulAut.conj (1 : G) * γa) (F.elt sg k t)) =
      F.elt sg k ((αb k * σb (αa (πa k)) * lam ^ d) * (σa.trans σb) t - t) := by
  rw [← twComm_mul]
  unfold twComm
  rw [MulAut.mul_apply, ab_one ha, ab_corr hb c _ hc, hk, F.neg, ← F.add]
  congr 1
  simp only [if_true, map_mul, RingEquiv.trans_apply]
  ring

theorem ab_triple_step (d : ℕ) {sg : Bool} {k : Fin r} {γa γb γc : MulAut G}
    {πa πb πc : Equiv.Perm (Fin r)} {αa αb αc : Fin r → K} {σa σb σc : K ≃+* K}
    (ha : AbAct F sg γa πa αa σa) (hb : AbAct F sg γb πb αb σb) (hc : AbAct F sg γc πc αc σc)
    (hk : πc (πb (πa k)) = k) (lam : K) (c : G)
    (hch : ∀ (j : Fin r) (t : K), c * F.elt sg j t * c⁻¹ =
      F.elt sg j ((if j = k then (lam ^ d) else 1) * t)) (t : K) :
    twComm (MulAut.conj (1 : G) * γa) (F.elt sg k t) *
      twComm (MulAut.conj (1 : G) * γb)
        ((MulAut.conj (1 : G) * γa) (F.elt sg k t)) *
      twComm (MulAut.conj c * γc) ((MulAut.conj (1 : G) * γb)
        ((MulAut.conj (1 : G) * γa) (F.elt sg k t))) =
      F.elt sg k ((αc k * σc (αb (πb (πa k))) * σc (σb (αa (πa k))) * lam ^ d) *
        ((σa.trans σb).trans σc) t - t) := by
  have e : ∀ (x : G) (δa δb δc : MulAut G),
      twComm δa x * twComm δb (δa x) * twComm δc (δb (δa x)) = twComm (δc * (δb * δa)) x := by
    intro x δa δb δc
    rw [twComm_mul δc (δb * δa), twComm_mul δb δa]
    rfl
  rw [e]
  have key : ((MulAut.conj c * γc) * ((MulAut.conj (1 : G) * γb) *
      (MulAut.conj (1 : G) * γa))) (F.elt sg k t) =
      F.elt sg k (lam ^ d * (αc k * σc (αb (πb (πa k)) * σb (αa (πa k) * σa t)))) := by
    show (MulAut.conj c * γc) ((MulAut.conj (1 : G) * γb)
      ((MulAut.conj (1 : G) * γa) (F.elt sg k t))) = _
    rw [ab_one ha, ab_one hb, ab_corr hc c _ hch, hk]
    simp only [if_true]
  unfold twComm
  rw [key, F.neg, ← F.add]
  congr 1
  simp only [map_mul, RingEquiv.trans_apply]
  ring

theorem ab_triple (d : ℕ) (sg : Bool) (k : Fin r)
    (htor : ∀ lam : Kˣ, ∃ h : G, ∀ (j : Fin r) (t : K),
      h * F.elt sg j t * h⁻¹ = F.elt sg j ((if j = k then ((lam : K) ^ d) else 1) * t))
    (γa γb γc : MulAut G) (πa πb πc : Equiv.Perm (Fin r))
    (αa αb αc : Fin r → K) (σa σb σc : K ≃+* K)
    (hαa : ∀ j, αa j ≠ 0) (hαb : ∀ j, αb j ≠ 0) (hαc : ∀ j, αc j ≠ 0)
    (ha : AbAct F sg γa πa αa σa) (hb : AbAct F sg γb πb αb σb) (hc : AbAct F sg γc πc αc σc)
    (hcases : πa k = k ∨ πb k = k ∨ πc k = k ∨ πb (πa k) = k ∨ πc (πb k) = k ∨
      πc (πb (πa k)) = k) :
    ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ lam : Kˣ,
      ∃ ca cb cc : G, ∀ t : K, ∃ xa xb xc : G,
        twComm (MulAut.conj ca * γa) xa * twComm (MulAut.conj cb * γb) xb *
          twComm (MulAut.conj cc * γc) xc =
          F.elt sg k ((μ * (lam : K) ^ d) * φ t - t) := by
  have t1 : ∀ (γ : MulAut G), twComm (MulAut.conj (1 : G) * γ)
      (1 : G) = 1 := fun γ => by simp [twComm]
  rcases hcases with h | h | h | h | h | h
  · refine ⟨αa k, hαa k, σa, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨c, 1, 1, fun t => ⟨F.elt sg k t, 1, 1, ?_⟩⟩
    rw [ab_single d ha h (lam : K) c hh t, t1, t1, mul_one, mul_one]
  · refine ⟨αb k, hαb k, σb, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, c, 1, fun t => ⟨1, F.elt sg k t, 1, ?_⟩⟩
    rw [ab_single d hb h (lam : K) c hh t, t1, t1, one_mul, mul_one]
  · refine ⟨αc k, hαc k, σc, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, 1, c, fun t => ⟨1, 1, F.elt sg k t, ?_⟩⟩
    rw [ab_single d hc h (lam : K) c hh t, t1, t1, one_mul, one_mul]
  · refine ⟨αb k * σb (αa (πa k)), mul_ne_zero (hαb k) ((map_ne_zero σb).2 (hαa _)),
      σa.trans σb, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, c, 1, fun t => ⟨F.elt sg k t,
      (MulAut.conj (1 : G) * γa) (F.elt sg k t), 1, ?_⟩⟩
    rw [ab_pair d ha hb h (lam : K) c hh t, t1, mul_one]
  · refine ⟨αc k * σc (αb (πb k)), mul_ne_zero (hαc k) ((map_ne_zero σc).2 (hαb _)),
      σb.trans σc, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, 1, c, fun t => ⟨1, F.elt sg k t,
      (MulAut.conj (1 : G) * γb) (F.elt sg k t), ?_⟩⟩
    rw [t1, one_mul, ab_pair d hb hc h (lam : K) c hh t]
  · refine ⟨αc k * σc (αb (πb (πa k))) * σc (σb (αa (πa k))),
      mul_ne_zero (mul_ne_zero (hαc k) ((map_ne_zero σc).2 (hαb _)))
        ((map_ne_zero σc).2 ((map_ne_zero σb).2 (hαa _))),
      (σa.trans σb).trans σc, fun lam => ?_⟩
    obtain ⟨c, hh⟩ := htor lam
    refine ⟨1, 1, c, fun t => ⟨F.elt sg k t,
      (MulAut.conj (1 : G) * γa) (F.elt sg k t),
      (MulAut.conj (1 : G) * γb)
        ((MulAut.conj (1 : G) * γa) (F.elt sg k t)), ?_⟩⟩
    exact ab_triple_step d ha hb hc h (lam : K) c hh t


/-- Standard class for the triality family. -/
@[expose] def AbStdD (F : AbsFam G K Tag.D4.rank) : Set (MulAut G) :=
  {γ | ∃ (π : Equiv.Perm (Fin Tag.D4.rank)) (m : Bool → Fin Tag.D4.rank → Kˣ) (σ : K ≃+* K),
    (∀ i j, Tag.D4.cartan (π i) (π j) = Tag.D4.cartan i j) ∧
    ∀ sg j t, γ (F.elt sg j t) = F.elt sg (π j) (((m sg (π j) : Kˣ) : K) * σ t)}

theorem abs_block_D4 [Finite K] (F : AbsFam G K Tag.D4.rank) (hK : 2 * (2 + 1) < Nat.card K)
    (sg : Bool) (k : Fin Tag.D4.rank)
    (htor : ∀ lam : Kˣ, ∃ h : G, ∀ (j : Fin Tag.D4.rank) (t : K),
      h * F.elt sg j t * h⁻¹ = F.elt sg j ((if j = k then ((lam : K) ^ 2) else 1) * t)) :
    StdCover (Set.range (F.elt sg k)) (AbStdD F) ((2 + 2) * 3) := by
  intro γ hγ
  have hdat := fun i => hγ i
  choose π a σ hπ hAct using hdat
  have hpair := fun l : Fin (2 + 2) => ab_triple 2 sg k htor
    (γ (finProdFinEquiv (l, 0))) (γ (finProdFinEquiv (l, 1))) (γ (finProdFinEquiv (l, 2)))
    (π _) (π _) (π _) (fun j => ((a _ sg j : Kˣ) : K)) (fun j => ((a _ sg j : Kˣ) : K))
    (fun j => ((a _ sg j : Kˣ) : K)) (σ _) (σ _) (σ _)
    (fun j => Units.ne_zero _) (fun j => Units.ne_zero _) (fun j => Units.ne_zero _)
    (hAct _ sg) (hAct _ sg) (hAct _ sg)
    (d4_perm_cases _ _ _ (hπ _) (hπ _) (hπ _) k)
  choose μ hμ φ hcc using hpair
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := 2 + 2) (c := 2) (by omega) hK φ μ hμ
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  choose ca cb cc hxx using fun l => hcc l (Units.mk0 (lam l) (hne l))
  refine ⟨fun i => ![ca (finProdFinEquiv.symm i).1, cb (finProdFinEquiv.symm i).1,
    cc (finProdFinEquiv.symm i).1] (finProdFinEquiv.symm i).2, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := hsur y
  choose xa xb xc hxe using fun l => hxx l (t l)
  refine ⟨fun i => ![xa (finProdFinEquiv.symm i).1, xb (finProdFinEquiv.symm i).1,
    xc (finProdFinEquiv.symm i).1] (finProdFinEquiv.symm i).2, fun _ => Set.mem_univ _, ?_⟩
  rw [prodFin_blocks]
  have : ∀ l : Fin (2 + 2), (prodFin fun j : Fin 3 => twComm (MulAut.conj
      (![ca (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        cb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        cc (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2) * γ (finProdFinEquiv (l, j)))
      (![xa (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        xb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        xc (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2)) =
      F.elt sg k ((μ l * (Units.mk0 (lam l) (hne l) : K) ^ 2) * φ l (t l) - t l) := by
    intro l
    simp only [Equiv.symm_apply_apply, prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    simpa [mul_assoc] using hxe l
  simp only [this]
  rw [F.prod]
  congr 1

namespace QCtx

variable {K : Type} [Field K] [Finite K] {Q : Type} [Group Q] (C : QCtx Tag.D4 K Q)

theorem aut_formD (β : MulAut Q) : ∃ g : Q, ∃ γ ∈ AbStdD C.fam, β = MulAut.conj g * γ := by
  obtain ⟨γb, hγb, gb, hbeta⟩ := AutForm.af_D4_std_form K (C.bar β)
  have hkc : C.ι.ker ≤ Subgroup.center Q := C.kerEq.le
  obtain ⟨γ, hγ⟩ := lift_aut C.closed C.perf C.ι C.surj hkc γb
  obtain ⟨g, hg⟩ := C.surj gb
  have hβ' : ∀ x, C.ι ((MulAut.conj g * γ) x) = C.ι (β x) := by
    intro x
    calc C.ι ((MulAut.conj g * γ) x)
        = (MulAut.conj gb * γb) (C.ι x) := by
          simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, hg, hγ]
      _ = C.bar β (C.ι x) := by rw [hbeta]
      _ = C.ι (β x) := C.bar_spec β x
  refine ⟨g, γ, ?_, ?_⟩
  · obtain ⟨π, a, σ, hπ, hAct⟩ := d4_act K γb hγb
    refine ⟨π, fun sg j => if sg then (a j)⁻¹ else a j, σ, hπ, fun sg j t => ?_⟩
    have key : γ (C.q sg j t) = C.q sg (π j) (acoef sg a (π j) * σ t) := by
      apply C.p_unique
      · rw [hγ, C.q_ι, C.q_ι]
        exact hAct sg j t
      · rw [← map_pow, C.q_pow_char, map_one]
      · exact C.q_pow_char _ _ _
    show γ (C.q sg j t) = C.q sg (π j) _
    rw [key]
    cases sg <;> simp [acoef]
  · have hf : (β : Q →* Q) = ((MulAut.conj g * γ : MulAut Q) : Q →* Q) := by
      apply central_dev_eq C.perf
      intro x
      have : C.ι ((((MulAut.conj g * γ : MulAut Q) : Q →* Q) x)⁻¹ * (β : Q →* Q) x) = 1 := by
        simp only [map_mul, map_inv]
        change (C.ι ((MulAut.conj g * γ) x))⁻¹ * C.ι (β x) = 1
        rw [hβ', inv_mul_cancel]
      rw [← C.kerEq]
      exact this
    exact MulEquiv.ext fun x => congrArg (fun f : Q →* Q => f x) hf

theorem block_QD (hK : 2 * (2 + 1) < Nat.card K) (sg : Bool) (k : Fin Tag.D4.rank) :
    StdCover (Set.range (C.q sg k)) (AbStdD C.fam) ((2 + 2) * 3) :=
  abs_block_D4 C.fam hK sg k (fun lam => by
    obtain ⟨hb, hhb⟩ := d4_torus_sg K sg k lam
    exact C.tor_lift sg _ hb hhb)

end QCtx

theorem stdCover_QD :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K], 6 < Nat.card K → ∀ (Q : Type) [Group Q]
      (C : QCtx Tag.D4 K Q), StdCover (Set.univ : Set Q) (AbStdD C.fam) (N * ((2 + 2) * 3)) := by
  obtain ⟨N0, hN0⟩ := ex_decomp Tag.D4
  refine ⟨N0 + 5 * Tag.D4.rank, fun K _ _ hK Q _ C => ?_⟩
  obtain ⟨k, sg, g, hg⟩ := hN0 K
  choose gt hgt using fun j => C.surj (g j)
  have hGblk := fun j : Fin N0 => (C.block_QD hK (sg j) (k j)).conj (gt j)
  have hSG := StdCover.prod (𝒜 := AbStdD C.fam) (N := N0) (L := (2 + 2) * 3)
    (fun j => MulAut.conj (gt j) '' Set.range (C.q (sg j) (k j))) hGblk
  have hH : ∀ a : Fin Tag.D4.rank, StdCover
      (Set.range (C.q false a) * Set.range (C.q true a) * Set.range (C.q false a) *
        Set.range (C.q true a) * Set.range (C.q false a)) (AbStdD C.fam)
      ((2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3) :=
    fun a => stdCover_mul (stdCover_mul (stdCover_mul (stdCover_mul (C.block_QD hK false a)
      (C.block_QD hK true a)) (C.block_QD hK false a)) (C.block_QD hK true a))
      (C.block_QD hK false a)
  have hST := StdCover.prod (𝒜 := AbStdD C.fam) (N := Tag.D4.rank)
    (L := (2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3)
    (fun a => Set.range (C.q false a) * Set.range (C.q true a) * Set.range (C.q false a) *
        Set.range (C.q true a) * Set.range (C.q false a)) hH
  have hall := stdCover_mul hSG hST
  have hlen : N0 * ((2 + 2) * 3) + Tag.D4.rank * ((2 + 2) * 3 + (2 + 2) * 3 + (2 + 2) * 3 +
      (2 + 2) * 3 + (2 + 2) * 3) = (N0 + 5 * Tag.D4.rank) * ((2 + 2) * 3) := by ring
  rw [hlen] at hall
  refine StdCover.mono_set hall ?_
  intro x _
  obtain ⟨t, ht⟩ := hg (C.ι x)
  set y : Q := prodFin fun j : Fin N0 => gt j * C.q (sg j) (k j) (t j) * (gt j)⁻¹ with hy
  have hιy : C.ι y = C.ι x := by
    rw [hy, map_prodFin, ht]
    unfold patProd
    simp only [map_mul, map_inv, hgt, C.q_ι]
  have hz : y⁻¹ * x ∈ C.ι.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hιy, inv_mul_cancel]
  obtain ⟨u, hu⟩ := C.pat _ hz
  have hmemG : ∀ j, gt j * C.q (sg j) (k j) (t j) * (gt j)⁻¹ ∈
      MulAut.conj (gt j) '' Set.range (C.q (sg j) (k j)) :=
    fun j => ⟨_, ⟨t j, rfl⟩, by simp [MulAut.conj_apply]⟩
  have hmemT : ∀ a : Fin Tag.D4.rank, C.q false a (u a) * C.q true a (-((u a)⁻¹ : Kˣ)) *
      C.q false a ((u a : K) - 1) * C.q true a 1 * C.q false a (-1) ∈
      Set.range (C.q false a) * Set.range (C.q true a) * Set.range (C.q false a) *
        Set.range (C.q true a) * Set.range (C.q false a) :=
    fun a => Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩)
      ⟨_, rfl⟩) ⟨_, rfl⟩) ⟨_, rfl⟩
  exact ⟨y, ⟨fun j => gt j * C.q (sg j) (k j) (t j) * (gt j)⁻¹, hmemG, rfl⟩, y⁻¹ * x,
    ⟨fun a => C.q false a (u a) * C.q true a (-((u a)⁻¹ : Kˣ)) *
      C.q false a ((u a : K) - 1) * C.q true a 1 * C.q false a (-1), hmemT, hu⟩, by group⟩

theorem autCover_QD :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K], 6 < Nat.card K → ∀ (Q : Type) [Group Q]
      (C : QCtx Tag.D4 K Q), AutCover Q (N * ((2 + 2) * 3)) := by
  obtain ⟨N, hN⟩ := stdCover_QD
  exact ⟨N, fun K _ _ hK Q _ C =>
    autCover_of_stdCover (fun β => C.aut_formD β) (hN K hK Q C)⟩

end NikolovSegal.Quasisimple.LargeField.QS
