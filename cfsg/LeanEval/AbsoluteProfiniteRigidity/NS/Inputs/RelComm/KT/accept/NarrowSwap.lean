module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.accept.NarrowComb

/-! # One bad chief factor of the narrow section is a swapped pair (NS12 Lemma 3.7)

`N/M` a bad chief factor of `G` (non-abelian, `< 3` components) with no `N`-simple structure
(`hns`, from `G0.not_simple_of_le_finG0`); `A ⊴ G`, `A M = N`, and `A ∩ M` central modulo `K`
in `N`.  Then `[Ā,Ā]` (bar = image in `G/K`) is a *swapped pair*: two commuting quasisimple
groups (the preimages of the two components) interchanged by some generator `gᵢ`
(otherwise all `gᵢ` normalise a component, which is then normal in `G/K`, contradicting
chiefness).  The components are those of `Comp.IsMinS`; `Z = (A ∩ M)K/K` is central in `Ā`. -/

@[expose] public section

namespace NikolovSegal.RelComm.AcceptSeries

universe u


open KeyThm
open scoped commutatorElement

section CentralExt

/-- A perfect central extension of a quasisimple group is quasisimple. -/
theorem isQuasisimple_of_central_ext {E C : Type u} [Group E] [Group C] (φ : E →* C)
    (hφ : Function.Surjective φ) (hk : ∀ z, φ z = 1 → z ∈ Subgroup.center E)
    (hE : commutator E = ⊤) (hC : IsQuasisimple C) : IsQuasisimple E := by
  refine ⟨hE, ?_⟩
  -- preimage of the centre is central
  have hpre : ∀ x, φ x ∈ Subgroup.center C → x ∈ Subgroup.center E := by
    intro x hx
    have hcomm : ∀ y, ⁅x, y⁆ ∈ Subgroup.center E := fun y => hk _ (by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        ((Subgroup.mem_center_iff.mp hx (φ y)).symm))
    let f : E →* E :=
      { toFun := fun y => ⁅x, y⁆
        map_one' := by simp
        map_mul' := fun y y' => by
          have hc := Subgroup.mem_center_iff.mp (hcomm y')
          simp only [commutatorElement_def] at hc ⊢
          calc x * (y * y') * x⁻¹ * (y * y')⁻¹
              = (x * y * x⁻¹) * (x * y' * x⁻¹ * y'⁻¹) * y⁻¹ := by group
            _ = (x * y * x⁻¹) * y⁻¹ * (x * y' * x⁻¹ * y'⁻¹) := by
              rw [mul_assoc (x * y * x⁻¹), ← hc y⁻¹, ← mul_assoc]
            _ = _ := by group }
    have hr : f.range ≤ Subgroup.center E := by
      rintro _ ⟨y, rfl⟩; exact hcomm y
    have hbot : Subgroup.map f ⊤ = ⊥ := by
      conv_lhs => rw [← hE, commutator_def]
      rw [Subgroup.map_commutator, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a ha
      rw [Subgroup.mem_centralizer_iff]
      intro b hb
      obtain ⟨y, _, rfl⟩ := ha
      exact (Subgroup.mem_center_iff.mp (hr ⟨y, rfl⟩) b)
    rw [Subgroup.mem_center_iff]
    intro y
    have : f y = 1 := by
      have h2 : f y ∈ Subgroup.map f ⊤ := ⟨y, trivial, rfl⟩
      rw [hbot] at h2; exact h2
    exact (commutatorElement_eq_one_iff_mul_comm.mp this).symm
  have hc : Subgroup.center E ≤ (Subgroup.center C).comap φ := by
    intro z hz
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro c
    obtain ⟨y, rfl⟩ := hφ c
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz y]
  let f := QuotientGroup.map (Subgroup.center E) (Subgroup.center C) φ hc
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [QuotientGroup.eq_one_iff]
      refine hpre x ?_
      have : f (x : E ⧸ Subgroup.center E) = (φ x : C ⧸ Subgroup.center C) := rfl
      rw [this, QuotientGroup.eq_one_iff] at hq
      exact hq
  have hsurj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H c =>
      obtain ⟨y, rfl⟩ := hφ c
      exact ⟨y, rfl⟩
  haveI := hC.2
  exact (MulEquiv.ofBijective f ⟨hinj, hsurj⟩).isSimpleGroup

end CentralExt


section Lift

variable {Q R : Type u} [Group Q] [Group R]

/-- Commutators ignore factors that are central in `E`. -/
theorem comm_mul_cen {E : Subgroup Q} {a b c d : Q} (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E)
    (hd : d ∈ E) (hcc : ∀ w ∈ E, c * w = w * c) (hdc : ∀ w ∈ E, d * w = w * d) :
    ⁅c * a, d * b⁆ = ⁅a, b⁆ := by
  have h1 : ∀ w ∈ E, c * w * c⁻¹ = w := fun w hw => by rw [hcc w hw]; group
  have h2 : ∀ w ∈ E, d * w * d⁻¹ = w := fun w hw => by rw [hdc w hw]; group
  have h3 : ∀ x ∈ E, x * d * x⁻¹ = d := fun x hx => by rw [← hdc x hx]; group
  have hw : a * (d * b) * a⁻¹ ∈ E := E.mul_mem (E.mul_mem ha (E.mul_mem hd hb)) (E.inv_mem ha)
  have hw2 : a * b * a⁻¹ * b⁻¹ ∈ E :=
    E.mul_mem (E.mul_mem (E.mul_mem ha hb) (E.inv_mem ha)) (E.inv_mem hb)
  calc ⁅c * a, d * b⁆ = c * (a * (d * b) * a⁻¹) * c⁻¹ * (d * b)⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = (a * d * a⁻¹) * (a * b * a⁻¹ * b⁻¹) * d⁻¹ := by rw [h1 _ hw]; group
    _ = ⁅a, b⁆ := by rw [h3 a ha, h2 _ hw2, commutatorElement_def]


/-- `E ∩ ψ⁻¹ B'`. -/
def Ea (ψ : Q →* R) (E : Subgroup Q) (B' : Subgroup R) : Subgroup Q := E ⊓ B'.comap ψ

/-- Lifting two components through a central extension:  `E ⊴ Q` maps onto the minimal normal
`B` of `R` with kernel central in `E`, `B₁ B₂` the only two components of `B`;  then
`[E,E] = S₁ ⊔ S₂` with `S_a = [E_a,E_a]` commuting quasisimple groups, and every `q` whose image
swaps the components swaps the `S_a`. -/
theorem swap_of_central_ext [Finite R] (ψ : Q →* R) (E : Subgroup Q) [E.Normal]
    (hcen : ∀ z ∈ E, ψ z = 1 → ∀ e ∈ E, z * e = e * z)
    (B B₁ B₂ : Subgroup R) [B.Normal] (hB : E.map ψ = B)
    (hZN : ⊥ < B) (hperf : ⁅B, B⁆ = B)
    (hmin : ∀ J : Subgroup R, J.Normal → ⊥ ≤ J → J ≤ B → J = ⊥ ∨ J = B)
    (h₁ : QSS.Comp.IsMinS B ⊥ B₁) (h₂ : QSS.Comp.IsMinS B ⊥ B₂) (hne : B₁ ≠ B₂)
    (hall : ∀ P, QSS.Comp.IsMinS B ⊥ P → P = B₁ ∨ P = B₂) :
    ∃ S₁ S₂ : Subgroup Q, IsQuasisimple S₁ ∧ IsQuasisimple S₂ ∧
      (∀ s ∈ S₁, ∀ t ∈ S₂, s * t = t * s) ∧ ⁅E, E⁆ = S₁ ⊔ S₂ ∧
      ∀ q : Q, QSS.Comp.cj (ψ q) B₁ = B₂ →
        (∀ s ∈ S₁, q⁻¹ * s * q ∈ S₂) ∧ (∀ t ∈ S₂, q⁻¹ * t * q ∈ S₁) := by
  classical
  have hBsurj : ∀ b ∈ B, ∃ e ∈ E, ψ e = b := fun b hb => by
    rw [← hB] at hb; obtain ⟨e, he, rfl⟩ := hb; exact ⟨e, he, rfl⟩
  have hsup : ∀ P, QSS.Comp.IsMinS B ⊥ P → ⁅P, P⁆ = P := fun P hP => by
    have := hP.sup_eq hZN bot_le hperf hmin
    simpa using this
  have hEmem : ∀ {x y : Q}, x ∈ E → y ∈ E → ⁅x, y⁆ ∈ E := fun hx hy =>
    E.mul_mem (E.mul_mem (E.mul_mem hx hy) (E.inv_mem hx)) (E.inv_mem hy)
  have key : ∀ P, QSS.Comp.IsMinS B ⊥ P →
      (∀ b ∈ P, ∃ s ∈ ⁅Ea ψ E P, Ea ψ E P⁆, ψ s = b) ∧
      (∀ s ∈ ⁅Ea ψ E P, Ea ψ E P⁆, ψ s ∈ P) ∧ ⁅Ea ψ E P, Ea ψ E P⁆ ≤ Ea ψ E P ∧
      IsQuasisimple ↥⁅Ea ψ E P, Ea ψ E P⁆ := by
    intro P hP
    have hPB : P ≤ B := hP.2.1
    set EP := Ea ψ E P with hEP
    have hEPE : EP ≤ E := inf_le_left
    have hEPmem : ∀ x ∈ EP, x ∈ E ∧ ψ x ∈ P := fun x hx => hx
    have hSle : ⁅EP, EP⁆ ≤ EP := Subgroup.commutator_le_self _
    have hmapEP : ∀ b ∈ P, ∃ e ∈ EP, ψ e = b := fun b hb => by
      obtain ⟨e, he, rfl⟩ := hBsurj b (hPB hb)
      exact ⟨e, ⟨he, hb⟩, rfl⟩
    have hmapEP' : EP.map ψ = P := le_antisymm
      (by rintro _ ⟨e, he, rfl⟩; exact he.2)
      (fun b hb => let ⟨e, he, h⟩ := hmapEP b hb; ⟨e, he, h⟩)
    have hmapS : ∀ b ∈ P, ∃ s ∈ ⁅EP, EP⁆, ψ s = b := fun b hb => by
      have : b ∈ ⁅EP.map ψ, EP.map ψ⁆ := by rw [hmapEP', hsup P hP]; exact hb
      rw [← Subgroup.map_commutator] at this
      obtain ⟨s, hs, rfl⟩ := this
      exact ⟨s, hs, rfl⟩
    have hSP : ∀ s ∈ ⁅EP, EP⁆, ψ s ∈ P := fun s hs => (hSle hs).2
    have hperfS : ⁅⁅EP, EP⁆, ⁅EP, EP⁆⁆ = ⁅EP, EP⁆ := by
      refine le_antisymm (Subgroup.commutator_le_self _) ?_
      rw [Subgroup.commutator_le]
      intro x hx y hy
      obtain ⟨s, hs, hsx⟩ := hmapS (ψ x) hx.2
      obtain ⟨s', hs', hsy⟩ := hmapS (ψ y) hy.2
      have hsE : s ∈ E := hEPE (hSle hs)
      have hs'E : s' ∈ E := hEPE (hSle hs')
      have hζ : (x * s⁻¹) ∈ E := E.mul_mem hx.1 (E.inv_mem hsE)
      have hζ' : (y * s'⁻¹) ∈ E := E.mul_mem hy.1 (E.inv_mem hs'E)
      have hψζ : ψ (x * s⁻¹) = 1 := by rw [map_mul, map_inv, hsx]; simp
      have hψζ' : ψ (y * s'⁻¹) = 1 := by rw [map_mul, map_inv, hsy]; simp
      have e1 : x = (x * s⁻¹) * s := by group
      have e2 : y = (y * s'⁻¹) * s'  := by group
      rw [e1, e2, comm_mul_cen hsE hs'E hζ hζ' (hcen _ hζ hψζ) (hcen _ hζ' hψζ')]
      exact Subgroup.commutator_mem_commutator hs hs'
    refine ⟨hmapS, hSP, hSle, ?_⟩
    have hq : IsQuasisimple ↥P := by
      have := hP.isQuasisimple hZN bot_le hperf hmin
      rwa [hsup P hP] at this
    set S := ⁅EP, EP⁆ with hS
    let φ : ↥S →* ↥P := (ψ.comp S.subtype).codRestrict P (fun s => hSP s s.2)
    refine isQuasisimple_of_central_ext φ ?_ ?_ ?_ hq
    · intro b
      obtain ⟨s, hs, hsb⟩ := hmapS b b.2
      exact ⟨⟨s, hs⟩, Subtype.ext hsb⟩
    · intro z hz
      rw [Subgroup.mem_center_iff]
      intro g
      have hz1 : ψ (z : Q) = 1 := congrArg Subtype.val hz
      exact Subtype.ext (hcen _ (hEPE (hSle z.2)) hz1 _ (hEPE (hSle g.2))).symm
    · rw [commutator_def]
      apply Subgroup.map_injective S.subtype_injective
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, S.range_subtype, hperfS]
  obtain ⟨hs1, hp1, hle1, hq1⟩ := key B₁ h₁
  obtain ⟨hs2, hp2, hle2, hq2⟩ := key B₂ h₂
  have hE₁E : Ea ψ E B₁ ≤ E := inf_le_left
  have hE₂E : Ea ψ E B₂ ≤ E := inf_le_left
  have hcommB : ∀ s ∈ B₁, ∀ t ∈ B₂, s * t = t * s := fun s hs t ht => by
    have := h₁.comm_le h₂ hne (Subgroup.commutator_mem_commutator hs ht)
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp this)
  let Zc : Subgroup Q := E ⊓ ψ.ker
  have hEE : ∀ P P', QSS.Comp.IsMinS B ⊥ P → QSS.Comp.IsMinS B ⊥ P' → P ≠ P' →
      ⁅Ea ψ E P, Ea ψ E P'⁆ ≤ Zc := by
    intro P P' hP hP' hPP
    rw [Subgroup.commutator_le]
    intro x hx y hy
    refine ⟨hEmem hx.1 hy.1, ?_⟩
    show ψ ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    have := hP.comm_le hP' hPP
      (Subgroup.commutator_mem_commutator (show ψ x ∈ P from hx.2) (show ψ y ∈ P' from hy.2))
    exact Subgroup.mem_bot.mp this
  have hzz : ∀ X Y W : Subgroup Q, ⁅X, Y⁆ ≤ Zc → W ≤ E → ⁅⁅X, Y⁆, W⁆ ≤ ⊥ := by
    intro X Y W hXY hW
    rw [Subgroup.commutator_le]
    intro z hz w hw
    rw [Subgroup.mem_bot]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hcen z (hXY hz).1 (hXY hz).2 w (hW hw))
  have hcommS : ∀ s ∈ ⁅Ea ψ E B₁, Ea ψ E B₁⁆, ∀ t ∈ ⁅Ea ψ E B₂, Ea ψ E B₂⁆, s * t = t * s := by
    have h3 : ⁅⁅Ea ψ E B₁, Ea ψ E B₁⁆, Ea ψ E B₂⁆ ≤ ⊥ :=
      three_sub ⊥ _ _ _ (hzz _ _ _ (hEE B₁ B₂ h₁ h₂ hne) hE₁E)
        (hzz _ _ _ (hEE B₂ B₁ h₂ h₁ hne.symm) hE₁E)
    intro s hs t ht
    have := h3 (Subgroup.commutator_mem_commutator hs (hle2 ht))
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp this)
  have hBle : B ≤ B₁ ⊔ B₂ := by
    rw [← QSS.Comp.iSup_minS hZN bot_le hperf hmin]
    refine iSup_le fun P => ?_
    rcases hall P P.2 with h | h
    · rw [h]; exact le_sup_left
    · rw [h]; exact le_sup_right
  have hsupS : ⁅E, E⁆ = ⁅Ea ψ E B₁, Ea ψ E B₁⁆ ⊔ ⁅Ea ψ E B₂, Ea ψ E B₂⁆ := by
    apply le_antisymm
    · have dec : ∀ x ∈ E, ∃ a ∈ ⁅Ea ψ E B₁, Ea ψ E B₁⁆ ⊔ ⁅Ea ψ E B₂, Ea ψ E B₂⁆, a ∈ E ∧
          x * a⁻¹ ∈ E ∧ ψ (x * a⁻¹) = 1 := by
        intro x hx
        have hxB : ψ x ∈ B := by rw [← hB]; exact ⟨x, hx, rfl⟩
        obtain ⟨b₁, hb₁, b₂, hb₂, hbb⟩ := mem_sup_of_commute hcommB (hBle hxB)
        obtain ⟨s₁, hs₁, hψ₁⟩ := hs1 b₁ hb₁
        obtain ⟨s₂, hs₂, hψ₂⟩ := hs2 b₂ hb₂
        have hs₁E : s₁ ∈ E := hE₁E (hle1 hs₁)
        have hs₂E : s₂ ∈ E := hE₂E (hle2 hs₂)
        refine ⟨s₁ * s₂, Subgroup.mul_mem_sup hs₁ hs₂, E.mul_mem hs₁E hs₂E,
          E.mul_mem hx (E.inv_mem (E.mul_mem hs₁E hs₂E)), ?_⟩
        rw [map_mul, map_inv, map_mul, hψ₁, hψ₂, hbb]; simp
      rw [Subgroup.commutator_le]
      intro x hx y hy
      obtain ⟨a, ha, haE, hζ, hψζ⟩ := dec x hx
      obtain ⟨b, hb, hbE, hζ', hψζ'⟩ := dec y hy
      rw [show x = (x * a⁻¹) * a by group, show y = (y * b⁻¹) * b by group,
        comm_mul_cen haE hbE hζ hζ' (hcen _ hζ hψζ) (hcen _ hζ' hψζ')]
      exact (Subgroup.commutator_le_self _) (Subgroup.commutator_mem_commutator ha hb)
    · exact sup_le (Subgroup.commutator_mono hE₁E hE₁E) (Subgroup.commutator_mono hE₂E hE₂E)
  have hconj : ∀ P P' : Subgroup R, ∀ q : Q, QSS.Comp.cj (ψ q) P' = P →
      ∀ s ∈ ⁅Ea ψ E P, Ea ψ E P⁆, q⁻¹ * s * q ∈ ⁅Ea ψ E P', Ea ψ E P'⁆ := by
    intro P P' q hPP' s hs
    let f : Q →* Q := (MulAut.conj q⁻¹).toMonoidHom
    have hf : ∀ x, f x = q⁻¹ * x * q := fun x => by simp [f, MulAut.conj_apply]
    have hmem : ∀ x ∈ Ea ψ E P, f x ∈ Ea ψ E P' := by
      intro x hx
      rw [hf]
      refine ⟨?_, ?_⟩
      · simpa using (inferInstance : E.Normal).conj_mem x hx.1 q⁻¹
      · have h2 : ψ x ∈ P := hx.2
        show ψ (q⁻¹ * x * q) ∈ P'
        rw [map_mul, map_mul, map_inv]
        rw [← hPP'] at h2
        exact QSS.Comp.mem_cj.mp h2
    have hle : ⁅Ea ψ E P, Ea ψ E P⁆ ≤ (⁅Ea ψ E P', Ea ψ E P'⁆).comap f := by
      rw [Subgroup.commutator_le]
      intro x hx y hy
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (hmem x hx) (hmem y hy)
    have := hle hs
    rw [Subgroup.mem_comap, hf] at this
    exact this
  refine ⟨_, _, hq1, hq2, hcommS, hsupS, fun q hq => ?_⟩
  have hq' : QSS.Comp.cj (ψ q) B₂ = B₁ := by
    rcases hall _ (h₂.conj (ψ q)) with h | h
    · exact h
    · exfalso
      apply hne
      have := congrArg (QSS.Comp.cj (ψ q)⁻¹) (h.trans hq.symm)
      rw [QSS.Comp.cj_inv_cj, QSS.Comp.cj_inv_cj] at this
      exact this.symm
  exact ⟨hconj B₁ B₂ q hq', hconj B₂ B₁ q hq⟩

end Lift


section RSide

variable {R : Type u} [Group R] [Finite R]

/-- A minimal normal non-abelian `B` with `< 3` components and an `B`-invariant subgroup strictly
between `⊥` and `B` has exactly two components. -/
theorem exists_two_components (B : Subgroup R) [B.Normal] (hZN : ⊥ < B) (hperf : ⁅B, B⁆ = B)
    (hmin : ∀ J : Subgroup R, J.Normal → ⊥ ≤ J → J ≤ B → J = ⊥ ∨ J = B)
    (hle : Nat.card {P : Subgroup R // QSS.Comp.IsMinS B ⊥ P} ≤ 2)
    (M' : Subgroup R) (h1 : ⊥ < M') (h2 : M' < B) (h3 : B ≤ Subgroup.normalizer (M' : Set R)) :
    ∃ B₁ B₂ : Subgroup R, QSS.Comp.IsMinS B ⊥ B₁ ∧ QSS.Comp.IsMinS B ⊥ B₂ ∧ B₁ ≠ B₂ ∧
      ∀ P, QSS.Comp.IsMinS B ⊥ P → P = B₁ ∨ P = B₂ := by
  classical
  haveI : Finite (Subgroup R) := Finite.of_injective _ SetLike.coe_injective
  have hex : ∃ B₁ B₂ : Subgroup R, QSS.Comp.IsMinS B ⊥ B₁ ∧ QSS.Comp.IsMinS B ⊥ B₂ ∧ B₁ ≠ B₂ := by
    by_contra hcon
    have hsub : ∀ P P', QSS.Comp.IsMinS B ⊥ P → QSS.Comp.IsMinS B ⊥ P' → P = P' :=
      fun P P' hP hP' => by_contra fun hne => hcon ⟨P, P', hP, hP', hne⟩
    obtain ⟨K, ⟨hK0, hKM, hKn⟩, hKmin⟩ := (wellFounded_lt (α := Subgroup R)).has_min
      {K | ⊥ < K ∧ K ≤ M' ∧ B ≤ Subgroup.normalizer (K : Set R)} ⟨M', h1, le_rfl, h3⟩
    have hK : QSS.Comp.IsMinS B ⊥ K := by
      refine ⟨hK0, hKM.trans h2.le, hKn, fun K' hZK hK'K hK'n => ?_⟩
      rcases eq_or_lt_of_le hZK with h | h
      · exact Or.inl h.symm
      · right
        by_contra hne
        exact hKmin K' ⟨h, hK'K.trans hKM, hK'n⟩ (lt_of_le_of_ne hK'K hne)
    have hBK : B ≤ K := by
      rw [← QSS.Comp.iSup_minS hZN bot_le hperf hmin]
      exact iSup_le fun P => (hsub P K P.2 hK).le
    exact lt_irrefl _ ((hKM.trans_lt h2).trans_le hBK)
  obtain ⟨B₁, B₂, hB₁, hB₂, hne⟩ := hex
  refine ⟨B₁, B₂, hB₁, hB₂, hne, fun P hP => ?_⟩
  by_contra hcon
  push Not at hcon
  haveI : Fintype {P : Subgroup R // QSS.Comp.IsMinS B ⊥ P} := Fintype.ofFinite _
  have h3le : 3 ≤ Nat.card {P : Subgroup R // QSS.Comp.IsMinS B ⊥ P} := by
    rw [Nat.card_eq_fintype_card]
    have h3 : ({⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨P, hP⟩} :
        Finset {P : Subgroup R // QSS.Comp.IsMinS B ⊥ P}).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, fun h => hne (congrArg Subtype.val h),
        fun h => hcon.1 (congrArg Subtype.val h).symm,
        fun h => hcon.2 (congrArg Subtype.val h).symm, rfl⟩
    exact h3 ▸ Finset.card_le_univ _
  omega

end RSide

section Transfer

variable {G : Type u} [Group G]

theorem comap_bot_mk (M : Subgroup G) [M.Normal] :
    (⊥ : Subgroup (G ⧸ M)).comap (QuotientGroup.mk' M) = M := QuotientGroup.ker_mk' M

theorem isMinS_comap (M N : Subgroup G) [M.Normal] [N.Normal] (hMN : M ≤ N)
    (P : Subgroup (G ⧸ M)) (hP : QSS.Comp.IsMinS (N.map (QuotientGroup.mk' M)) ⊥ P) :
    QSS.Comp.IsMinS N M (P.comap (QuotientGroup.mk' M)) := by
  obtain ⟨h0, hPB, hn, hmin⟩ := hP
  have hsurj := QuotientGroup.mk'_surjective M
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : M ≤ P.comap (QuotientGroup.mk' M) := fun m hm => by
      have h1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      show QuotientGroup.mk' M m ∈ P
      rw [h1]; exact P.one_mem
    refine lt_of_le_of_ne hle fun h => ?_
    apply h0.ne
    refine le_antisymm bot_le (fun z hz => ?_)
    obtain ⟨g, rfl⟩ := hsurj z
    have : g ∈ P.comap (QuotientGroup.mk' M) := hz
    rw [← h] at this
    exact (QuotientGroup.eq_one_iff g).mpr this
  · intro x hx
    obtain ⟨n, hn', hnx⟩ := hPB hx
    have h1 : n⁻¹ * x ∈ M := QuotientGroup.eq.mp hnx
    have : n * (n⁻¹ * x) ∈ N := N.mul_mem hn' (hMN h1)
    simpa using this
  · rw [Subgroup.le_normalizer_iff]
    intro n hn' k hk
    show QuotientGroup.mk' M (n * k * n⁻¹) ∈ P
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.le_normalizer_iff.mp hn) _ ⟨n, hn', rfl⟩ _ hk
  · intro K hMK hKP hKn
    have hKn' : N.map (QuotientGroup.mk' M) ≤
        Subgroup.normalizer ((K.map (QuotientGroup.mk' M) : Subgroup (G ⧸ M)) : Set (G ⧸ M)) := by
      rw [Subgroup.le_normalizer_iff]
      rintro _ ⟨n, hn', rfl⟩ _ ⟨k, hk, rfl⟩
      exact ⟨n * k * n⁻¹, (Subgroup.le_normalizer_iff.mp hKn) n hn' k hk, by simp⟩
    have hmapK : K.map (QuotientGroup.mk' M) ≤ P := by
      rintro _ ⟨k, hk, rfl⟩; exact hKP hk
    have hKeq : K = (K.map (QuotientGroup.mk' M)).comap (QuotientGroup.mk' M) := by
      rw [QuotientGroup.comap_map_mk']; exact (sup_eq_right.mpr hMK).symm
    rcases hmin _ bot_le hmapK hKn' with h | h
    · left; rw [hKeq, h]; exact comap_bot_mk M
    · right; rw [hKeq, h]

theorem card_comp_le [Finite G] (M N : Subgroup G) [M.Normal] [N.Normal] (hMN : M ≤ N) :
    Nat.card {P : Subgroup (G ⧸ M) // QSS.Comp.IsMinS (N.map (QuotientGroup.mk' M)) ⊥ P} ≤
      Nat.card {P : Subgroup G // QSS.Comp.IsMinS N M P} := by
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  refine Nat.card_le_card_of_injective
    (fun P => ⟨P.1.comap (QuotientGroup.mk' M), isMinS_comap M N hMN P.1 P.2⟩) ?_
  intro P P' h
  exact Subtype.ext (Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
    (congrArg Subtype.val h))

/-- Facts on the chief factor `N/M` as a minimal normal subgroup of `G/M`. -/
theorem badBelow_quot [Finite G] (M N : Subgroup G) [N.Normal] (hM : IsBadBelow N M) :
    haveI := hM.1
    (⊥ < N.map (QuotientGroup.mk' M)) ∧ ⁅N.map (QuotientGroup.mk' M), N.map (QuotientGroup.mk' M)⁆ =
        N.map (QuotientGroup.mk' M) ∧
      (∀ J : Subgroup (G ⧸ M), J.Normal → ⊥ ≤ J → J ≤ N.map (QuotientGroup.mk' M) →
        J = ⊥ ∨ J = N.map (QuotientGroup.mk' M)) ∧
      Nat.card {P : Subgroup (G ⧸ M) //
        QSS.Comp.IsMinS (N.map (QuotientGroup.mk' M)) ⊥ P} ≤ 2 := by
  haveI := hM.1
  obtain ⟨-, hMN, hchief, hnc, hcard⟩ := hM
  have hsurj := QuotientGroup.mk'_surjective M
  have hmapM : M.map (QuotientGroup.mk' M) = ⊥ :=
    by rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hmin : ∀ J : Subgroup (G ⧸ M), J.Normal → ⊥ ≤ J → J ≤ N.map (QuotientGroup.mk' M) →
      J = ⊥ ∨ J = N.map (QuotientGroup.mk' M) := by
    intro J hJ _ hJB
    haveI : (J.comap (QuotientGroup.mk' M)).Normal := hJ.comap _
    have hMJ : M ≤ J.comap (QuotientGroup.mk' M) := fun m hm => by
      have h1 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      show QuotientGroup.mk' M m ∈ J
      rw [h1]; exact J.one_mem
    have hJN : J.comap (QuotientGroup.mk' M) ≤ N := by
      intro x hx
      have := Subgroup.comap_mono (f := QuotientGroup.mk' M) hJB hx
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hMN.le] at this
      exact this
    have hJ' := Subgroup.map_comap_eq_self_of_surjective hsurj J
    rcases hchief _ inferInstance hMJ hJN with h | h
    · left; rw [← hJ', h, hmapM]
    · right; rw [← hJ', h]
  have hZN : ⊥ < N.map (QuotientGroup.mk' M) := by
    refine lt_of_le_of_ne bot_le fun h => hMN.not_ge fun n hn => ?_
    have : QuotientGroup.mk' M n ∈ N.map (QuotientGroup.mk' M) := ⟨n, hn, rfl⟩
    rw [← h] at this
    exact (QuotientGroup.eq_one_iff n).mp (Subgroup.mem_bot.mp this)
  refine ⟨hZN, ?_, hmin, ?_⟩
  · haveI : (N.map (QuotientGroup.mk' M)).Normal := Subgroup.Normal.map inferInstance _ hsurj
    rcases hmin _ (Subgroup.commutator_normal _ _) bot_le (Subgroup.commutator_le_self _) with h | h
    · exfalso
      apply hnc
      rw [← Subgroup.map_commutator] at h
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
    · exact h
  · have := card_comp_le M N hMN.le
    omega

end Transfer

theorem narrow_swap {G : Type u} [Group G] [Finite G] {r : ℕ} (g : Fin r → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (K N M A : Subgroup G) [K.Normal] [N.Normal]
    [M.Normal] [A.Normal] (hKD : K ≤ A ⊓ M) (hDN : ⁅A ⊓ M, N⁆ ≤ K) (hAN : A ≤ N)
    (hAM : A ⊔ M = N) (hM : IsBadBelow N M)
    (hns : ∃ M' : Subgroup G, M < M' ∧ M' < N ∧ ∀ a ∈ N, ∀ m ∈ M', a * m * a⁻¹ ∈ M') :
    ∃ i, IsSwapPair ⁅A.map (QuotientGroup.mk' K), A.map (QuotientGroup.mk' K)⁆
      ((g i : G) : G ⧸ K) := by
  classical
  have hMN : M < N := hM.2.1
  have hKM : K ≤ M := hKD.trans inf_le_right
  obtain ⟨hZN, hperf, hmin, hcard⟩ := badBelow_quot M N hM
  obtain ⟨M', hMM', hM'N, hM'inv⟩ := hns
  let mkM := QuotientGroup.mk' M
  have hsurjM := QuotientGroup.mk'_surjective M
  have hsurjK := QuotientGroup.mk'_surjective K
  haveI hBn : (N.map mkM).Normal := Subgroup.Normal.map inferInstance _ hsurjM
  -- transfer `hns`
  have hM'' : ⊥ < M'.map mkM := by
    obtain ⟨x, hx, hxM⟩ := SetLike.exists_of_lt hMM'
    refine lt_of_le_of_ne bot_le fun h => hxM ?_
    have : mkM x ∈ M'.map mkM := ⟨x, hx, rfl⟩
    rw [← h] at this
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp this)
  have hM''B : M'.map mkM < N.map mkM := by
    refine lt_of_le_of_ne (Subgroup.map_mono hM'N.le) fun h => hM'N.ne ?_
    have := congrArg (Subgroup.comap mkM) h
    rw [QuotientGroup.comap_map_mk', QuotientGroup.comap_map_mk', sup_eq_right.mpr hMM'.le,
      sup_eq_right.mpr hMN.le] at this
    exact this
  have hM''n : N.map mkM ≤ Subgroup.normalizer ((M'.map mkM : Subgroup (G ⧸ M)) : Set (G ⧸ M)) := by
    rw [Subgroup.le_normalizer_iff]
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    exact ⟨n * m * n⁻¹, hM'inv n hn m hm, by simp⟩
  obtain ⟨B₁, B₂, h₁, h₂, hne, hall⟩ :=
    exists_two_components (N.map mkM) hZN hperf hmin hcard _ hM'' hM''B hM''n
  -- the map `G/K → G/M`
  let ψ : G ⧸ K →* G ⧸ M := QuotientGroup.map K M (MonoidHom.id G) (by simpa using hKM)
  have hψ : ψ.comp (QuotientGroup.mk' K) = mkM := by ext x; rfl
  haveI hEn : (A.map (QuotientGroup.mk' K)).Normal := Subgroup.Normal.map inferInstance _ hsurjK
  have hcen : ∀ z ∈ A.map (QuotientGroup.mk' K), ψ z = 1 → ∀ e ∈ A.map (QuotientGroup.mk' K),
      z * e = e * z := by
    rintro _ ⟨a, ha, rfl⟩ hz _ ⟨b, hb, rfl⟩
    have haM : a ∈ M := (QuotientGroup.eq_one_iff a).mp hz
    have : ⁅a, b⁆ ∈ K := hDN (Subgroup.commutator_mem_commutator ⟨ha, haM⟩ (hAN hb))
    have h1 : QuotientGroup.mk' K ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr this
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hB : (A.map (QuotientGroup.mk' K)).map ψ = N.map mkM := by
    rw [Subgroup.map_map, hψ, ← hAM, Subgroup.map_sup]
    have : M.map mkM = ⊥ := by rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    rw [this, sup_bot_eq]
  obtain ⟨S₁, S₂, hq1, hq2, hc, hT, hsw⟩ :=
    swap_of_central_ext ψ (A.map (QuotientGroup.mk' K)) hcen (N.map mkM) B₁ B₂ hB hZN hperf hmin
      h₁ h₂ hne hall
  by_contra hno
  push Not at hno
  have hfix : ∀ i, QSS.Comp.cj (mkM (g i)) B₁ = B₁ := by
    intro i
    rcases hall _ (h₁.conj (mkM (g i))) with h | h
    · exact h
    · exact absurd ⟨S₁, S₂, hq1, hq2, hc, hT, (hsw ((g i : G) : G ⧸ K) h).1,
        (hsw ((g i : G) : G ⧸ K) h).2⟩ (hno i)
  have hnorm : ∀ r : G ⧸ M, QSS.Comp.cj r B₁ = B₁ := by
    have hgH : ∀ i, mkM (g i) ∈ Subgroup.normalizer (B₁ : Set (G ⧸ M)) := fun i =>
      QSS.Comp.cj_eq_iff.mp (hfix i)
    have : (⊤ : Subgroup G) ≤ (Subgroup.normalizer (B₁ : Set (G ⧸ M))).comap mkM := by
      rw [← hg, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩; exact hgH i
    intro r
    obtain ⟨x, rfl⟩ := hsurjM r
    exact QSS.Comp.cj_eq_iff.mpr (this trivial)
  haveI : B₁.Normal := QSS.Comp.normal_of_cj (fun r => (hnorm r).le)
  rcases hmin B₁ inferInstance bot_le h₁.2.1 with h | h
  · exact h₁.1.ne' h
  · have h3 := h₁.inf_eq h₂ hne
    have h4 : B₂ ≤ B₁ := h ▸ h₂.2.1
    rw [inf_eq_right.mpr h4] at h3
    exact h₂.1.ne' h3

end NikolovSegal.RelComm.AcceptSeries
