module

public import LeanEval.FiveTransitive.SiegelGroup
public import LeanEval.FiveTransitive.SiegelCount
public import CFSG.Open.StatedDefs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open QuadraticMap Matrix CFSG.Open
open scoped commutatorElement Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (Q : QuadraticForm K (ι → K))

theorem statedOmega_eq : StatedOmega (ι := ι) (K := K) ⇑Q = ⁅isoSub Q, isoSub Q⁆ := by
  unfold StatedOmega
  have : Subgroup.closure {A : GL ι K | ∀ v, Q (A.val.mulVec v) = Q v} = isoSub Q :=
    Subgroup.closure_eq (isoSub Q)
  rw [this]

theorem omega_le_iso : ⁅isoSub Q, isoSub Q⁆ ≤ isoSub Q := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [commutatorElement_def]
  exact (isoSub Q).mul_mem ((isoSub Q).mul_mem ((isoSub Q).mul_mem hg hh)
    ((isoSub Q).inv_mem hg)) ((isoSub Q).inv_mem hh)

/-- Pair predicate for the Siegel parametrisation. -/
@[expose] def Indep (a b : ι → K) : Prop := ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0

variable {Q}

theorem Tgl_mem_omega {a b c d : ι → K} (h1 : Sing Q a c) (h2 : Sing Q d b) (hab : Sing Q a b)
    (had : polar Q a d = 0) (hbc : polar Q b c = 0) (hcd : polar Q c d = 1) :
    Tgl hab ∈ StatedOmega (ι := ι) (K := K) ⇑Q := by
  rw [statedOmega_eq, ← comm_Tgl h1 h2 hab had hbc hcd]
  exact Subgroup.commutator_mem_commutator (Tgl_mem_isoSub h1) (Tgl_mem_isoSub h2)

section SL2


/-- The `SL₂` combination of a pair. -/
def scomb (γ : Matrix.SpecialLinearGroup (Fin 2) K) (a b : ι → K) : (ι → K) × (ι → K) :=
  (γ 0 0 • a + γ 0 1 • b, γ 1 0 • a + γ 1 1 • b)

theorem Sing.comb {a b : ι → K} (h : Sing Q a b) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    Sing Q (scomb γ a b).1 (scomb γ a b).2 := by
  refine ⟨h.q_comb _ _, h.q_comb _ _, ?_⟩
  simp only [scomb, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, h.uv, h.vu,
    polar_self_of_sing h.qu, polar_self_of_sing h.qv]
  simp

theorem nl_comb_det {a b : ι → K} (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    nl Q (scomb γ a b).1 (scomb γ a b).2 = nl Q a b := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  simp only [scomb]
  rw [nl_comb, hd, one_smul]

theorem Indep.comb {a b : ι → K} (h : Indep a b) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    Indep (scomb γ a b).1 (scomb γ a b).2 := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  intro s t hst
  have : (s * γ 0 0 + t * γ 1 0) • a + (s * γ 0 1 + t * γ 1 1) • b = 0 := by
    rw [← hst]; simp only [scomb]; module
  obtain ⟨h1, h2⟩ := h _ _ this
  constructor
  · have : s = (s * γ 0 0 + t * γ 1 0) * γ 1 1 - (s * γ 0 1 + t * γ 1 1) * γ 1 0 := by
      calc s = s * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by rw [hd, mul_one]
        _ = _ := by ring
    rw [this, h1, h2]; ring
  · have : t = (s * γ 0 1 + t * γ 1 1) * γ 0 0 - (s * γ 0 0 + t * γ 1 0) * γ 0 1 := by
      calc t = t * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by rw [hd, mul_one]
        _ = _ := by ring
    rw [this, h1, h2]; ring

theorem comb_injective {a b : ι → K} (h : Indep a b) {γ γ' : Matrix.SpecialLinearGroup (Fin 2) K}
    (e : scomb γ a b = scomb γ' a b) : γ = γ' := by
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [scomb] at e1 e2
  have h1 := h (γ 0 0 - γ' 0 0) (γ 0 1 - γ' 0 1) (by
    have : (γ 0 0 - γ' 0 0) • a + (γ 0 1 - γ' 0 1) • b =
        (γ 0 0 • a + γ 0 1 • b) - (γ' 0 0 • a + γ' 0 1 • b) := by module
    rw [this, e1, sub_self])
  have h2 := h (γ 1 0 - γ' 1 0) (γ 1 1 - γ' 1 1) (by
    have : (γ 1 0 - γ' 1 0) • a + (γ 1 1 - γ' 1 1) • b =
        (γ 1 0 • a + γ 1 1 • b) - (γ' 1 0 • a + γ' 1 1 • b) := by module
    rw [this, e2, sub_self])
  ext i j
  fin_cases i <;> fin_cases j
  · exact sub_eq_zero.mp h1.1
  · exact sub_eq_zero.mp h1.2
  · exact sub_eq_zero.mp h2.1
  · exact sub_eq_zero.mp h2.2

end SL2

theorem Indep.ne_zero_left {a b : ι → K} (h : Indep a b) : a ≠ 0 := fun h0 => by
  have := h 1 0 (by simp [h0])
  exact one_ne_zero this.1

theorem Indep.mulVec {a b : ι → K} (h : Indep a b) (A : GL ι K) :
    Indep (Matrix.mulVec A.val a) (Matrix.mulVec A.val b) := by
  intro s t hst
  apply h
  have h1 : Matrix.mulVec A.val (s • a + t • b) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hst]
  have h2 := congrArg (fun y => Matrix.mulVec (A⁻¹).val y) h1
  simpa [Matrix.mulVec_mulVec] using h2

theorem scalar_mulVec (u : Kˣ) (x : ι → K) :
    Matrix.mulVec (Matrix.GeneralLinearGroup.scalar ι u).val x = (u : K) • x := by
  ext i
  simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.mulVec_diagonal]


theorem Nmat_congr {u v u' v' : ι → K} (h : nl Q u v = nl Q u' v') :
    Nmat Q u v = Nmat Q u' v' := by
  unfold Nmat; rw [h]

theorem Tgl_congr {u v u' v' : ι → K} (h : Sing Q u v) (h' : Sing Q u' v')
    (e : nl Q u v = nl Q u' v') : Tgl h = Tgl h' := by
  apply Units.ext
  rw [Tgl_val, Tgl_val, Nmat_congr e]

theorem card_range_mul_le {α β Γ : Type*} [Finite α] [Finite Γ] (f : α → β) (act : Γ → α → α)
    (hf : ∀ γ p, f (act γ p) = f p) (hinj : ∀ p γ γ', act γ p = act γ' p → γ = γ') :
    Nat.card (Set.range f) * Nat.card Γ ≤ Nat.card α := by
  classical
  let pre : Set.range f → α := fun y => Classical.choose y.2
  have hpre : ∀ y, f (pre y) = y.1 := fun y => Classical.choose_spec y.2
  let F : Set.range f × Γ → α := fun yγ => act yγ.2 (pre yγ.1)
  have hF : Function.Injective F := by
    rintro ⟨y, γ⟩ ⟨y', γ'⟩ h
    have h1 : y.1 = y'.1 := by
      rw [← hpre y, ← hpre y', ← hf γ (pre y), ← hf γ' (pre y')]
      exact congrArg f h
    have h2 : y = y' := Subtype.ext h1
    subst h2
    have : γ = γ' := hinj _ _ _ h
    rw [this]
  have := Nat.card_le_card_of_injective F hF
  rwa [Nat.card_prod] at this

theorem card_sl2 [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) = Nat.card K * (Nat.card K ^ 2 - 1) := by
  let := Fintype.ofFinite K
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  rw [Matrix.card_SL_field, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card, show Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) by rw [Nat.mul_sub_one, _root_.sq], ← mul_assoc,
    Nat.mul_div_cancel _ (by omega), mul_comm]

section Main

variable (Q)

open Classical in
/-- The element of the projective group represented by `M` if `M ∈ Ω`, else `1`. -/
@[expose] noncomputable def G0 (M : GL ι K) : StatedProj (StatedOmega (ι := ι) (K := K) ⇑Q) :=
  if hM : M ∈ StatedOmega (ι := ι) (K := K) ⇑Q then QuotientGroup.mk ⟨M, hM⟩ else 1

variable {Q}

theorem exists_class_bound [Finite K]
    (hnd : ∀ x : ι → K, x ≠ 0 → ∃ y, polar Q x y ≠ 0)
    (a b c d e : ι → K)
    (hQa : Q a = 0) (hQb : Q b = 0) (hQc : Q c = 0) (hQd : Q d = 0)
    (hab : polar Q a b = 0) (hac : polar Q a c = 0) (had : polar Q a d = 0)
    (hbc : polar Q b c = 0) (hbd : polar Q b d = 0) (hcd : polar Q c d = 1)
    (hae : polar Q a e = 1) (hbe : polar Q b e = 0) (hind : Indep a b)
    (w0 : ℕ) (hw : Nat.card (ι → K) = w0 * Nat.card K ^ 2) :
    ∃ g : StatedProj (StatedOmega (ι := ι) (K := K) ⇑Q), g ≠ 1 ∧
      Nat.card {h // IsConj g h} * (Nat.card K * (Nat.card K ^ 2 - 1)) +
        (Nat.card {v // Q v = 0} - 1) * ((Nat.card K - 1) * w0) ≤
      (Nat.card {v // Q v = 0} - 1) * Nat.card {v // Q v = 0} := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  have h1 : Sing Q a c := ⟨hQa, hQc, hac⟩
  have h2 : Sing Q d b := ⟨hQd, hQb, by rw [QuadraticMap.polar_comm]; exact hbd⟩
  have hab' : Sing Q a b := ⟨hQa, hQb, hab⟩
  have hT0 := Tgl_mem_omega h1 h2 hab' had hbc hcd
  refine ⟨QuotientGroup.mk ⟨Tgl hab', hT0⟩, ?_, ?_⟩
  · intro hg
    have hs0 := (QuotientGroup.eq_one_iff
      (⟨Tgl hab', hT0⟩ : StatedOmega (ι := ι) (K := K) ⇑Q)).mp hg
    have hs : Tgl hab' ∈ StatedScalars ι K := hs0
    obtain ⟨u, hu⟩ := hs
    have hmv : ∀ x, Matrix.mulVec (Tgl hab').val x = (u : K) • x := fun x => by
      rw [← hu]; exact scalar_mulVec u x
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hcd
    have hnc : nl Q a b c = 0 := by
      rw [nl_apply, QuadraticMap.polar_comm Q c b, QuadraticMap.polar_comm Q c a, hbc, hac]; simp
    have hu1 : (u : K) = 1 := by
      have := hmv c
      rw [Tgl_mulVec, hnc, add_zero] at this
      have h' : ((u : K) - 1) • c = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
      rcases smul_eq_zero.mp h' with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hc0
    have := hmv e
    rw [Tgl_mulVec, hu1, one_smul, nl_apply, QuadraticMap.polar_comm Q e b, QuadraticMap.polar_comm Q e a,
      hbe, hae] at this
    have hb : b = 0 := by
      simpa using this
    have := hind 0 1 (by simp [hb])
    exact one_ne_zero this.2
  · set g : StatedProj (StatedOmega (ι := ι) (K := K) ⇑Q) :=
      QuotientGroup.mk ⟨Tgl hab', hT0⟩ with hg
    let PP := {p : (ι → K) × (ι → K) // p.1 ≠ 0 ∧ Q p.1 = 0 ∧ Q p.2 = 0 ∧ polar Q p.1 p.2 = 0}
    let PI := {p : PP // Indep p.1.1 p.1.2}
    have singOf : ∀ p : PP, Sing Q p.1.1 p.1.2 := fun p => ⟨p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
    let gfun : PI → StatedProj (StatedOmega (ι := ι) (K := K) ⇑Q) :=
      fun p => G0 Q (Tgl (singOf p.1))
    let act : Matrix.SpecialLinearGroup (Fin 2) K → PI → PI := fun γ p =>
      ⟨⟨scomb γ p.1.1.1 p.1.1.2, (Indep.comb p.2 γ).ne_zero_left,
        ((singOf p.1).comb γ).qu, ((singOf p.1).comb γ).qv, ((singOf p.1).comb γ).uv⟩,
        Indep.comb p.2 γ⟩
    have hf : ∀ γ p, gfun (act γ p) = gfun p := fun γ p => by
      show G0 Q _ = G0 Q _
      rw [Tgl_congr _ (singOf p.1) (nl_comb_det γ)]
    have hinj : ∀ p γ γ', act γ p = act γ' p → γ = γ' := fun p γ γ' h => by
      apply comb_injective p.2
      exact congrArg Subtype.val (congrArg Subtype.val h)
    have hrange := card_range_mul_le gfun act hf hinj
    have hsub : ∀ h, IsConj g h → h ∈ Set.range gfun := by
      intro h hh
      obtain ⟨x, hx⟩ := isConj_iff.mp hh
      obtain ⟨⟨A, hAΩ⟩, rfl⟩ := QuotientGroup.mk_surjective x
      set T0' : StatedOmega (ι := ι) (K := K) ⇑Q := ⟨Tgl hab', hT0⟩ with hT0'
      have hAiso : A ∈ isoSub Q := by
        have h3 := hAΩ
        rw [statedOmega_eq] at h3
        exact omega_le_iso Q h3
      have hmem : A * Tgl hab' * A⁻¹ ∈ StatedOmega (ι := ι) (K := K) ⇑Q :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hAΩ hT0) (Subgroup.inv_mem _ hAΩ)
      have hs : Sing Q (Matrix.mulVec A.val a) (Matrix.mulVec A.val b) := hab'.map hAiso
      let p0 : PP := ⟨(Matrix.mulVec A.val a, Matrix.mulVec A.val b),
        (hind.mulVec A).ne_zero_left, hs.qu, hs.qv, hs.uv⟩
      refine ⟨⟨p0, hind.mulVec A⟩, ?_⟩
      show G0 Q (Tgl (singOf p0)) = h
      have e1 : Tgl (singOf p0) = A * Tgl hab' * A⁻¹ := (conj_Tgl hab' hAiso).symm
      rw [e1, G0, dif_pos hmem, ← hx]
      rfl
    have hCl : Nat.card {h // IsConj g h} ≤ Nat.card (Set.range gfun) :=
      Nat.card_le_card_of_injective (fun h => ⟨h.1, hsub h.1 h.2⟩) (fun h h' e =>
        Subtype.ext (by simpa using congrArg Subtype.val e))
    have hPI : Nat.card PI ≤ Nat.card PP :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hpairs := card_pairs_add_le Q hnd w0
      (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card (α := K)]; exact hw)
    simp only [← Nat.card_eq_fintype_card] at hpairs
    have hmain : Nat.card {h // IsConj g h} * (Nat.card K * (Nat.card K ^ 2 - 1)) ≤ Nat.card PP :=
      calc Nat.card {h // IsConj g h} * (Nat.card K * (Nat.card K ^ 2 - 1))
          ≤ Nat.card (Set.range gfun) * (Nat.card K * (Nat.card K ^ 2 - 1)) :=
            Nat.mul_le_mul_right _ hCl
        _ = Nat.card (Set.range gfun) * Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) := by
            rw [card_sl2]
        _ ≤ Nat.card PI := hrange
        _ ≤ Nat.card PP := hPI
    exact (Nat.add_le_add_right hmain _).trans hpairs

theorem exists_class_bound' [Finite K] (Q' : (ι → K) → K) (hQ : ⇑Q = Q')
    (hnd : ∀ x : ι → K, x ≠ 0 → ∃ y, polar Q x y ≠ 0)
    (a b c d e : ι → K)
    (hQa : Q a = 0) (hQb : Q b = 0) (hQc : Q c = 0) (hQd : Q d = 0)
    (hab : polar Q a b = 0) (hac : polar Q a c = 0) (had : polar Q a d = 0)
    (hbc : polar Q b c = 0) (hbd : polar Q b d = 0) (hcd : polar Q c d = 1)
    (hae : polar Q a e = 1) (hbe : polar Q b e = 0) (hind : Indep a b)
    (w0 : ℕ) (hw : Nat.card (ι → K) = w0 * Nat.card K ^ 2) :
    ∃ g : StatedProj (StatedOmega (ι := ι) (K := K) Q'), g ≠ 1 ∧
      Nat.card {h // IsConj g h} * (Nat.card K * (Nat.card K ^ 2 - 1)) +
        (Nat.card {v // Q v = 0} - 1) * ((Nat.card K - 1) * w0) ≤
      (Nat.card {v // Q v = 0} - 1) * Nat.card {v // Q v = 0} := by
  subst hQ
  exact exists_class_bound hnd a b c d e hQa hQb hQc hQd hab hac had hbc hbd hcd hae hbe hind w0 hw

end Main

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
