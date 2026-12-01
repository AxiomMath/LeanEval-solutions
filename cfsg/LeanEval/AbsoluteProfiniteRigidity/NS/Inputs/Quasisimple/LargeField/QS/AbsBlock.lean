module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Node `lf-QS-absblock`: abstract version of `FG/Block` (any group `G` with a simple-root family)

`F.elt sg j t` additive in `t`; automorphisms acting by `elt sg j t ↦ elt sg (π j) (m * ψ t)`, `π ∈ {1,P}`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.QS

open NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField.E

variable {G : Type} [Group G] {K : Type} [Field K] {r : ℕ}

/-- An additive family of "simple root elements". -/
structure AbsFam (G : Type) [Group G] (K : Type) [Field K] (r : ℕ) where
  elt : Bool → Fin r → K → G
  add : ∀ sg j s t, elt sg j (s + t) = elt sg j s * elt sg j t
  zero : ∀ sg j, elt sg j 0 = 1

namespace AbsFam

theorem neg (F : AbsFam G K r) (sg : Bool) (j : Fin r) (t : K) :
    (F.elt sg j t)⁻¹ = F.elt sg j (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← F.add, add_neg_cancel, F.zero]

theorem prod (F : AbsFam G K r) (sg : Bool) (k : Fin r) :
    ∀ {n : ℕ} (f : Fin n → K), prodFin (fun i => F.elt sg k (f i)) = F.elt sg k (∑ i, f i)
  | 0, f => by simp [prodFin, F.zero]
  | n + 1, f => by
    have ih := F.prod sg k (fun i : Fin n => f i.succ)
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, F.add] at ih ⊢
    rw [ih]

end AbsFam

/-- Automorphisms acting on simple root elements by `rootElt sg j t ↦ rootElt sg (π j) (m * ψ t)`. -/
@[expose] def AbsAct (F : AbsFam G K r) (P : Equiv.Perm (Fin r))
    (γ : MulAut G) : Prop :=
  ∃ (b : Bool) (m : Bool → Fin r → Kˣ) (ψ : Fin r → (K ≃+* K)),
    ∀ (sg : Bool) (j : Fin r) (t : K), γ (F.elt sg j t) =
      F.elt sg (if b then P j else j) (((m sg (if b then P j else j) : Kˣ) : K) * ψ j t)

@[expose] def AbsStd (F : AbsFam G K r) (P : Equiv.Perm (Fin r)) :
    Set (MulAut G) := {γ | AbsAct F P γ}

theorem abs_conj_act (F : AbsFam G K r) (sg : Bool) (c : G)
    (χ : Fin r → K) (hc : ∀ j t, c * F.elt sg j t * c⁻¹ = F.elt sg j (χ j * t))
    (γ : MulAut G) (π : Fin r → Fin r) (m : Fin r → K)
    (ψ : Fin r → (K ≃+* K)) (j : Fin r) (t : K)
    (h : γ (F.elt sg j t) = F.elt sg (π j) (m (π j) * ψ j t)) :
    (MulAut.conj c * γ) (F.elt sg j t) =
      F.elt sg (π j) (χ (π j) * (m (π j) * ψ j t)) := by
  rw [MulAut.mul_apply, h, MulAut.conj_apply, hc]

theorem abs_pair (F : AbsFam G K r) (P : Equiv.Perm (Fin r))
    (hP : ∀ j, P (P j) = j) (d : ℕ) (sg : Bool) (k : Fin r)
    (htor : ∀ lam : Kˣ, ∃ h : G, ∀ (j : Fin r) (t : K),
      h * F.elt sg j t * h⁻¹ = F.elt sg j ((if j = k then ((lam : K) ^ d) else 1) * t))
    (γa γb : MulAut G) (ha : AbsAct F P γa) (hb : AbsAct F P γb) :
    ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ lam : Kˣ,
      ∃ ca cb : G, ∀ t : K, ∃ xa xb : G,
        twComm (MulAut.conj ca * γa) xa * twComm (MulAut.conj cb * γb) xb =
          F.elt sg k ((μ * (lam : K) ^ d) * φ t - t) := by
  obtain ⟨ba, ma, ψa, ha⟩ := ha
  obtain ⟨bb, mb, ψb, hb⟩ := hb
  have hone : ∀ (j : Fin r) (t : K), (1 : G) * F.elt sg j t * 1⁻¹ =
      F.elt sg j ((fun _ => (1 : K)) j * t) := by intro j t; simp
  by_cases hA : (if ba then P k else k) = k
  · refine ⟨(ma sg k : K), Units.ne_zero _, ψa k, fun lam => ?_⟩
    obtain ⟨h, hh⟩ := htor lam
    refine ⟨h, 1, fun t => ⟨F.elt sg k t, 1, ?_⟩⟩
    have e := abs_conj_act F sg h _ hh γa (fun j => if ba then P j else j)
      (fun j => (ma sg j : K)) ψa k t (ha sg k t)
    simp only [hA] at e
    unfold twComm
    rw [e, F.neg, ← F.add]
    simp only [map_one, one_mul, inv_one, MulAut.one_apply, mul_one]
    congr 1
    simp only [if_true]
    ring
  by_cases hB : (if bb then P k else k) = k
  · refine ⟨(mb sg k : K), Units.ne_zero _, ψb k, fun lam => ?_⟩
    obtain ⟨h, hh⟩ := htor lam
    refine ⟨1, h, fun t => ⟨1, F.elt sg k t, ?_⟩⟩
    have e := abs_conj_act F sg h _ hh γb (fun j => if bb then P j else j)
      (fun j => (mb sg j : K)) ψb k t (hb sg k t)
    simp only [hB] at e
    unfold twComm
    rw [e, F.neg, ← F.add]
    simp only [map_one, one_mul, inv_one, MulAut.one_apply, mul_one]
    congr 1
    simp only [if_true]
    ring
  · have hba : ba = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; subst h; simp at hA
    have hbb : bb = true := by
      by_contra h; simp only [Bool.not_eq_true] at h; subst h; simp at hB
    subst hba; subst hbb
    simp only [if_true] at ha hb
    refine ⟨(mb sg k : K) * ψb (P k) (ma sg (P k)),
      mul_ne_zero (Units.ne_zero _) ((map_ne_zero _).2 (Units.ne_zero _)),
      (ψa k).trans (ψb (P k)), fun lam => ?_⟩
    obtain ⟨h, hh⟩ := htor lam
    refine ⟨1, h, fun t => ⟨F.elt sg k t,
      (MulAut.conj (1 : G) * γa) (F.elt sg k t), ?_⟩⟩
    rw [← twComm_mul]
    unfold twComm
    have h1 := abs_conj_act F sg (1 : G) (fun _ => 1) hone γa P
      (fun j => (ma sg j : K)) ψa k t (ha sg k t)
    have h2 := abs_conj_act F sg h _ hh γb P (fun j => (mb sg j : K)) ψb (P k)
      (1 * ((ma sg (P k) : K) * ψa k t)) (by
        rw [one_mul]; exact hb sg (P k) _)
    rw [MulAut.mul_apply, h1, h2, hP, F.neg, ← F.add]
    congr 1
    simp only [if_true, one_mul, map_mul, RingEquiv.trans_apply]
    ring

theorem abs_block_sg [Finite K] (F : AbsFam G K r) (P : Equiv.Perm (Fin r))
    (hP : ∀ j, P (P j) = j) (d : ℕ) (hd : 0 < d) (hK : d * (d + 1) < Nat.card K) (sg : Bool)
    (k : Fin r)
    (htor : ∀ lam : Kˣ, ∃ h : G, ∀ (j : Fin r) (t : K),
      h * F.elt sg j t * h⁻¹ = F.elt sg j ((if j = k then ((lam : K) ^ d) else 1) * t)) :
    StdCover (Set.range (F.elt sg k)) (AbsStd F P) ((d + 2) * 2) := by
  intro γ hγ
  have hpair := fun l : Fin (d + 2) => abs_pair F P hP d sg k htor (γ (finProdFinEquiv (l, 0)))
    (γ (finProdFinEquiv (l, 1))) (hγ _) (hγ _)
  choose μ hμ φ hcc using hpair
  obtain ⟨lam, hne, hsur⟩ := sur_a (M := d + 2) (c := d) (by omega) hK φ μ hμ
    (fun _ => d) (fun _ => ⟨hd, le_rfl⟩)
  choose ca cb hxx using fun l => hcc l (Units.mk0 (lam l) (hne l))
  refine ⟨fun i => ![ca (finProdFinEquiv.symm i).1, cb (finProdFinEquiv.symm i).1]
    (finProdFinEquiv.symm i).2, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨t, ht⟩ := hsur y
  choose xa xb hxe using fun l => hxx l (t l)
  refine ⟨fun i => ![xa (finProdFinEquiv.symm i).1,
    xb (finProdFinEquiv.symm i).1] (finProdFinEquiv.symm i).2,
    fun _ => Set.mem_univ _, ?_⟩
  rw [prodFin_blocks]
  have : ∀ l : Fin (d + 2), (prodFin fun j : Fin 2 => twComm (MulAut.conj
      (![ca (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        cb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2) * γ (finProdFinEquiv (l, j)))
      (![xa (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1,
        xb (finProdFinEquiv.symm (finProdFinEquiv (l, j))).1]
        (finProdFinEquiv.symm (finProdFinEquiv (l, j))).2)) =
      F.elt sg k ((μ l * (Units.mk0 (lam l) (hne l) : K) ^ d) * φ l (t l) - t l) := by
    intro l
    simp only [Equiv.symm_apply_apply, prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    simpa using hxe l
  simp only [this]
  rw [F.prod]
  congr 1

end NikolovSegal.Quasisimple.LargeField.QS
