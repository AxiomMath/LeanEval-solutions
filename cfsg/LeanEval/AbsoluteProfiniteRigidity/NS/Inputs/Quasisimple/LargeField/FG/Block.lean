module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur

/-!
# Node family `lf-FG`: generic block cover for tags with an automorphism class `ActForm`

`ActForm P γ`: `γ` maps each simple root element `rootElt sg j t` to a simple root element
`rootElt sg (π j) (m * ψ j t)` with `π ∈ {1, P}`, `P` an involution of the Dynkin nodes, `ψ j` a field
automorphism, `m` a unit.  (Covers `exactNormalAut`, and `finiteExceptionalAut ^ k` in the
special characteristic.)  Same pairing trick as `E/BlockPair`.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.FG

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley NikolovSegal.Quasisimple.LargeField.A
  NikolovSegal.Quasisimple.LargeField NikolovSegal.Quasisimple.LargeField.E

/-- Automorphisms acting on simple root elements by `rootElt sg j t ↦ rootElt sg (π j) (m * ψ t)`. -/
@[expose] def fg_ActForm (τ : Tag) (K : Type) [Field K] (P : Equiv.Perm (Fin τ.rank))
    (γ : MulAut (adjointGroup τ K)) : Prop :=
  ∃ (b : Bool) (m : Bool → Fin τ.rank → Kˣ) (ψ : Fin τ.rank → (K ≃+* K)),
    ∀ (sg : Bool) (j : Fin τ.rank) (t : K), γ (rootElt τ K sg j t) =
      rootElt τ K sg (if b then P j else j) (((m sg (if b then P j else j) : Kˣ) : K) * ψ j t)

@[expose] def fg_std (τ : Tag) (K : Type) [Field K] (P : Equiv.Perm (Fin τ.rank)) :
    Set (MulAut (adjointGroup τ K)) := {γ | fg_ActForm τ K P γ}

theorem fg_conj_act {τ : Tag} {K : Type} [Field K] (sg : Bool) (c : adjointGroup τ K)
    (χ : Fin τ.rank → K) (hc : ∀ j t, c * rootElt τ K sg j t * c⁻¹ = rootElt τ K sg j (χ j * t))
    (γ : MulAut (adjointGroup τ K)) (π : Fin τ.rank → Fin τ.rank) (m : Fin τ.rank → K)
    (ψ : Fin τ.rank → (K ≃+* K)) (j : Fin τ.rank) (t : K)
    (h : γ (rootElt τ K sg j t) = rootElt τ K sg (π j) (m (π j) * ψ j t)) :
    (MulAut.conj c * γ) (rootElt τ K sg j t) =
      rootElt τ K sg (π j) (χ (π j) * (m (π j) * ψ j t)) := by
  rw [MulAut.mul_apply, h, MulAut.conj_apply, hc]

theorem fg_pair {τ : Tag} {K : Type} [Field K] (P : Equiv.Perm (Fin τ.rank))
    (hP : ∀ j, P (P j) = j) (d : ℕ) (sg : Bool) (k : Fin τ.rank)
    (htor : ∀ lam : Kˣ, ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * rootElt τ K sg j t * h⁻¹ = rootElt τ K sg j ((if j = k then ((lam : K) ^ d) else 1) * t))
    (γa γb : MulAut (adjointGroup τ K)) (ha : fg_ActForm τ K P γa) (hb : fg_ActForm τ K P γb) :
    ∃ μ : K, μ ≠ 0 ∧ ∃ φ : K ≃+* K, ∀ lam : Kˣ,
      ∃ ca cb : adjointGroup τ K, ∀ t : K, ∃ xa xb : adjointGroup τ K,
        twComm (MulAut.conj ca * γa) xa * twComm (MulAut.conj cb * γb) xb =
          rootElt τ K sg k ((μ * (lam : K) ^ d) * φ t - t) := by
  obtain ⟨ba, ma, ψa, ha⟩ := ha
  obtain ⟨bb, mb, ψb, hb⟩ := hb
  have hone : ∀ j t, (1 : adjointGroup τ K) * rootElt τ K sg j t * 1⁻¹ =
      rootElt τ K sg j ((fun _ => (1 : K)) j * t) := by intro j t; simp
  by_cases hA : (if ba then P k else k) = k
  · refine ⟨(ma sg k : K), Units.ne_zero _, ψa k, fun lam => ?_⟩
    obtain ⟨h, hh⟩ := htor lam
    refine ⟨h, 1, fun t => ⟨rootElt τ K sg k t, 1, ?_⟩⟩
    have e := fg_conj_act sg h _ hh γa (fun j => if ba then P j else j)
      (fun j => (ma sg j : K)) ψa k t (ha sg k t)
    simp only [hA] at e
    unfold twComm
    rw [e, rootElt_neg, ← rootElt_add]
    simp only [map_one, one_mul, inv_one, MulAut.one_apply, mul_one]
    congr 1
    simp only [if_true]
    ring
  by_cases hB : (if bb then P k else k) = k
  · refine ⟨(mb sg k : K), Units.ne_zero _, ψb k, fun lam => ?_⟩
    obtain ⟨h, hh⟩ := htor lam
    refine ⟨1, h, fun t => ⟨1, rootElt τ K sg k t, ?_⟩⟩
    have e := fg_conj_act sg h _ hh γb (fun j => if bb then P j else j)
      (fun j => (mb sg j : K)) ψb k t (hb sg k t)
    simp only [hB] at e
    unfold twComm
    rw [e, rootElt_neg, ← rootElt_add]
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
    refine ⟨1, h, fun t => ⟨rootElt τ K sg k t,
      (MulAut.conj (1 : adjointGroup τ K) * γa) (rootElt τ K sg k t), ?_⟩⟩
    rw [← twComm_mul]
    unfold twComm
    have h1 := fg_conj_act sg (1 : adjointGroup τ K) (fun _ => 1) hone γa P
      (fun j => (ma sg j : K)) ψa k t (ha sg k t)
    have h2 := fg_conj_act sg h _ hh γb P (fun j => (mb sg j : K)) ψb (P k)
      (1 * ((ma sg (P k) : K) * ψa k t)) (by
        rw [one_mul]; exact hb sg (P k) _)
    rw [MulAut.mul_apply, h1, h2, hP, rootElt_neg, ← rootElt_add]
    congr 1
    simp only [if_true, one_mul, map_mul, RingEquiv.trans_apply]
    ring

theorem fg_block_sg {τ : Tag} {K : Type} [Field K] [Finite K] (P : Equiv.Perm (Fin τ.rank))
    (hP : ∀ j, P (P j) = j) (d : ℕ) (hd : 0 < d) (hK : d * (d + 1) < Nat.card K) (sg : Bool)
    (k : Fin τ.rank)
    (htor : ∀ lam : Kˣ, ∃ h : adjointGroup τ K, ∀ (j : Fin τ.rank) (t : K),
      h * rootElt τ K sg j t * h⁻¹ = rootElt τ K sg j ((if j = k then ((lam : K) ^ d) else 1) * t)) :
    StdCover (Set.range (rootElt τ K sg k)) (fg_std τ K P) ((d + 2) * 2) := by
  intro γ hγ
  have hpair := fun l : Fin (d + 2) => fg_pair P hP d sg k htor (γ (finProdFinEquiv (l, 0)))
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
      rootElt τ K sg k ((μ l * (Units.mk0 (lam l) (hne l) : K) ^ d) * φ l (t l) - t l) := by
    intro l
    simp only [Equiv.symm_apply_apply, prodFin, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one]
    simpa using hxe l
  simp only [this]
  rw [prodFin_rootElt]
  congr 1

end NikolovSegal.Quasisimple.LargeField.FG
