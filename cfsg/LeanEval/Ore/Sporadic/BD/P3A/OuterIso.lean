module

public import CFSG.Monster.B.Fischer.Fi22Model
public import CFSG.Monster.B.TwoA.Amalgam.FischerNodesFi22
public import CFSG.Monster.B.TwoA.Amalgam.Exact3510
public import CFSG.Monster.B.TwoA.Amalgam.OrderThreeTT

/-!
# P3A outer cover: `Q = vStab v ⊓ vStab w ≃* Fi22:2`

For `w ∈ sphereThree v` and any `e : cnGroup v w ≃* fi22P`, the conjugation action of
`Q = vStab v ⊓ vStab w` on `cnGroup v w` is an isomorphism `Q ≃* fi22R` (the corpus Fi22:2 on 3510
points, `fi22R ≃* MulAut fi22P`) extending `e`, and `Φ q` conjugates as `q` does.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local irreducible] fi22P fi22R

theorem cn_conj_aut {v w : CVert} (hw : w ∈ sphereThree v) :
    ∃ ψ : ↥(vStab v ⊓ vStab w) →* MulAut ↥(cnGroup v w), Function.Injective ψ ∧
      ∀ (q : ↥(vStab v ⊓ vStab w)) (h : ↥(cnGroup v w)),
        ((ψ q h : ↥(cnGroup v w)) : Shat) = (q : Shat) * h * (q : Shat)⁻¹ := by
  obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
  exact (hTT v w hw).2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem card_qStab {v w : CVert} (hw : w ∈ sphereThree v) :
    Nat.card ↥(vStab v ⊓ vStab w) = 129123503308800 :=
  (native_order_three_common_neighbors_exact_3510.1 v w hw).2.2.2.2.2

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
theorem exists_mulEquiv_fi22R {v w : CVert} (hw : w ∈ sphereThree v)
    (e : ↥(cnGroup v w) ≃* fi22P) :
    ∃ Φ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R,
      (∀ (h : Shat) (hc : h ∈ cnGroup v w) (hq : h ∈ vStab v ⊓ vStab w),
        ((Φ ⟨h, hq⟩ : fi22R) : Equiv.Perm (Fin 3510)) = (e ⟨h, hc⟩ : Equiv.Perm (Fin 3510))) ∧
      ∀ (q : ↥(vStab v ⊓ vStab w)) (h : ↥(cnGroup v w)) (hc : (q : Shat) * h * (q : Shat)⁻¹ ∈ cnGroup v w),
        (e ⟨(q : Shat) * h * (q : Shat)⁻¹, hc⟩ : Equiv.Perm (Fin 3510)) =
          (Φ q : Equiv.Perm (Fin 3510)) * (e h : Equiv.Perm (Fin 3510)) *
            (Φ q : Equiv.Perm (Fin 3510))⁻¹ := by
  obtain ⟨ψ, hψi, hψ⟩ := cn_conj_aut hw
  have hcard := card_qStab hw
  -- transport to `MulAut fi22P`
  let ψ' : ↥(vStab v ⊓ vStab w) →* MulAut fi22P :=
    { toFun := fun q => (e.symm.trans (ψ q)).trans e
      map_one' := MulEquiv.ext fun x => by simp
      map_mul' := fun a b => MulEquiv.ext fun x => by simp }
  have hψ'b : ∀ q h, ψ' q (e h) = e (ψ q h) := by
    intro q h
    simp [ψ']
  have hψ'i : Function.Injective ψ' := by
    intro a b hab
    apply hψi
    refine MulEquiv.ext fun h => e.injective ?_
    exact (hψ'b a h).symm.trans ((congrArg (fun α : MulAut fi22P => α (e h)) hab).trans (hψ'b b h))
  have hψ'a : ∀ q h, ((ψ' q (e h) : fi22P) : Equiv.Perm (Fin 3510)) =
      (e (ψ q h) : Equiv.Perm (Fin 3510)) := fun q h => congrArg (fun x : fi22P => (x : Equiv.Perm (Fin 3510))) (hψ'b q h)
  have hb : Function.Bijective ψ' := by
    have hle : Nat.card (MulAut fi22P) ≤ Nat.card ↥(vStab v ⊓ vStab w) := by
      rw [← Nat.card_congr fi22RAut.toEquiv, card_fi22R, hcard]
    haveI : Finite (MulAut fi22P) := Finite.of_equiv _ fi22RAut.toEquiv
    exact Function.Injective.bijective_of_nat_card_le hψ'i hle
  let Φ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R := (MulEquiv.ofBijective ψ' hb).trans fi22RAut.symm
  have hΦ : ∀ q, fi22RAut (Φ q) = ψ' q := fun q => by
    simp [Φ]
  have hΦa : ∀ q (g : fi22P), (Φ q : Equiv.Perm (Fin 3510)) * (g : Equiv.Perm (Fin 3510)) *
      (Φ q : Equiv.Perm (Fin 3510))⁻¹ = (ψ' q g : Equiv.Perm (Fin 3510)) := fun q g => by
    have := congrArg (fun α : MulAut fi22P => ((α g : fi22P) : Equiv.Perm (Fin 3510))) (hΦ q)
    simpa only [fi22RAut_apply, fi22ConjHom_apply] using this
  refine ⟨Φ, fun h hc hq => ?_, fun q h hc => ?_⟩
  · let h' : ↥(vStab v ⊓ vStab w) := ⟨h, hq⟩
    have hconj : ψ' h' = MulAut.conj (e ⟨h, hc⟩) := by
      refine MulEquiv.ext fun g => ?_
      obtain ⟨g0, rfl⟩ := e.surjective g
      have h1 : ψ h' g0 = ⟨h, hc⟩ * g0 * ⟨h, hc⟩⁻¹ := Subtype.ext (hψ h' g0)
      have h2 : ψ' h' (e g0) = e (ψ h' g0) := hψ'b _ _
      rw [h2, h1]
      simp only [MulAut.conj_apply, map_mul, map_inv]
    have hmem : (e ⟨h, hc⟩ : Equiv.Perm (Fin 3510)) ∈ fi22R := fi22P_le_R (e ⟨h, hc⟩).2
    have : Φ h' = ⟨_, hmem⟩ := by
      apply fi22RAut.injective
      rw [hΦ, hconj]
      refine MulEquiv.ext fun g => Subtype.ext ?_
      have := fi22ConjHom_apply ⟨_, hmem⟩ g
      rw [fi22RAut_apply, this, MulAut.conj_apply]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    exact congrArg Subtype.val this
  · have h1 : ψ q h = ⟨(q : Shat) * h * (q : Shat)⁻¹, hc⟩ := Subtype.ext (hψ q h)
    rw [← h1, ← hψ'a, ← hΦa]

/-- `Φ q ∈ fi22P` exactly when `q ∈ Q′ = cnGroup v w`. -/
theorem mem_fi22P_iff {v w : CVert} (hw : w ∈ sphereThree v) (e : ↥(cnGroup v w) ≃* fi22P)
    (Φ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R)
    (hext : ∀ (h : Shat) (hc : h ∈ cnGroup v w) (hq : h ∈ vStab v ⊓ vStab w),
      ((Φ ⟨h, hq⟩ : fi22R) : Equiv.Perm (Fin 3510)) = (e ⟨h, hc⟩ : Equiv.Perm (Fin 3510)))
    (q : ↥(vStab v ⊓ vStab w)) :
    (Φ q : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v w := by
  obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
  have hle := (hTT v w hw).1
  constructor
  · intro hp
    obtain ⟨h, hh⟩ := e.surjective (⟨_, hp⟩ : fi22P)
    have hq : (h : Shat) ∈ vStab v ⊓ vStab w := hle h.2
    have h1 := hext h h.2 hq
    have h2 : e h = ⟨_, hp⟩ := hh
    have h3 : Φ ⟨h, hq⟩ = Φ q :=
      Subtype.ext (h1.trans (congrArg (fun x : fi22P => (x : Equiv.Perm (Fin 3510))) h2))
    have : (⟨h, hq⟩ : ↥(vStab v ⊓ vStab w)) = q := Φ.injective h3
    rw [← this]; exact h.2
  · intro hc
    have hq : (q : Shat) ∈ vStab v ⊓ vStab w := q.2
    have : q = ⟨q, hq⟩ := rfl
    rw [this, hext q hc hq]
    exact (e ⟨q, hc⟩).2

/-- Outer-coset corollary: for `q ∈ Q \ Q′`, `Φ q ∈ fi22R \ fi22P`, with the same order. -/
theorem outer_cor {v w : CVert} (hw : w ∈ sphereThree v) (e : ↥(cnGroup v w) ≃* fi22P)
    (Φ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R)
    (hext : ∀ (h : Shat) (hc : h ∈ cnGroup v w) (hq : h ∈ vStab v ⊓ vStab w),
      ((Φ ⟨h, hq⟩ : fi22R) : Equiv.Perm (Fin 3510)) = (e ⟨h, hc⟩ : Equiv.Perm (Fin 3510)))
    (q : ↥(vStab v ⊓ vStab w)) (hq : (q : Shat) ∉ cnGroup v w) :
    (Φ q : Equiv.Perm (Fin 3510)) ∉ fi22P ∧
      orderOf (Φ q : Equiv.Perm (Fin 3510)) = orderOf (q : Shat) := by
  refine ⟨fun h => hq ((mem_fi22P_iff hw e Φ hext q).1 h), ?_⟩
  rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, MulEquiv.orderOf_eq]

/-- Conjugacy transport: `Φ q`, `Φ q'` conjugate in `fi22R` iff `q`, `q'` conjugate in `Q`. -/
theorem isConj_of_isConj_fi22R {Q : Type*} [Group Q] (Φ : Q ≃* ↥fi22R) {q q' : Q}
    (h : IsConj (Φ q) (Φ q')) : IsConj q q' :=
  by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine isConj_iff.2 ⟨Φ.symm c, Φ.injective ?_⟩
  simpa using hc

end CFSG.HardMathSupport.Dickson.I271
