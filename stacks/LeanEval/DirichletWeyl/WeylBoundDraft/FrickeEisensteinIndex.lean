module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinRows

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinIndex
open Complex PoincareSeries KloostermanCosets FrickeEisensteinRows

/-- Allowed positive cusp-zero moduli; no primitivity assumption on a character is used. -/
abbrev Modulus (q : ℕ) := {d : ℕ+ // Nat.Coprime q (d:ℕ)}

abbrev Index (q : ℕ) := Σ d : Modulus q, (ZMod (d.val:ℕ))ˣ × ℤ

lemma coprime_lowerRight {d : ℕ} [NeZero d] (a : (ZMod d)ˣ) :
    IsCoprime (lowerRight a) (d:ℤ) := by
  apply IsCoprime.symm
  apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mp
  rw [lowerRight_cast]
  exact a.isUnit

/-- The original row is (-q*(a+d*k),d); after Wq it becomes (d,a+d*k). -/
def indexRow {q : ℕ} (u : Index q) : RightRow q :=
  ⟨![-((q:ℤ)*(lowerRight u.2.1+(u.1.val:ℤ)*u.2.2)),(u.1.val:ℤ)],by
    refine ⟨?_,?_,?_⟩
    · exact (u.1.property.isCoprime.mul_left ((coprime_lowerRight u.2.1).add_mul_left_left u.2.2)).neg_left
    · exact ⟨-(lowerRight u.2.1+(u.1.val:ℤ)*u.2.2),by dsimp; ring⟩
    · change 0 < ((u.1.val:ℕ):ℤ)
      exact_mod_cast u.1.val.pos⟩

lemma indexRow_injective {q : ℕ} [NeZero q] : Function.Injective (@indexRow q) := by
  rintro ⟨d,a,k⟩ ⟨e,b,l⟩ he
  have hr := congrArg Subtype.val he
  have hd := congrFun hr 1
  change (d.val:ℤ)=(e.val:ℤ) at hd
  have hde : d=e := by
    apply Subtype.ext
    apply Subtype.ext
    exact Int.natCast_inj.mp hd
  subst e
  have hc := congrFun hr 0
  change -((q:ℤ)*(lowerRight a+(d.val:ℤ)*k)) = -((q:ℤ)*(lowerRight b+(d.val:ℤ)*l)) at hc
  have hq : (q:ℤ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have heq := mul_left_cancel₀ hq (neg_injective hc)
  have hab : a=b := by
    apply Units.ext
    have h := congrArg (fun x : ℤ => (x:ZMod (d.val:ℕ))) heq
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      zero_mul,add_zero,lowerRight_cast] using h
  subst b
  have hkl : k=l := by
    have hd0 : (d.val:ℤ)≠0 := by exact_mod_cast d.val.ne_zero
    exact mul_left_cancel₀ hd0 (add_left_cancel heq)
  subst l
  rfl

lemma indexRow_surjective {q : ℕ} [NeZero q] : Function.Surjective (@indexRow q) := by
  intro p
  let d : ℕ+ := ⟨(p.val 1).toNat,by have := p.property.2.2; omega⟩
  have hd : (d:ℤ)=p.val 1 := Int.toNat_of_nonneg p.property.2.2.le
  let c : ℤ := -(p.val 0/(q:ℤ))
  have hc : -((q:ℤ)*c)=p.val 0 := by
    dsimp [c]
    rw [mul_neg,neg_neg,mul_comm,Int.ediv_mul_cancel p.property.2.1]
  have hcop : IsCoprime ((q:ℤ)*c) (d:ℤ) := by
    rw [hd,←IsCoprime.neg_left_iff,hc]
    exact p.property.1
  let dd : Modulus q := ⟨d,hcop.of_mul_left_left.natCoprime⟩
  let a : (ZMod (d:ℕ))ˣ := ZMod.unitOfIsCoprime c hcop.of_mul_left_right
  have ha : (lowerRight a : ZMod (d:ℕ))=(c:ZMod (d:ℕ)) := by
    rw [lowerRight_cast]
    rfl
  have hdiv : (d:ℤ)∣c-lowerRight a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,ha,sub_self]
  obtain ⟨k,hk⟩ := hdiv
  have hce : lowerRight a+(d:ℤ)*k=c := by omega
  refine ⟨⟨dd,a,k⟩,?_⟩
  apply Subtype.ext
  funext j
  fin_cases j
  · change -((q:ℤ)*(lowerRight a+(d:ℤ)*k))=p.val 0
    rw [hce,hc]
  · exact hd

/-- The exact primitive-row / residue / integer-translate equivalence. -/
def equiv {q : ℕ} [NeZero q] (hq : q≠1) : Index q ≃ LeftCoset q :=
  (Equiv.ofBijective indexRow ⟨indexRow_injective,indexRow_surjective⟩).trans (rowEquiv hq)

end DirichletWeylBound.FrickeEisensteinIndex
