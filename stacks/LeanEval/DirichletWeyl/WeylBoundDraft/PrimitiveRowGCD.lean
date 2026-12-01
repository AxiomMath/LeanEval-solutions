module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimitiveResidueRows

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimitiveRowGCD

abbrev All (q : ℕ+) := Σ c : ℕ+,Fin ((c:ℕ)*(q:ℕ))
abbrev Primitive (q : ℕ+) := Σ c : ℕ+,PrimitiveResidueRows.Row c q

/-- Multiply both entries of a primitive integral row by its positive common divisor. -/
def multiply (q : ℕ+) : ℕ+ × Primitive q → All q
  | (k,⟨c,d⟩) => ⟨k*c,⟨(k:ℕ)*d.val.val,by
      change (k:ℕ)*d.val.val<(k:ℕ)*(c:ℕ)*(q:ℕ)
      have h := mul_lt_mul_of_pos_left d.val.isLt k.property
      exact h.trans_eq (mul_assoc _ _ _).symm⟩⟩

lemma multiply_injective (q : ℕ+) : Function.Injective (multiply q) := by
  rintro ⟨k,⟨c,d⟩⟩ ⟨l,⟨e,f⟩⟩ h
  have hc : (k:ℕ)*(c:ℕ)=(l:ℕ)*(e:ℕ) := congrArg (fun v : All q=>(v.1:ℕ)) h
  have hd : (k:ℕ)*d.val.val=(l:ℕ)*f.val.val := congrArg (fun v : All q=>v.2.val) h
  have hkl : (k:ℕ)=(l:ℕ) := by
    have H := congrArg₂ Nat.gcd hc hd
    simpa only [Nat.gcd_mul_left,d.property.symm.gcd_eq_one,f.property.symm.gcd_eq_one,Nat.mul_one] using H
  have hk : k=l := Subtype.ext hkl
  subst l
  have hce : c=e := Subtype.ext (Nat.eq_of_mul_eq_mul_left k.property hc)
  subst e
  have hdf : d=f := Subtype.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left k.property hd))
  subst f
  rfl

lemma multiply_surjective (q : ℕ+) : Function.Surjective (multiply q) := by
  rintro ⟨c,d⟩
  obtain ⟨a,b,hab,ha,hb⟩ := Nat.exists_coprime (c:ℕ) d.val
  have hg : 0 < Nat.gcd (c:ℕ) d.val := Nat.gcd_pos_of_pos_left _ c.property
  have ha0 : 0 < a := by
    by_contra h
    have hz : a=0 := by omega
    rw [hz,zero_mul] at ha
    exact c.property.ne' ha
  have hbound : b<a*(q:ℕ) := by
    apply (mul_lt_mul_iff_of_pos_right hg).mp
    calc
      b*Nat.gcd (c:ℕ) d.val=d.val := hb.symm
      _ < (c:ℕ)*(q:ℕ) := d.isLt
      _ = (a*(q:ℕ))*Nat.gcd (c:ℕ) d.val :=
        (congrArg (fun n : ℕ=>n*(q:ℕ)) ha).trans (Nat.mul_right_comm _ _ _)
  let g : ℕ+ := ⟨Nat.gcd (c:ℕ) d.val,hg⟩
  let a' : ℕ+ := ⟨a,ha0⟩
  have he : g*a'=c := by
    apply Subtype.ext
    change Nat.gcd (c:ℕ) d.val*a=(c:ℕ)
    exact (Nat.mul_comm _ _).trans ha.symm
  refine ⟨(g,⟨a',⟨⟨b,hbound⟩,hab.symm⟩⟩),?_⟩
  apply Sigma.ext he
  apply (Fin.heq_ext_iff (congrArg (fun n : ℕ+=>(n:ℕ)*(q:ℕ)) he)).mpr
  change Nat.gcd (c:ℕ) d.val*b=d.val
  exact (Nat.mul_comm _ _).trans hb.symm

/-- Actual gcd decomposition of all bounded integral rows into positive scales and primitive rows. -/
def equivalence (q : ℕ+) : ℕ+ × Primitive q ≃ All q :=
  Equiv.ofBijective (multiply q) ⟨multiply_injective q,multiply_surjective q⟩

end DirichletWeylBound.PrimitiveRowGCD
