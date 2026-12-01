module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierIrreducible
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierTwistFibers
public import LeanEval.Chowla.ChowlaDraft.PrimitiveAdditiveCharacter
public import LeanEval.Chowla.ChowlaDraft.TwistedFiberCharacterSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Character sums over Artin–Schreier twist classes

Counts of fibers of a map `f : A → F` weighted by Artin–Schreier class, their total, and the resulting identity and square-root bound for the additive-character sum over twist classes.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section
variable (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The actual twist with negative representative, indexed by its Frobenius class. -/
def artinSchreierClassTwistCount {A : Type*} (f : A → F)
    (g : Multiplicative (ArtinSchreierClasses F p)) : ℕ :=
  artinSchreierTwistCount F p f (-Quotient.out g.toAdd)

/-- The true count agrees with the finite-map fiber normalization. -/
theorem artinSchreierClassTwistCount_eq_twistedFiberCount {A : Type*} [Fintype A]
    (f : A → F) (g : Multiplicative (ArtinSchreierClasses F p)) :
    artinSchreierClassTwistCount F p f g =
      twistedFiberCount (fun x => Multiplicative.ofAdd (artinSchreierClass F p (f x))) g := by
  rw [artinSchreierClassTwistCount,artinSchreierTwistCount_eq_fiber F p,map_neg,neg_neg]
  have he : artinSchreierClass F p (Quotient.out g.toAdd)=g.toAdd :=
    QuotientAddGroup.out_eq' g.toAdd
  rw [he,twistedFiberCount]
  have hc : Fintype.card (Multiplicative (ArtinSchreierClasses F p))=p := by
    rw [Fintype.card_multiplicative,←Nat.card_eq_fintype_card,card_artinSchreierClasses]
  rw [hc]
  congr 1
  exact @Nat.card_eq_fintype_card {x : A // artinSchreierClass F p (f x)=g.toAdd}
    (@Subtype.fintype A (fun x => artinSchreierClass F p (f x)=g.toAdd)
      (fun x => Classical.propDecidable _) inferInstance)

/-- True twist counts have precisely p times the base cardinality as their total. -/
theorem sum_artinSchreierClassTwistCount {A : Type*} [Fintype A] (f : A → F) :
    (∑ g, artinSchreierClassTwistCount F p f g)=p*Fintype.card A := by
  simp_rw [artinSchreierClassTwistCount_eq_twistedFiberCount F p]
  rw [sum_twistedFiberCount,Fintype.card_multiplicative,
    ←Nat.card_eq_fintype_card,card_artinSchreierClasses]

/-- Normalized true twist counts recover the actual class-character sum. -/
theorem normalized_artinSchreier_twist_character_sum {A : Type*} [Fintype A]
    (f : A → F) (χ : Multiplicative (ArtinSchreierClasses F p) →* ℂ) :
    (p : ℂ)⁻¹*(∑ g, χ g*(artinSchreierClassTwistCount F p f g : ℂ)) =
      ∑ x, χ (Multiplicative.ofAdd (artinSchreierClass F p (f x))) := by
  have hc : Fintype.card (Multiplicative (ArtinSchreierClasses F p))=p := by
    rw [Fintype.card_multiplicative,←Nat.card_eq_fintype_card,card_artinSchreierClasses]
  simpa only [artinSchreierClassTwistCount_eq_twistedFiberCount F p,hc] using
    normalized_twistedFiberCount_eq_sum
      (fun x => Multiplicative.ofAdd (artinSchreierClass F p (f x))) χ

/-- A one-sided bound on actual additive-twist counts bounds their character sum. -/
theorem norm_artinSchreier_character_sum_le_sqrt {A : Type*} [Fintype A]
    (f : A → F) (χ : Multiplicative (ArtinSchreierClasses F p) →* ℂ) (hχ : χ≠1)
    {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ g, (artinSchreierClassTwistCount F p f g : ℝ)≤ Q+c*Real.sqrt Q)
    (hbase : Q-d≤(Fintype.card A : ℝ)) :
    ‖∑ x, χ (Multiplicative.ofAdd (artinSchreierClass F p (f x)))‖≤(c+d)*Real.sqrt Q := by
  apply norm_character_fiber_sum_le_sqrt
    (fun x => Multiplicative.ofAdd (artinSchreierClass F p (f x))) χ hχ hQ hd ?_ hbase
  intro g
  rw [←artinSchreierClassTwistCount_eq_twistedFiberCount F p]
  exact hupper g

omit [Finite F] in
/-- Characters annihilating the actual Artin–Schreier image descend to its quotient. -/
theorem exists_artinSchreier_quotient_character (ψ : AddChar F ℂ)
    (hψ : ∀ y : F, ψ (y^p-y)=1) :
    ∃ χ : Multiplicative (ArtinSchreierClasses F p) →* ℂ,
      ∀ x, χ (Multiplicative.ofAdd (artinSchreierClass F p x))=ψ x := by
  have hker : (artinSchreierMap F p).range ≤ ψ.toAddMonoidHom.ker := by
    rintro x ⟨y,hy⟩
    change ψ x=1
    rw [←hy]
    exact hψ y
  let ψ' : AddChar (ArtinSchreierClasses F p) ℂ :=
    AddChar.toAddMonoidHomEquiv.symm
      (QuotientAddGroup.lift (artinSchreierMap F p).range ψ.toAddMonoidHom hker)
  exact ⟨ψ'.toMonoidHom,fun _ => rfl⟩

/-- True twist bounds give the original additive-character estimate without a quotient character premise. -/
theorem norm_artinSchreier_addChar_sum_le_sqrt {A : Type*} [Fintype A]
    (f : A → F) (ψ : AddChar F ℂ) (hψ : ψ≠1) (hAS : ∀ y : F, ψ (y^p-y)=1)
    {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ g, (artinSchreierClassTwistCount F p f g : ℝ)≤ Q+c*Real.sqrt Q)
    (hbase : Q-d≤(Fintype.card A : ℝ)) :
    ‖∑ x, ψ (f x)‖≤(c+d)*Real.sqrt Q := by
  obtain ⟨χ,hχ⟩ := exists_artinSchreier_quotient_character F p ψ hAS
  have hχ1 : χ≠1 := by
    intro h
    apply hψ
    ext x
    simpa only [h,MonoidHom.one_apply,AddChar.one_apply] using (hχ x).symm
  simpa only [hχ] using norm_artinSchreier_character_sum_le_sqrt F p f χ hχ1 hQ hd hupper hbase

section Trace
variable [Algebra (ZMod p) F]

omit [CharP F p] in
/-- The actual trace character annihilates the Artin–Schreier image. -/
theorem trace_addChar_artinSchreier (ψ : AddChar (ZMod p) ℂ) (y : F) :
    ψ (Algebra.trace (ZMod p) F (y^p-y))=1 := by
  rw [map_sub,trace_pow_prime p,ZMod.pow_card,sub_self,AddChar.map_zero_eq_one]

omit [CharP F p] in
/-- A nonprincipal prime-field character remains nonprincipal after field trace. -/
theorem trace_addChar_ne_one (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1) :
    ψ.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom≠1 := by
  intro h
  apply hψ
  ext a
  obtain ⟨y,rfl⟩ := Algebra.trace_surjective (ZMod p) F a
  exact congrArg (fun χ : AddChar F ℂ => χ y) h

/-- True additive twists control a prime-field character of the actual field trace. -/
theorem norm_artinSchreier_trace_sum_le_sqrt {A : Type*} [Fintype A]
    (f : A → F) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ≠1)
    {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ g, (artinSchreierClassTwistCount F p f g : ℝ)≤ Q+c*Real.sqrt Q)
    (hbase : Q-d≤(Fintype.card A : ℝ)) :
    ‖∑ x, ψ (Algebra.trace (ZMod p) F (f x))‖≤(c+d)*Real.sqrt Q := by
  exact norm_artinSchreier_addChar_sum_le_sqrt F p f
    (ψ.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom)
    (trace_addChar_ne_one F p ψ hψ) (trace_addChar_artinSchreier F p ψ)
    hQ hd hupper hbase
omit [CharP F p] in
/-- Every nonprincipal additive character is a nonzero scalar shift of a fixed trace character. -/
theorem exists_nonzero_trace_addChar_scalar (θ : AddChar (ZMod p) ℂ) (hθ : θ≠1)
    (ψ : AddChar F ℂ) (hψ : ψ≠1) :
    ∃ c : F, c≠0 ∧ ∀ x, ψ x=θ (Algebra.trace (ZMod p) F (c*x)) := by
  let : Fintype F := Fintype.ofFinite F
  let θF := θ.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have ht : θF≠0 := by
    simpa only [←AddChar.one_eq_zero] using trace_addChar_ne_one F p θ hθ
  obtain ⟨c,hc,_⟩ := existsUnique_addChar_mulShift θF ht ψ
  have hcx (x : F) : ψ x=θ (Algebra.trace (ZMod p) F (c*x)) :=
    (congrArg (fun χ : AddChar F ℂ => χ x) hc).symm
  refine ⟨c,?_,hcx⟩
  intro hc0
  apply hψ
  ext x
  simpa only [hc0,zero_mul,map_zero,AddChar.map_zero_eq_one,AddChar.one_apply] using hcx x

/-- Bounds for all actual nonzero scalar twists control every nonprincipal additive character. -/
theorem norm_addChar_sum_le_of_artinSchreier_twists {A : Type*} [Fintype A]
    (f : A → F) (θ : AddChar (ZMod p) ℂ) (hθ : θ≠1)
    (ψ : AddChar F ℂ) (hψ : ψ≠1) {Q c d : ℝ} (hQ : 1≤ Q) (hd : 0≤ d)
    (hupper : ∀ t : F, t≠0 → ∀ g,
      (artinSchreierClassTwistCount F p (fun x => t*f x) g : ℝ)≤ Q+c*Real.sqrt Q)
    (hbase : Q-d≤(Fintype.card A : ℝ)) :
    ‖∑ x, ψ (f x)‖≤(c+d)*Real.sqrt Q := by
  obtain ⟨t,ht,he⟩ := exists_nonzero_trace_addChar_scalar F p θ hθ ψ hψ
  simp_rw [he]
  exact norm_artinSchreier_trace_sum_le_sqrt F p (fun x => t*f x) θ hθ hQ hd
    (hupper t ht) hbase
end Trace

end
end ChowlaAndTwinPrimeOverFqT
