module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedInducingPair

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryCompatibleNorm
open Classical Complex BoundarySeparatedRow BoundaryCompatibleNormalForm BoundaryFiniteNorm

/-- Original character compatibility fixes both separated factors, with their exact inverse squares. -/
lemma compatible_value {a b : ℕ} (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b)
    (hc : ∀ z : ℤ,((χ⁻¹)^2) (z:ZMod (a*b))=κ (z:ZMod a)*η (z:ZMod b)) :
    row h κ η=row h (MixedInducingPair.axisCharacter h χ)
      (MixedInducingPair.transverseCharacter h χ) := by
  obtain ⟨rfl,rfl⟩ := factors h χ κ η hc
  rfl

lemma original_separated {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) :
    squared (fun cd : ZMod (a*b)×ZMod (a*b)=>row h (MixedInducingPair.axisCharacter h χ)
      (MixedInducingPair.transverseCharacter h χ) cd.1 cd.2)=
      (b:ℝ)*(Nat.totient (a*b):ℝ) :=
  BoundarySeparatedNorm.squared h _ _

/-- A literal compatible row has the exact mass of its original separated channel. -/
lemma compatible_norm {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (K : ZMod (a*b)×ZMod (a*b)→ℂ)
    (hK : ∀ c d : ℤ,K ((c:ZMod (a*b)),(d:ZMod (a*b)))=
      row h κ η (c:ZMod (a*b)) (d:ZMod (a*b)))
    (hc : ∀ z : ℤ,((χ⁻¹)^2) (z:ZMod (a*b))=κ (z:ZMod a)*η (z:ZMod b)) :
    squared K=(b:ℝ)*(Nat.totient (a*b):ℝ) := by
  have he : K=fun cd : ZMod (a*b)×ZMod (a*b)=>row h (MixedInducingPair.axisCharacter h χ)
      (MixedInducingPair.transverseCharacter h χ) cd.1 cd.2 := by
    funext cd
    obtain ⟨c,hc'⟩ := ZMod.intCast_surjective cd.1
    obtain ⟨d,hd'⟩ := ZMod.intCast_surjective cd.2
    have hv := hK c d
    rw [hc',hd',compatible_value h χ κ η hc] at hv
    exact hv
  rw [he,original_separated]

lemma hasForm_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : HasForm χ K) :
    ∃ b : ℕ,0<b ∧ b∣q ∧ squared K=(b:ℝ)*(Nat.totient q:ℝ) := by
  obtain ⟨a,b,rfl,h,κ,η,hK,hc⟩ := hK
  have : NeZero a := ⟨fun hz=>NeZero.ne (a*b) (by rw [hz,zero_mul])⟩
  have : NeZero b := ⟨fun hz=>NeZero.ne (a*b) (by rw [hz,mul_zero])⟩
  exact ⟨b,NeZero.pos b,b.dvd_mul_left a,compatible_norm h χ κ η K hK hc⟩

lemma hasForm_positive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : HasForm χ K) : 0<squared K := by
  obtain ⟨b,hb,_,he⟩ := hasForm_norm χ K hK
  rw [he]
  exact mul_pos (by exact_mod_cast hb)
    (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

/-- Every actual odd-level atom has this positive finite mass, regardless of its tensor presentation. -/
lemma atom_norm {q : ℕ} [NeZero q] (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : BoundaryAtomData.Atom q χ K) :
    ∃ b : ℕ,0<b ∧ b∣q ∧ squared K=(b:ℝ)*(Nat.totient q:ℝ) :=
  hasForm_norm χ K (of_atom hK ho)

lemma atom_ne_zero {q : ℕ} [NeZero q] (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : BoundaryAtomData.Atom q χ K) : K≠0 :=
  ne_zero K (hasForm_positive χ K (of_atom hK ho))

lemma atom_normalized_norm {q : ℕ} [NeZero q] (ho : Odd q) (χ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : BoundaryAtomData.Atom q χ K) :
    ‖(WithLp.toLp 2 (normalized K) : EuclideanSpace ℂ (ZMod q×ZMod q))‖=1 :=
  normalized_norm K (hasForm_positive χ K (of_atom hK ho))

end DirichletWeylBound.BoundaryCompatibleNorm
