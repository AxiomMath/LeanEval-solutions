module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineSplitSelector
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddFinite

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineThetaFinite
open CongruenceSubgroup TernaryThetaLattice
variable {q : ℕ}

/-- The original character on a genuine finer affine congruence support in the SAME lattice. -/
def finite (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ℂ := by
  classical
  exact if AffineSplitSelector.selected (q*q) v.val then χ (v.val 0:ZMod q) else 0

lemma finite_norm (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) : ‖finite χ v‖≤1 := by
  classical
  unfold finite
  split_ifs
  · exact DirichletCharacter.norm_le_one χ _
  · simp

lemma character_one (χ : DirichletCharacter ℂ q) (v : Lattice (q*q))
    (hv : AffineSplitSelector.selected (q*q) v.val) : χ (v.val 0:ZMod q)=1 := by
  obtain ⟨k,hk⟩ := hv.2.2
  have hz : (v.val 0:ZMod q)=1 := by
    apply sub_eq_zero.mp
    have h : ((v.val 0-1:ℤ):ZMod q)=0 := by
      rw [hk]
      push_cast
      simp
    simpa only [Int.cast_sub,Int.cast_one] using h
  rw [hz,map_one]

lemma finite_eq (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    finite χ v=if AffineSplitSelector.selected (q*q) v.val then 1 else 0 := by
  classical
  unfold finite
  split_ifs with hv
  · exact character_one χ v hv
  · rfl

lemma finite_action (χ : DirichletCharacter ℂ q) (g : Gamma0 (q*q)) (v : Lattice (q*q)) :
    finite χ (action g v)=finite χ v := by
  classical
  rw [finite_eq,finite_eq]
  have h : AffineSplitSelector.selected (q*q) (action g v).val ↔
      AffineSplitSelector.selected (q*q) v.val := AffineSplitSelector.conjugate_iff _ g _
  simp only [h]

/-- Same original integral parameterization of the same original lattice. -/
def indexed (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) : ℂ := finite χ (parameter (q*q) w)

lemma indexed_eq (χ : DirichletCharacter ℂ q) (w : Fin 3→ℤ) :
    indexed χ w=if AffineSplitSelector.selected (q*q) (parameter (q*q) w).val then 1 else 0 :=
  finite_eq χ _

end DirichletWeylBound.AffineThetaFinite
