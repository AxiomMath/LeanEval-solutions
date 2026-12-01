module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanPoisson
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.KloostermanCosets

open Complex Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

abbrev SL2 := SL(2, ℤ)

/-- The genuine weight-zero nebentypus on Gamma0(q), with character chi^(-2). -/
def nebentypus {q : ℕ} (χ : DirichletCharacter ℂ q) : Gamma0 q →* ℂ :=
  ((χ⁻¹)^2).toMonoidHom.comp (Gamma0Map q)

theorem inverse_square (q : ℕ) (χ : DirichletCharacter ℂ q) :
    (χ⁻¹)^2 = χ^(-2 : ℤ) := by simp [_root_.zpow_neg,inv_pow]

theorem nebentypus_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    nebentypus χ g = (χ⁻¹ (g.val 1 1 : ZMod q))^2 := by
  change ((χ⁻¹)^2) (g.val 1 1 : ZMod q) = _
  exact MulChar.pow_apply' χ⁻¹ (by norm_num : (2 : ℕ) ≠ 0) _

/-- Gamma0Map takes values in units because its source is an actual group. -/
theorem Gamma0Map_isUnit {q : ℕ} (g : Gamma0 q) : IsUnit (Gamma0Map q g) :=
  (Group.isUnit g).map (Gamma0Map q)

theorem norm_nebentypus {q : ℕ} (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    ‖nebentypus χ g‖ = 1 := by
  obtain ⟨u,hu⟩ := Gamma0Map_isUnit g
  change ‖((χ⁻¹)^2) (Gamma0Map q g)‖ = 1
  rw [← hu]
  exact DirichletCharacter.unit_norm_eq_one _ u

/-- The integral translation matrix, as an element of SL(2,Z). -/
def translation (n : ℤ) : SL2 := ⟨!![1,n;0,1],by simp [Matrix.det_fin_two_of]⟩

theorem translation_eq_T_zpow (n : ℤ) : translation n = ModularGroup.T^n := by
  apply Subtype.ext
  exact (ModularGroup.coe_T_zpow n).symm

def translationGamma0 (q : ℕ) (n : ℤ) : Gamma0 q :=
  ⟨translation n,Gamma0_mem.mpr (by change ((0 : ℤ) : ZMod q) = 0; simp)⟩

theorem nebentypus_translation {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ) :
    nebentypus χ (translationGamma0 q n) = 1 := by
  rw [nebentypus_apply]
  have he : (translationGamma0 q n).val 1 1 = 1 := rfl
  rw [he,Int.cast_one,map_one,one_pow]

/-- The central matrix -I belongs to Gamma0 at every level. -/
def minusIdentity (q : ℕ) : Gamma0 q := ⟨-1,by simp [Gamma0_mem]⟩

theorem nebentypus_minusIdentity {q : ℕ} (χ : DirichletCharacter ℂ q) :
    nebentypus χ (minusIdentity q) = 1 := by
  rw [nebentypus_apply]
  have he : (minusIdentity q).val 1 1 = -1 := by simp [minusIdentity]
  rw [he,Int.cast_neg,Int.cast_one,← map_pow]
  simp

/-- Canonical integral top-left and bottom-right entries of the representative. -/
def upperLeft {c : ℕ} (d : (ZMod c)ˣ) : ℤ := ((↑(d⁻¹) : ZMod c).val : ℤ)
def lowerRight {c : ℕ} (d : (ZMod c)ˣ) : ℤ := ((d : ZMod c).val : ℤ)
def upperRight {c : ℕ} (d : (ZMod c)ˣ) : ℤ := (upperLeft d * lowerRight d - 1) / (c : ℤ)

theorem upperLeft_cast {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) :
    (upperLeft d : ZMod c) = (↑(d⁻¹) : ZMod c) := by simp [upperLeft]

theorem lowerRight_cast {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) :
    (lowerRight d : ZMod c) = (d : ZMod c) := by simp [lowerRight]

/-- The inverse residue relation is the exact integral Bezout divisibility. -/
theorem representative_divisibility {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) :
    (c : ℤ) ∣ upperLeft d * lowerRight d - 1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp
  rw [Int.cast_sub,Int.cast_mul,Int.cast_one,upperLeft_cast,lowerRight_cast,
    Units.inv_mul,sub_self]

theorem representative_det {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) :
    upperLeft d * lowerRight d - upperRight d * (c : ℤ) = 1 := by
  rw [upperRight,Int.ediv_mul_cancel (representative_divisibility d)]
  ring

/-- Actual determinant-one integer matrix with bottom row (c,d.val). -/
def representativeSL {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) : SL2 :=
  ⟨!![upperLeft d,upperRight d;(c : ℤ),lowerRight d],by
    rw [Matrix.det_fin_two_of]; exact representative_det d⟩

theorem representative_mem_Gamma0 {q c : ℕ} [NeZero c] (hqc : q ∣ c) (d : (ZMod c)ˣ) :
    representativeSL d ∈ Gamma0 q := by
  rw [Gamma0_mem]
  change ((c : ℤ) : ZMod q) = 0
  simpa only [Int.cast_natCast] using (ZMod.natCast_eq_zero_iff c q).mpr hqc

def representative {q c : ℕ} [NeZero c] (hqc : q ∣ c) (d : (ZMod c)ˣ) : Gamma0 q :=
  ⟨representativeSL d,representative_mem_Gamma0 hqc d⟩

/-- All actual integral SL2 matrices in the positive lower-left cell. -/
abbrev Cell (c : ℕ) := {g : SL2 // g 1 0 = (c : ℤ)}

def cellRepresentative {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) : Cell c :=
  ⟨representativeSL d,rfl⟩

/-- Every matrix in the c-cell lies in Gamma0(q) whenever q divides c. -/
def cellGamma0 {q c : ℕ} (hqc : q ∣ c) (g : Cell c) : Gamma0 q := by
  refine ⟨g.val,?_⟩
  rw [Gamma0_mem,g.property]
  simpa only [Int.cast_natCast] using (ZMod.natCast_eq_zero_iff c q).mpr hqc

/-- The determinant identity exposes the three entries used by the coset label. -/
theorem determinant_entries (g : SL2) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

/-- Bottom-right residue with top-left residue as its inverse. -/
def label {c : ℕ} (g : Cell c) : (ZMod c)ˣ where
  val := (g.val 1 1 : ZMod c)
  inv := (g.val 0 0 : ZMod c)
  val_inv := by
    have h := congrArg (fun a : ℤ => (a : ZMod c)) (determinant_entries g.val)
    rw [g.property] at h
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_self,mul_zero,sub_zero] at h
    simpa only [mul_comm] using h
  inv_val := by
    have h := congrArg (fun a : ℤ => (a : ZMod c)) (determinant_entries g.val)
    rw [g.property] at h
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_natCast,ZMod.natCast_self,mul_zero,sub_zero] using h

theorem label_representative {c : ℕ} [NeZero c] (d : (ZMod c)ˣ) :
    label (cellRepresentative d) = d := by
  apply Units.ext
  exact lowerRight_cast d

/-- Explicit entries under left and right integral translations. -/
theorem translation_matrix (g : SL2) (l r : ℤ) :
    (translation l * g * translation r).val =
      !![g 0 0 + l*g 1 0,(g 0 0+l*g 1 0)*r+g 0 1+l*g 1 1;
        g 1 0,g 1 0*r+g 1 1] := by
  change (!![1,l;0,1] * g.val * !![1,r;0,1]) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

/-- Integral left/right translations act on the fixed lower-left cell. -/
def translated {c : ℕ} (l r : ℤ) (g : Cell c) : Cell c := by
  refine ⟨translation l*g.val*translation r,?_⟩
  change (translation l*g.val*translation r).val 1 0 = _
  rw [translation_matrix]
  exact g.property

theorem translated_upperLeft {c : ℕ} (l r : ℤ) (g : Cell c) :
    (translated l r g).val 0 0 = g.val 0 0+l*(c : ℤ) := by
  change (translation l*g.val*translation r).val 0 0 = _
  rw [translation_matrix]
  change g.val 0 0+l*g.val 1 0 = _
  rw [g.property]

theorem translated_lowerRight {c : ℕ} (l r : ℤ) (g : Cell c) :
    (translated l r g).val 1 1 = (c : ℤ)*r+g.val 1 1 := by
  change (translation l*g.val*translation r).val 1 1 = _
  rw [translation_matrix]
  change g.val 1 0*r+g.val 1 1 = _
  rw [g.property]

/-- The unit label is preserved by both translations. -/
theorem label_translated {c : ℕ} (l r : ℤ) (g : Cell c) : label (translated l r g) = label g := by
  apply Units.ext
  change ((translated l r g).val 1 1 : ZMod c) = (g.val 1 1 : ZMod c)
  rw [translated_lowerRight]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_add]

/-- In an SL2 matrix with nonzero lower-left entry, the other three entries determine the fourth. -/
theorem matrix_eq_of_three_entries (g h : SL2) (hc : g 1 0 ≠ 0)
    (ha : g 0 0 = h 0 0) (hc' : g 1 0 = h 1 0) (hd : g 1 1 = h 1 1) : g = h := by
  have hb : g 0 1 = h 0 1 := by
    apply mul_right_cancel₀ hc
    have hg := determinant_entries g
    have hh := determinant_entries h
    rw [← ha,← hc',← hd] at hh
    linarith
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc'
  · exact hd

/-- Matrices with identical labels differ by actual left and right integral translations. -/
theorem exists_translations_of_label_eq {c : ℕ} [NeZero c] (g h : Cell c)
    (he : label g = label h) : ∃ l r : ℤ, translated l r g = h := by
  have hd : (g.val 1 1 : ZMod c) = (h.val 1 1 : ZMod c) := congrArg Units.val he
  have ha : (g.val 0 0 : ZMod c) = (h.val 0 0 : ZMod c) :=
    congrArg (fun u : (ZMod c)ˣ => (↑(u⁻¹) : ZMod c)) he
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mp hd
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mp ha
  refine ⟨l,r,?_⟩
  apply Subtype.ext
  apply matrix_eq_of_three_entries
  · rw [(translated l r g).property]
    exact_mod_cast NeZero.ne c
  · rw [translated_upperLeft]
    linarith
  · exact (translated l r g).property.trans h.property.symm
  · rw [translated_lowerRight]
    linarith

/-- Precise double-translation classification, not only invariance of a proposed label. -/
theorem label_eq_iff_translations {c : ℕ} [NeZero c] (g h : Cell c) :
    label g = label h ↔ ∃ l r : ℤ, translated l r g = h := by
  constructor
  · exact exists_translations_of_label_eq g h
  · rintro ⟨l,r,rfl⟩
    exact (label_translated l r g).symm

/-- The equivalence relation is exactly double translation by the integral unipotent subgroup. -/
def doubleCosetSetoid (c : ℕ) : Setoid (Cell c) where
  r g h := label g = label h
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩

/-- Actual double-translation classes are parametrized by units modulo c. -/
def doubleCosetEquiv (c : ℕ) [NeZero c] : Quotient (doubleCosetSetoid c) ≃ (ZMod c)ˣ where
  toFun := Quotient.lift label (fun _ _ h => h)
  invFun d := Quotient.mk _ (cellRepresentative d)
  left_inv z := Quotient.inductionOn z fun g => Quotient.sound (label_representative (label g))
  right_inv d := label_representative d

instance doubleCoset_fintype (c : ℕ) [NeZero c] : Fintype (Quotient (doubleCosetSetoid c)) :=
  Fintype.ofEquiv (ZMod c)ˣ (doubleCosetEquiv c).symm

theorem card_doubleCosets (c : ℕ) [NeZero c] : Fintype.card (Quotient (doubleCosetSetoid c)) = c.totient := by
  rw [Fintype.card_congr (doubleCosetEquiv c),ZMod.card_units_eq_totient]

/-- Canonical representatives really represent every matrix in the c-cell. -/
theorem representative_class {c : ℕ} [NeZero c] (g : Cell c) :
    ∃ l r : ℤ, translated l r (cellRepresentative (label g)) = g :=
  exists_translations_of_label_eq _ g (label_representative (label g))

/-- These are the actual left/right translations inside Gamma0(q). -/
theorem translatedGamma0 {q c : ℕ} (hqc : q ∣ c) (l r : ℤ) (g : Cell c) :
    cellGamma0 hqc (translated l r g) =
      translationGamma0 q l * cellGamma0 hqc g * translationGamma0 q r := by
  apply Subtype.ext
  rfl

theorem cellGamma0_injective {q c : ℕ} (hqc : q ∣ c) : Function.Injective (cellGamma0 hqc) := by
  intro g h he
  apply Subtype.ext
  exact congrArg (fun x : Gamma0 q => x.val) he

/-- The inverse nebentypus is exactly the character-square orientation in the finite sum. -/
theorem inv_nebentypus_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    (nebentypus χ g)⁻¹ = (χ (g.val 1 1 : ZMod q))^2 := by
  rw [nebentypus_apply,MulChar.inv_apply_eq_inv',inv_pow,inv_inv]

theorem conjugate_nebentypus {q : ℕ} (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    starRingEnd ℂ (nebentypus χ g) = (χ (g.val 1 1 : ZMod q))^2 := by
  rw [← Complex.inv_eq_conj (norm_nebentypus χ g),inv_nebentypus_apply]

/-- The nebentypus is unchanged by either translation on the actual Gamma0 c-cell. -/
theorem nebentypus_translated {q c : ℕ} (χ : DirichletCharacter ℂ q) (hqc : q ∣ c)
    (l r : ℤ) (g : Cell c) :
    nebentypus χ (cellGamma0 hqc (translated l r g)) = nebentypus χ (cellGamma0 hqc g) := by
  rw [nebentypus_apply,nebentypus_apply]
  change (χ⁻¹ ((translated l r g).val 1 1 : ZMod q))^2 = (χ⁻¹ (g.val 1 1 : ZMod q))^2
  rw [translated_lowerRight]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,(ZMod.natCast_eq_zero_iff c q).mpr hqc,
    zero_mul,zero_add]

/-- The finite geometric summand has bottom-right-first phase, matching the existing convention.
With the usual top-left-first ordering its parameters are interchanged. -/
def matrixTerm {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c)
    (a b : ZMod c) (g : Cell c) : ℂ :=
  (nebentypus χ (cellGamma0 hqc g))⁻¹ *
    ZMod.stdAddChar (a*(g.val 1 1 : ZMod c)+b*(g.val 0 0 : ZMod c))

theorem matrixTerm_translated {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c)
    (a b : ZMod c) (l r : ℤ) (g : Cell c) :
    matrixTerm χ hqc a b (translated l r g) = matrixTerm χ hqc a b g := by
  rw [matrixTerm,matrixTerm,nebentypus_translated,translated_lowerRight,translated_upperLeft]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,zero_mul,zero_add,add_zero]

/-- The actual matrix summand descends to double-translation classes. -/
def cosetTerm {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c)
    (a b : ZMod c) : Quotient (doubleCosetSetoid c) → ℂ :=
  Quotient.lift (matrixTerm χ hqc a b) (by
    intro g h he
    obtain ⟨l,r,hr⟩ := exists_translations_of_label_eq g h he
    rw [← hr,matrixTerm_translated])

/-- Genuine finite sum over double-translation classes of integral matrices. -/
def cosetSum {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c) (a b : ZMod c) : ℂ :=
  ∑ z : Quotient (doubleCosetSetoid c), cosetTerm χ hqc a b z

/-- The same geometric sum on the checked canonical determinant-one representatives. -/
def geometricSum {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c) (a b : ZMod c) : ℂ :=
  ∑ d : (ZMod c)ˣ, matrixTerm χ hqc a b (cellRepresentative d)

theorem cosetSum_eq_geometricSum {q c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ q) (hqc : q ∣ c)
    (a b : ZMod c) : cosetSum χ hqc a b = geometricSum χ hqc a b := by
  have h := (doubleCosetEquiv c).symm.sum_comp (cosetTerm χ hqc a b)
  exact h.symm

/-- Exact nebentypus on a representative, reduced to the character modulus q. -/
theorem representative_weight {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (d : (ZMod (q*r))ˣ) :
    (nebentypus χ (cellGamma0 (dvd_mul_right q r) (cellRepresentative d)))⁻¹ =
      (χ (CompleteCharacterSum.toModulus q r (d : ZMod (q*r))))^2 := by
  rw [inv_nebentypus_apply]
  change (χ (lowerRight d : ZMod q))^2 = _
  have hd := congrArg (CompleteCharacterSum.toModulus q r) (lowerRight_cast d)
  rw [map_intCast] at hd
  rw [hd]

/-- Exact finite Bruhat arithmetic: inverse chi^(-2) nebentypus gives the existing chi(d)^2 sum. -/
theorem geometricSum_eq_twistedKloosterman {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (a b : ZMod (q*r)) :
    geometricSum χ (dvd_mul_right q r) a b = KloostermanPoisson.twistedKloosterman χ a b := by
  unfold geometricSum KloostermanPoisson.twistedKloosterman
  apply Finset.sum_congr rfl
  intro d _
  rw [matrixTerm,representative_weight]
  change _ * ZMod.stdAddChar (a*(lowerRight d : ZMod (q*r))+b*(upperLeft d : ZMod (q*r))) = _
  rw [lowerRight_cast,upperLeft_cast]

/-- The finite geometric sum on actual double cosets equals the exact twisted Kloosterman sum. -/
theorem cosetSum_eq_twistedKloosterman {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (a b : ZMod (q*r)) :
    cosetSum χ (dvd_mul_right q r) a b = KloostermanPoisson.twistedKloosterman χ a b := by
  rw [cosetSum_eq_geometricSum,geometricSum_eq_twistedKloosterman]

end DirichletWeylBound.KloostermanCosets
