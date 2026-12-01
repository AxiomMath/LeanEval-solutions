module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7IndexFour
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7IndexFive

@[expose] public section

open Group

namespace Submission.Section7IndexFive

open AbsoluteProfiniteRigidity.Section7AbelianQuotients
open AbsoluteProfiniteRigidity.Section7Presentation
open Submission.BianchiPresentationGenerators
open Submission.Section7PowerAbelianizationWitness
open Submission.Section7SchreierCocycle

noncomputable section

/-- Ordinary transitivity of the generated subgroup implies the finite
fixed-point certificate used by the degree-five classifier. -/
theorem isTransitiveFinFiveTriple_of_closure
    (a b c : Equiv.Perm (Fin 5))
    (h : ∀ i : Fin 5, ∃ p : Equiv.Perm (Fin 5),
      p ∈ Subgroup.closure ({a, b, c} : Set (Equiv.Perm (Fin 5))) ∧
        p 0 = i) :
    IsTransitiveFinFiveTriple a b c := by
  intro i
  by_contra hmove
  simp only [not_or, not_ne_iff] at hmove
  let K : Subgroup (Equiv.Perm (Fin 5)) :=
    { carrier := {p | p i = i}
      one_mem' := rfl
      mul_mem' := by
        intro p q hp hq
        exact (congrArg p hq).trans hp
      inv_mem' := by
        intro p hp
        apply p.injective
        simpa using hp.symm }
  have hgenerators :
      ({a, b, c} : Set (Equiv.Perm (Fin 5))) ⊆ K := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact hmove.1
    · exact hmove.2.1
    · exact hmove.2.2
  have hclosure :
      Subgroup.closure ({a, b, c} : Set (Equiv.Perm (Fin 5))) ≤ K :=
    (Subgroup.closure_le K).2 hgenerators
  let j : Fin 5 := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp [j]
    split_ifs with hi
    · subst i
      decide
    · intro hzero
      exact hi hzero.symm
  obtain ⟨p, hp, hp0⟩ := h i
  obtain ⟨q, hq, hq0⟩ := h j
  have hr : q * p⁻¹ ∈
      Subgroup.closure ({a, b, c} : Set (Equiv.Perm (Fin 5))) :=
    (Subgroup.closure ({a, b, c} : Set (Equiv.Perm (Fin 5)))).mul_mem
      hq ((Subgroup.closure ({a, b, c} : Set (Equiv.Perm (Fin 5)))).inv_mem hp)
  have hrfix : (q * p⁻¹) i = i := hclosure hr
  have hpinv : p⁻¹ i = 0 := by
    rw [← hp0]
    simp
  have hrij : (q * p⁻¹) i = j := by
    change q (p⁻¹ i) = j
    rw [hpinv, hq0]
  exact hji (hrij.symm.trans hrfix)

/-- The transitive coset action of an index-five subgroup is the canonical
degree-five action, after relabelling its five cosets. -/
theorem bianchi_index_five_coset_action_normalForm
    (H : Subgroup PSL3) (hindex : H.index = 5) :
    ∃ e : (PSL3 ⧸ H) ≃ Fin 5,
      e.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) x) = indexFiveX ∧
      e.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) y) = indexFiveY ∧
      e.permCongr (MulAction.toPermHom PSL3 (PSL3 ⧸ H) z) = indexFiveZ := by
  let T := PSL3 ⧸ H
  letI : Finite T :=
    Subgroup.index_ne_zero_iff_finite.mp (by simpa [hindex])
  letI : Fintype T := Fintype.ofFinite T
  have hcard : Nat.card T = 5 := by
    rw [← H.index_eq_card]
    exact hindex
  let e₀ : T ≃ Fin 5 := (Finite.equivFin T).trans (finCongr hcard)
  let ρ : PSL3 →* Equiv.Perm T := MulAction.toPermHom PSL3 T
  let ψ : PSL3 →* Equiv.Perm (Fin 5) :=
    e₀.permCongrHom.toMonoidHom.comp ρ
  have hrel : SatisfiesRelators (ψ x) (ψ y) (ψ z) :=
    AbsoluteProfiniteRigidity.Section7AbelianQuotients.satisfiesRelators_map
      bianchi_relators ψ
  have horbit : ∀ i : Fin 5, ∃ p : Equiv.Perm (Fin 5),
      p ∈ Subgroup.closure ({ψ x, ψ y, ψ z} :
        Set (Equiv.Perm (Fin 5))) ∧ p 0 = i := by
    intro i
    obtain ⟨g, hg⟩ :=
      MulAction.IsPretransitive.exists_smul_eq (M := PSL3) (α := T)
        (e₀.symm 0) (e₀.symm i)
    refine ⟨ψ g, ?_, ?_⟩
    · have hgcl : g ∈ Subgroup.closure ({x, y, z} : Set PSL3) := by
        rw [bianchi_generators]
        exact Subgroup.mem_top g
      have hmap : ψ g ∈
          Subgroup.map ψ (Subgroup.closure ({x, y, z} : Set PSL3)) :=
        ⟨g, hgcl, rfl⟩
      rw [MonoidHom.map_closure] at hmap
      simpa only [Set.image_insert_eq, Set.image_singleton] using hmap
    · change e₀ (g • e₀.symm 0) = i
      rw [hg, e₀.apply_symm_apply]
  have htrans : IsTransitiveFinFiveTriple (ψ x) (ψ y) (ψ z) :=
    isTransitiveFinFiveTriple_of_closure (ψ x) (ψ y) (ψ z) horbit
  obtain ⟨d, hdx, hdy, hdz⟩ :=
    finFive_relator_transitive_normalForm (ψ x) (ψ y) (ψ z) hrel htrans
  refine ⟨e₀.trans d, ?_, ?_, ?_⟩
  · change d.permCongr (e₀.permCongr (ρ x)) = indexFiveX
    exact hdx
  · change d.permCongr (e₀.permCongr (ρ y)) = indexFiveY
    exact hdy
  · change d.permCongr (e₀.permCongr (ρ z)) = indexFiveZ
    exact hdz

/-- Every homomorphism from an index-five subgroup to a commutative
exponent-two group is trivial. -/
theorem bianchi_index_five_hom_eq_one_of_exponent_two
    (H : Subgroup PSL3) (hindex : H.index = 5)
    {A : Type*} [CommGroup A] (hsq : ∀ a : A, a ^ 2 = 1)
    (q : H →* A) : q = 1 := by
  let T := PSL3 ⧸ H
  obtain ⟨φ, hφx, hφy, hφz⟩ :=
    bianchi_index_five_coset_action_normalForm H hindex
  let o : T := (↑(1 : PSL3) : PSL3 ⧸ H)
  let e := quotientStabilizerEquiv H
  let q' : MulAction.stabilizer PSL3 o →* A :=
    q.comp e.toMonoidHom
  let C : PSL3 → Fin 5 → A := fun g i ↦
    q' (schreierCocycle o g (φ.symm i))
  let X : Fin 5 → A := C x
  let Y : Fin 5 → A := C y
  let Z : Fin 5 → A := C z
  have hinv (a : A) : a⁻¹ = a := by
    have ha : a * a = 1 := by simpa only [pow_two] using hsq a
    exact (eq_inv_of_mul_eq_one_left ha).symm
  have hxcoord (i : Fin 5) :
      φ (x • φ.symm i) = indexFiveX i := by
    have hi := DFunLike.congr_fun hφx i
    change φ (x • φ.symm i) = indexFiveX i at hi
    exact hi
  have hycoord (i : Fin 5) :
      φ (y • φ.symm i) = indexFiveY i := by
    have hi := DFunLike.congr_fun hφy i
    change φ (y • φ.symm i) = indexFiveY i at hi
    exact hi
  have hzcoord (i : Fin 5) :
      φ (z • φ.symm i) = indexFiveZ i := by
    have hi := DFunLike.congr_fun hφz i
    change φ (z • φ.symm i) = indexFiveZ i at hi
    exact hi
  have hxact (i : Fin 5) :
      x • φ.symm i = φ.symm (indexFiveX i) := by
    apply φ.injective
    simpa using hxcoord i
  have hyact (i : Fin 5) :
      y • φ.symm i = φ.symm (indexFiveY i) := by
    apply φ.injective
    simpa using hycoord i
  have hzact (i : Fin 5) :
      z • φ.symm i = φ.symm (indexFiveZ i) := by
    apply φ.injective
    simpa using hzcoord i
  have hxinvact (i : Fin 5) :
      x⁻¹ • φ.symm i = φ.symm (indexFiveX⁻¹ i) := by
    apply (MulAction.toPerm x).injective
    change x • (x⁻¹ • φ.symm i) =
      x • φ.symm (indexFiveX⁻¹ i)
    rw [smul_inv_smul, hxact]
    simp
  have C_mul (g h : PSL3) (i : Fin 5) :
      C (g * h) i = C g (φ (h • φ.symm i)) * C h i := by
    simp [C, schreierCocycle_mul]
  have C_inv (g : PSL3) (i : Fin 5) :
      C g⁻¹ i = (C g (φ (g⁻¹ • φ.symm i)))⁻¹ := by
    simp [C, schreierCocycle_inv]
  have C_square (g : PSL3) (hg : g ^ 2 = 1) (i : Fin 5) :
      C g (φ (g • φ.symm i)) * C g i = 1 := by
    have hr : q' (schreierCocycle o (g ^ 2) (φ.symm i)) = 1 := by
      rw [hg]
      simp
    rw [show g ^ 2 = g * g by simp [pow_two],
      schreierCocycle_mul, map_mul] at hr
    simpa [C] using hr
  have C_cube (g : PSL3) (hg : g ^ 3 = 1) (i : Fin 5) :
      C g (φ (g • (g • φ.symm i))) *
        C g (φ (g • φ.symm i)) * C g i = 1 := by
    have hr : q' (schreierCocycle o (g ^ 3) (φ.symm i)) = 1 := by
      rw [hg]
      simp
    rw [show g ^ 3 = (g * g) * g by simp [pow_succ, pow_two],
      schreierCocycle_mul, schreierCocycle_mul, map_mul, map_mul] at hr
    simpa [C] using hr
  have hX0 : X 0 * X 0 * X 0 = 1 := by
    simpa [X, hxact, indexFiveX, Equiv.swap_apply_def] using
      C_cube x bianchi_relators.1 0
  have hX1 : X 1 * X 1 * X 1 = 1 := by
    simpa [X, hxact, indexFiveX, Equiv.swap_apply_def] using
      C_cube x bianchi_relators.1 1
  have hX234 : X 4 * X 3 * X 2 = 1 := by
    simpa [X, hxact, indexFiveX, Equiv.swap_apply_def] using
      C_cube x bianchi_relators.1 2
  have hY12 : Y 2 * Y 1 = 1 := by
    simpa [Y, hyact, indexFiveY, Equiv.swap_apply_def] using
      C_square y bianchi_relators.2.1 1
  have hY34 : Y 4 * Y 3 = 1 := by
    simpa [Y, hyact, indexFiveY, Equiv.swap_apply_def] using
      C_square y bianchi_relators.2.1 3
  let u : PSL3 := y * x⁻¹
  have huact (i : Fin 5) :
      u • φ.symm i =
        φ.symm (indexFiveY (indexFiveX⁻¹ i)) := by
    dsimp [u]
    rw [mul_smul, hxinvact, hyact]
    simp only [Equiv.Perm.inv_def]
  have huvalue (i : Fin 5) :
      C u i = Y (indexFiveX⁻¹ i) * (X (indexFiveX⁻¹ i))⁻¹ := by
    dsimp [u]
    rw [C_mul, C_inv]
    simp [X, Y, hxinvact]
  have hYX0 : Y 0 * X 0 * Y 0 * X 0 * Y 0 * X 0 = 1 := by
    have hu := C_cube u bianchi_relators.2.2.2.1 0
    simpa [huact, huvalue, indexFiveX, indexFiveY,
      Equiv.swap_apply_def, hinv, mul_assoc] using hu
  have hYX1 : Y 2 * X 2 * Y 4 * X 4 * Y 1 * X 1 = 1 := by
    have hu := C_cube u bianchi_relators.2.2.2.1 1
    simpa [huact, huvalue, indexFiveX, indexFiveY,
      Equiv.swap_apply_def, hinv, mul_assoc] using hu
  have hZ02 : Z 2 * Z 0 = 1 := by
    simpa [Z, hzact, indexFiveZ, Equiv.swap_apply_def] using
      C_square z bianchi_relators.2.2.1 0
  have hZ34 : Z 4 * Z 3 = 1 := by
    simpa [Z, hzact, indexFiveZ, Equiv.swap_apply_def] using
      C_square z bianchi_relators.2.2.1 3
  let v : PSL3 := z * x⁻¹
  have hvact (i : Fin 5) :
      v • φ.symm i =
        φ.symm (indexFiveZ (indexFiveX⁻¹ i)) := by
    dsimp [v]
    rw [mul_smul, hxinvact, hzact]
    simp only [Equiv.Perm.inv_def]
  have hvvalue (i : Fin 5) :
      C v i = Z (indexFiveX⁻¹ i) * (X (indexFiveX⁻¹ i))⁻¹ := by
    dsimp [v]
    rw [C_mul, C_inv]
    simp [X, Z, hxinvact]
  have hZX1 : Z 1 * X 1 * Z 1 * X 1 * Z 1 * X 1 = 1 := by
    have hv := C_cube v bianchi_relators.2.2.2.2.1 1
    simpa [hvact, hvvalue, indexFiveX, indexFiveZ,
      Equiv.swap_apply_def, hinv, mul_assoc] using hv
  have hZX0 : Z 2 * X 2 * Z 4 * X 4 * Z 0 * X 0 = 1 := by
    have hv := C_cube v bianchi_relators.2.2.2.2.1 0
    simpa [hvact, hvvalue, indexFiveX, indexFiveZ,
      Equiv.swap_apply_def, hinv, mul_assoc] using hv
  obtain ⟨b, hbX, hbY, hbZ⟩ := indexFive_cocycle_is_coboundary
    hsq X Y Z hX0 hX1 hX234 hY12 hY34 hYX0 hYX1
      hZ02 hZ34 hZX1 hZX0
  let B : T → A := fun a ↦ b (φ a)
  have hxgenerator (a : T) :
      q' (schreierCocycle o x a) = B (x • a) * (B a)⁻¹ := by
    have hx := hbX (φ a)
    rw [← hxcoord (φ a)] at hx
    simpa [C, X, B] using hx
  have hygenerator (a : T) :
      q' (schreierCocycle o y a) = B (y • a) * (B a)⁻¹ := by
    have hy := hbY (φ a)
    rw [← hycoord (φ a)] at hy
    simpa [C, Y, B] using hy
  have hzgenerator (a : T) :
      q' (schreierCocycle o z a) = B (z • a) * (B a)⁻¹ := by
    have hz := hbZ (φ a)
    rw [← hzcoord (φ a)] at hz
    simpa [C, Z, B] using hz
  have hgenerator : ∀ g ∈ ({x, y, z} : Set PSL3), ∀ a : T,
      q' (schreierCocycle o g a) = B (g • a) * (B a)⁻¹ := by
    intro g hg a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact hxgenerator a
    · exact hygenerator a
    · exact hzgenerator a
  have hall := schreierCocycle_eq_coboundary_of_generators
    o ({x, y, z} : Set PSL3) bianchi_generators q' B hgenerator
  apply MonoidHom.ext
  intro h
  have hfix : (h : PSL3) • o = o := by
    rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]
    exact h.property
  have hcob := hall (h : PSL3) o
  have hleft : q' (schreierCocycle o (h : PSL3) o) = q h := by
    change q (quotientSchreierCocycle H (h : PSL3)
      (↑(1 : PSL3) : PSL3 ⧸ H)) = q h
    rw [quotientSchreierCocycle_subgroup]
  rw [hleft, hfix] at hcob
  simpa using hcob

/-- The mod-two abelianization of every index-five subgroup is trivial. -/
theorem index_five_modPowerAbelianization_two_natCard
    (H : Subgroup PSL3) (hindex : H.index = 5) :
    Nat.card (ModPowerAbelianization H 2) = 1 := by
  letI : Group.FG PSL3 := Submission.bianchiGroup_fg
  have hindex0 : H.index ≠ 0 := by
    rw [hindex]
    norm_num
  letI : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hindex0
  letI : Group.FG H := Subgroup.fg_of_index_ne_zero H
  letI : Finite (ModPowerAbelianization H 2) :=
    modPowerAbelianization_finite H (by norm_num)
  letI : (powMonoidHom 2 : Abelianization H →*
      Abelianization H).range.Normal := by
    infer_instance
  let q : H →* ModPowerAbelianization H 2 :=
    (QuotientGroup.mk'
      (powMonoidHom 2 : Abelianization H →*
        Abelianization H).range).comp Abelianization.of
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective
      (powMonoidHom 2 : Abelianization H →*
        Abelianization H).range).comp QuotientGroup.mk_surjective
  have hqone : q = 1 :=
    bianchi_index_five_hom_eq_one_of_exponent_two H hindex
      (fun a ↦ modPowerAbelianization_pow_eq_one H 2 a) q
  have hall : ∀ a : ModPowerAbelianization H 2, a = 1 := by
    intro a
    obtain ⟨h, rfl⟩ := hq a
    have hone := DFunLike.congr_fun hqone h
    simpa using hone
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ (hall a).trans (hall b).symm⟩, ⟨1⟩⟩

/-- The presentation and degree-five coset classification discharge the
ambient low-index mod-power bound through index five. -/
theorem ambientLowIndexModPowerBound_five :
    AmbientLowIndexModPowerBound PSL3 5 := by
  intro d hd0 hdle
  by_cases hdle4 : d ≤ 4
  · exact Submission.Section7IndexFour.ambientLowIndexModPowerBound_four
      d hd0 hdle4
  · have hd : d = 5 := by omega
    subst d
    refine ⟨2, by norm_num, ?_⟩
    intro H hH
    rw [index_five_modPowerAbelianization_two_natCard H hH]
    norm_num

end

end Submission.Section7IndexFive
