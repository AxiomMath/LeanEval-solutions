module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.CollisionProd
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
public import TauCeti.RepresentationTheory.CharacterTable.Table

/-!
# T1: Schur-type averaging for irreducible representations

For an irreducible complex representation `ρ` of a finite group `G` of degree `d`:
* a conjugation-invariant element `w` of `ℂ[G]` acts by a scalar (`asAlgebraHom_eq_of_conj`);
* `Σ_y ρ(y x⁻¹ y⁻¹) = (|G|/d) χ(x⁻¹)`, and `Σ_x χ(x⁻¹) ρ(x) = (|G|/d)`;
* hence `Σ_{x,y} ρ⁅x,y⁆ = (|G|/d)²` and `Σ_{p : Fin D → G × G} ρ(commProd p) = (|G|/d)^(2D)`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `Character`.

Reference: Schur's lemma, Isaacs, *Character theory of finite groups*, Thm. 2.13 and Thm. 3.6.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open scoped MonoidAlgebra commutatorElement

universe u

section Center

variable {G : Type u} [Group G] [Fintype G]

/-- A conjugation-invariant element of the group algebra is central. -/
theorem mem_center_of_conj_eq (w : ℂ[G])
    (h : ∀ g : G, MonoidAlgebra.of ℂ G g * w * MonoidAlgebra.of ℂ G g⁻¹ = w) :
    w ∈ Subalgebra.center ℂ ℂ[G] := by
  rw [Subalgebra.mem_center_iff]
  intro b
  induction b using MonoidAlgebra.induction_on with
  | of g =>
    have := h g
    calc MonoidAlgebra.of ℂ G g * w = MonoidAlgebra.of ℂ G g * w * MonoidAlgebra.of ℂ G g⁻¹ *
          MonoidAlgebra.of ℂ G g := by
          rw [mul_assoc (MonoidAlgebra.of ℂ G g * w), ← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = w * MonoidAlgebra.of ℂ G g := by rw [this]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx]

/-- The conjugation average `Σ_y y a y⁻¹` is central. -/
theorem avg_mem_center (a : ℂ[G]) :
    (∑ y : G, MonoidAlgebra.of ℂ G y * a * MonoidAlgebra.of ℂ G y⁻¹) ∈
      Subalgebra.center ℂ ℂ[G] := by
  apply mem_center_of_conj_eq
  intro g
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, map_mul, map_inv, mul_inv_rev, mul_assoc]

end Center

section Rep

variable {G : Type u} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : _root_.Representation ℂ G V) [ρ.IsIrreducible]

open Module (finrank)

/-- The trace of `ρ(y) A ρ(y)⁻¹` is the trace of `A`. -/
theorem trace_conj_rep (y : G) (A : Module.End ℂ V) :
    LinearMap.trace ℂ V (ρ y * A * ρ y⁻¹) = LinearMap.trace ℂ V A := by
  rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- A conjugation-invariant element of `ℂ[G]` acts on an irreducible representation by a scalar
`c`, whose product with the degree is the trace. -/
theorem asAlgebraHom_central (w : ℂ[G]) (hw : w ∈ Subalgebra.center ℂ ℂ[G]) :
    ∃ c : ℂ, ρ.asAlgebraHom w = c • LinearMap.id ∧
      LinearMap.trace ℂ V (ρ.asAlgebraHom w) = c * finrank ℂ V := by
  have h1 := TauCeti.Representation.asAlgebraHom_center ρ ⟨w, hw⟩
  exact ⟨_, h1, TauCeti.Representation.trace_asAlgebraHom_center ρ ⟨w, hw⟩⟩

/-- `Σ_y ρ(y) A ρ(y⁻¹) = (|G| tr A / d)`. -/
theorem asAlgebraHom_avg (hd : (finrank ℂ V : ℂ) ≠ 0) (a : ℂ[G]) :
    ρ.asAlgebraHom (∑ y : G, MonoidAlgebra.of ℂ G y * a * MonoidAlgebra.of ℂ G y⁻¹) =
      ((Fintype.card G : ℂ) * LinearMap.trace ℂ V (ρ.asAlgebraHom a) / finrank ℂ V) •
        LinearMap.id := by
  obtain ⟨c, h1, h2⟩ := asAlgebraHom_central ρ _ (avg_mem_center a)
  have h3 : LinearMap.trace ℂ V (ρ.asAlgebraHom
      (∑ y : G, MonoidAlgebra.of ℂ G y * a * MonoidAlgebra.of ℂ G y⁻¹)) =
      Fintype.card G * LinearMap.trace ℂ V (ρ.asAlgebraHom a) := by
    simp only [map_sum, map_mul, ρ.asAlgebraHom_of, trace_conj_rep, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [h1]
  congr 1
  rw [eq_div_iff hd, ← h2, h3]

/-- `Σ_y ρ(y x⁻¹ y⁻¹) = (|G| χ(x⁻¹)/d)`. -/
theorem sum_conj_rep (hd : (finrank ℂ V : ℂ) ≠ 0) (x : G) :
    ∑ y : G, ρ (y * x⁻¹ * y⁻¹) =
      ((Fintype.card G : ℂ) * ρ.character x⁻¹ / finrank ℂ V) • LinearMap.id := by
  have := asAlgebraHom_avg ρ hd (MonoidAlgebra.of ℂ G x⁻¹)
  simpa only [map_sum, map_mul, ρ.asAlgebraHom_of, ← map_mul, _root_.Representation.character]
    using this

/-- First orthogonality for an irreducible representation. -/
theorem sum_char_mul_char_inv_self :
    ∑ g : G, ρ.character g * ρ.character g⁻¹ = Fintype.card G := by
  classical
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  have h := _root_.Representation.char_orthonormal ρ ρ
  have hself : Nonempty (_root_.Representation.Equiv ρ ρ) := ⟨.refl ρ⟩
  rw [if_pos hself, inv_mul_eq_iff_eq_mul₀ (Invertible.ne_zero (a := (Nat.card G : ℂ)))] at h
  simpa using h

/-- `Σ_x χ(x⁻¹) ρ(x) = (|G| / d)`. -/
theorem sum_char_smul_rep (hd : (finrank ℂ V : ℂ) ≠ 0) :
    ∑ x : G, ρ.character x⁻¹ • ρ x = ((Fintype.card G : ℂ) / finrank ℂ V) • LinearMap.id := by
  classical
  set w : ℂ[G] := ∑ x : G, MonoidAlgebra.single x (ρ.character x⁻¹) with hw
  have hc : w ∈ Subalgebra.center ℂ ℂ[G] := by
    apply mem_center_of_conj_eq
    intro g
    rw [hw, Finset.mul_sum, Finset.sum_mul]
    refine (Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun x => ?_)
    simp only [MulAut.conj_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_inv_rev,
      inv_inv, ρ.char_conj, mul_assoc]
    rw [← mul_assoc g x⁻¹, ρ.char_conj]
  obtain ⟨c, h1, h2⟩ := asAlgebraHom_central ρ w hc
  have h3 : ρ.asAlgebraHom w = ∑ x : G, ρ.character x⁻¹ • ρ x := by
    simp [hw, map_sum, ρ.asAlgebraHom_single]
  have h4 : LinearMap.trace ℂ V (ρ.asAlgebraHom w) = Fintype.card G := by
    rw [h3, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact (Finset.sum_congr rfl fun x _ => by rw [mul_comm]; rfl).trans (sum_char_mul_char_inv_self ρ)
  rw [← h3, h1]
  congr 1
  rw [eq_div_iff hd, ← h2, h4]

/-- `Σ_{x,y} ρ⁅x,y⁆ = (|G|/d)²`. -/
theorem sum_comm_rep (hd : (finrank ℂ V : ℂ) ≠ 0) :
    ∑ p : G × G, ρ ⁅p.1, p.2⁆ = ((Fintype.card G : ℂ) / finrank ℂ V) ^ 2 • LinearMap.id := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x : G, ∑ y : G, ρ ⁅x, y⁆ =
      ((Fintype.card G : ℂ) * ρ.character x⁻¹ / finrank ℂ V) • ρ x := by
    intro x
    have : ∀ y : G, ρ ⁅x, y⁆ = ρ x * ρ (y * x⁻¹ * y⁻¹) := fun y => by
      rw [← map_mul, commutatorElement_def]; congr 1; group
    simp only [this, ← Finset.mul_sum, sum_conj_rep ρ hd, mul_smul_comm, mul_one]
    rfl
  simp only [h1]
  have : ∀ x : G, ((Fintype.card G : ℂ) * ρ.character x⁻¹ / finrank ℂ V) • ρ x =
      ((Fintype.card G : ℂ) / finrank ℂ V) • (ρ.character x⁻¹ • ρ x) := fun x => by
    rw [smul_smul]; congr 1; ring
  simp only [this]
  rw [← Finset.smul_sum, sum_char_smul_rep ρ hd, smul_smul, sq]

/-- `Σ_p ρ(commProd p) = (|G|/d)^(2D)`. -/
theorem sum_commProd_rep (hd : (finrank ℂ V : ℂ) ≠ 0) (D : ℕ) :
    ∑ p : Fin D → G × G, ρ (commProd p) =
      ((Fintype.card G : ℂ) / finrank ℂ V) ^ (2 * D) • LinearMap.id := by
  induction D with
  | zero => simp [commProd, prodFin]; rfl
  | succ D ih =>
    have key : ∀ (a : G × G) (q : Fin D → G × G),
        commProd (Fin.cons a q : Fin (D + 1) → G × G) = ⁅a.1, a.2⁆ * commProd q := by
      intro a q
      unfold commProd prodFin
      rw [List.ofFn_succ, List.prod_cons]
      simp
    rw [← (Fin.consEquiv fun _ : Fin (D + 1) => G × G).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, key, map_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_comm_rep ρ hd, ih, smul_mul_smul_comm, ← pow_add]
    rw [show 2 + 2 * D = 2 * (D + 1) by ring]
    rfl

end Rep

end NikolovSegal.KeyThm.T1
