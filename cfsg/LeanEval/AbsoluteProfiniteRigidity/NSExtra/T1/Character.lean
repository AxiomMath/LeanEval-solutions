module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.CollisionProd
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Character.Fourier
public import TauCeti.RepresentationTheory.CharacterTable.Table

/-!
# T1: commutator collisions via characters (Frobenius)

With `d_i = TauCeti.characterDegree ℂ i` the degrees of the irreducible complex characters
(indexed by `Fin (Nat.card (ConjClasses G))`, TauCeti's `CharacterTable/Table.lean`):
* `N_D(g) := #{p : commProd p = g} = |G|^(2D-1) Σ_χ χ(g)/χ(1)^(2D-1)` (`D = 1`: Frobenius;
  general `D`: `N_D` is the `D`-fold convolution of `N_1`, and `χ * ψ = δ_{χψ} |G| χ/χ(1)`);
* hence `prodCommCollisions G D = Σ_g N_D(g)² = |G|^(4D-1) Σ_χ χ(1)^(2-4D)` (orthogonality;
  `N_D(g⁻¹) = N_D(g)`).
* For perfect `m`-quasirandom `G` the trivial character is the only one of degree `< m`, giving
  `prodCommCollisions G D ≤ |G|^(4D-1) (1 + k(G)/m^(4D-2))`.
TauCeti has the Frobenius formula for product-one triples (`CharacterTable/ProductOne.lean`),
orthogonality (`Table.lean`, `Completeness.lean`) and `sum_characterDegree_sq_eq_card`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `Character`.

Reference: Frobenius' formula, Isaacs, *Character theory of finite groups*, Problem 3.9; Liebeck–Shalev, *Fuchsian groups, finite simple groups and representation varieties*, Invent. Math. 159 (2005), §2; Nikolov–Segal (arXiv:1102.3037) §4.1.3.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

variable {G : Type u} [Group G]

/-- Collisions are the sum of the squares of the fibre sizes. -/
theorem prodCommCollisions_eq_sum_sq [Fintype G] (D : ℕ) :
    prodCommCollisions G D = ∑ g : G, commCount G D g ^ 2 := by
  classical
  unfold prodCommCollisions
  let e : {q : (Fin D → G × G) × (Fin D → G × G) // commProd q.1 = commProd q.2} ≃
      Σ g : G, {p : Fin D → G × G // commProd p = g} × {p : Fin D → G × G // commProd p = g} :=
    { toFun := fun q => ⟨commProd q.1.1, ⟨q.1.1, rfl⟩, ⟨q.1.2, q.2.symm⟩⟩
      invFun := fun x => ⟨(x.2.1.1, x.2.2.1), x.2.1.2.trans x.2.2.2.symm⟩
      left_inv := fun q => rfl
      right_inv := fun x => by
        obtain ⟨g, ⟨a, ha⟩, ⟨b, hb⟩⟩ := x
        subst ha
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.card_prod, sq]
  rfl

open TauCeti in
/-- Row orthogonality in the form `Σ_g χ_i(g) χ_j(g⁻¹) = |G| δ_ij`. -/
theorem sum_irreducibleCharacter_mul_inv [Fintype G] (i j : Fin (Nat.card (ConjClasses G))) :
    ∑ g : G, irreducibleCharacter ℂ i g * irreducibleCharacter ℂ j g⁻¹ =
      if i = j then (Fintype.card G : ℂ) else 0 := by
  have h := card_inv_mul_sum_characterTable_mul_characterTable_inv (k := ℂ) (G := G) i j
  simp only [characterTable_apply] at h
  have hc : (Nat.card G : ℂ) ≠ 0 := by simp
  rw [inv_mul_eq_iff_eq_mul₀ hc] at h
  rw [h, Nat.card_eq_fintype_card]
  split_ifs <;> simp

open TauCeti in
/-- The coefficient of `χ_i` in `commCount`. -/
noncomputable def commCoeff (G : Type u) [Group G] [Finite G] (D : ℕ)
    (i : Fin (Nat.card (ConjClasses G))) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ((characterDegree ℂ i : ℂ) *
    ((Nat.card G : ℂ) / characterDegree ℂ i) ^ (2 * D))

open TauCeti in
/-- Parseval for `commCount`: `Σ_g N_D(g)² = |G| Σ_i (coefficient i)²`, where the coefficients are those of the Fourier expansion of `N_D` in the irreducible characters. -/
theorem sum_commCount_sq_eq [Fintype G] (D : ℕ) :
    ((∑ g : G, commCount G D g ^ 2 : ℕ) : ℂ) =
      (Fintype.card G : ℂ) * ∑ i, (commCoeff G D i) ^ 2 := by
  have hcount : ∀ g, (commCount G D g : ℂ) = ∑ i, commCoeff G D i * irreducibleCharacter ℂ i g := by
    intro g
    rw [commCount_eq_sum_character D g]
    simp [commCoeff, Nat.card_eq_fintype_card]
  have hcr : ∀ i, starRingEnd ℂ (commCoeff G D i) = commCoeff G D i := by
    intro i
    simp [commCoeff, map_mul, map_pow, map_div₀, map_inv₀]
  have hcount' : ∀ g, (commCount G D g : ℂ) =
      ∑ j, commCoeff G D j * irreducibleCharacter ℂ j g⁻¹ := by
    intro g
    have := congrArg (starRingEnd ℂ) (hcount g)
    simpa [map_sum, map_mul, hcr, conj_irreducibleCharacter] using this
  push_cast
  calc ∑ g : G, (commCount G D g : ℂ) ^ 2
      = ∑ g : G, (∑ i, commCoeff G D i * irreducibleCharacter ℂ i g) *
          ∑ j, commCoeff G D j * irreducibleCharacter ℂ j g⁻¹ := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [sq]
        nth_rewrite 1 [hcount g]
        rw [← hcount' g]
    _ = ∑ g : G, ∑ i, ∑ j, (commCoeff G D i * irreducibleCharacter ℂ i g) *
          (commCoeff G D j * irreducibleCharacter ℂ j g⁻¹) := by
        simp only [Finset.sum_mul_sum]
    _ = ∑ i, ∑ g : G, ∑ j, (commCoeff G D i * irreducibleCharacter ℂ i g) *
          (commCoeff G D j * irreducibleCharacter ℂ j g⁻¹) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ g : G, (commCoeff G D i * irreducibleCharacter ℂ i g) *
          (commCoeff G D j * irreducibleCharacter ℂ j g⁻¹) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, commCoeff G D i * commCoeff G D j *
          ∑ g : G, irreducibleCharacter ℂ i g * irreducibleCharacter ℂ j g⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
    _ = _ := by
        simp only [sum_irreducibleCharacter_mul_inv, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

/-- **Frobenius' formula for commutator collisions.** -/
theorem prodCommCollisions_eq_sum_characterDegree [Finite G] {D : ℕ} (hD : 1 ≤ D) :
    (prodCommCollisions G D : ℝ) = (Nat.card G : ℝ) ^ (4 * D - 1) *
      ∑ i, ((TauCeti.characterDegree ℂ (G := G) i : ℝ) ^ (4 * D - 2))⁻¹ := by
  classical
  haveI := Fintype.ofFinite G
  have h1 : (prodCommCollisions G D : ℂ) = Fintype.card G * ∑ i, (commCoeff G D i) ^ 2 := by
    rw [prodCommCollisions_eq_sum_sq, sum_commCount_sq_eq D]
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  have e1 : 4 * (E + 1) - 1 = 4 * E + 3 := by omega
  have e2 : 4 * (E + 1) - 2 = 4 * E + 2 := by omega
  rw [e1, e2]
  apply Complex.ofReal_injective
  push_cast
  rw [h1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : (TauCeti.characterDegree ℂ (G := G) i : ℂ) ≠ 0 := by
    simpa using (TauCeti.characterDegree_pos ℂ i).ne'
  have hG : (Fintype.card G : ℂ) ≠ 0 := by simp
  unfold commCoeff
  push_cast
  have hc : (Nat.card G : ℂ) = Fintype.card G := by simp [Nat.card_eq_fintype_card]
  rw [hc]
  generalize (Fintype.card G : ℂ) = n at *
  generalize (TauCeti.characterDegree ℂ (G := G) i : ℂ) = d at *
  have ha : d ^ (2 * (E + 1)) = d ^ (2 * E + 1) * d := by ring
  have hb : n ^ (2 * (E + 1)) = n ^ (2 * E + 1) * n := by ring
  have hc2 : d ^ (4 * E + 2) = (d ^ (2 * E + 1)) ^ 2 := by ring
  have hd2 : n ^ (4 * E + 3) = (n ^ (2 * E + 1)) ^ 2 * n := by ring
  rw [div_pow, ha, hb, hc2, hd2]
  have : d ^ (2 * E + 1) ≠ 0 := pow_ne_zero _ hd
  generalize d ^ (2 * E + 1) = a at *
  generalize n ^ (2 * E + 1) = b at *
  field_simp

/-- In an `m`-quasirandom group every irreducible character of degree `< m` is trivial. -/
theorem characterDegree_eq_one_of_isQuasirandom [Finite G] {m : ℕ} (hq : IsQuasirandom G m)
    (i : Fin (Nat.card (ConjClasses G))) (hi : TauCeti.characterDegree ℂ (G := G) i < m) :
    ∀ g, TauCeti.irreducibleCharacter ℂ (G := G) i g = 1 := by
  classical
  haveI := Fintype.ofFinite G
  set d := TauCeti.characterDegree ℂ (G := G) i with hdd
  set ρ := TauCeti.irreducibleRepresentation ℂ (G := G) i with hρ
  let f : Module.End ℂ (Fin d → ℂ) →* Matrix (Fin d) (Fin d) ℂ :=
    (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin d)).toAlgHom.toMonoidHom
  let ρ' : G →* GL (Fin d) ℂ := (Units.map f).comp ρ.toHomUnits
  have h1 : ρ' = 1 := hq d hi ρ'
  have h2 : ∀ g, ρ g = 1 := by
    intro g
    have := congrArg (fun u : GL (Fin d) ℂ => (u : Matrix (Fin d) (Fin d) ℂ)) (DFunLike.congr_fun h1 g)
    simp only [ρ', MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_toHomUnits] at this
    exact (map_eq_one_iff f (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin d)).injective).1 this
  have h3 : ∀ g, TauCeti.irreducibleCharacter ℂ (G := G) i g = d := by
    intro g
    rw [← congrFun (TauCeti.character_irreducibleRepresentation ℂ i) g]
    change LinearMap.trace ℂ _ (ρ g) = (d : ℂ)
    rw [h2 g, LinearMap.trace_one]
    simp [hdd]
  have h4 := sum_irreducibleCharacter_mul_inv (G := G) i i
  simp only [h3, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  have hdpos := TauCeti.characterDegree_pos ℂ (G := G) i
  have h5 : (d : ℂ) * d = 1 := by
    have hG : (Fintype.card G : ℂ) ≠ 0 := by simp
    apply mul_left_cancel₀ hG
    linear_combination h4
  have h6 : d = 1 := by
    have : d * d = 1 := by exact_mod_cast h5
    exact Nat.eq_one_of_mul_eq_one_right this
  intro g
  rw [h3, h6]
  simp

/-- **`ζ_G(4D-2) ≤ 1 + k(G)/m^(4D-2)`** for perfect `m`-quasirandom `G`. -/
theorem prodCommCollisions_le_of_isQuasirandom [Finite G] (hG : commutator G = ⊤) {m : ℕ}
    (hm : 1 ≤ m) (hq : IsQuasirandom G m) {D : ℕ} (hD : 1 ≤ D) :
    (prodCommCollisions G D : ℝ) ≤ (Nat.card G : ℝ) ^ (4 * D - 1) *
      (1 + (Nat.card (ConjClasses G) : ℝ) / (m : ℝ) ^ (4 * D - 2)) := by
  classical
  rw [prodCommCollisions_eq_sum_characterDegree hD]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set e := 4 * D - 2 with he
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one (k := ℂ) (G := G)
  have hdeg₀ : TauCeti.characterDegree ℂ (G := G) i₀ = 1 := by
    have := TauCeti.irreducibleCharacter_one (k := ℂ) (G := G) i₀
    rw [hi₀] at this
    have h : ((TauCeti.characterDegree ℂ (G := G) i₀ : ℕ) : ℂ) = 1 := by simpa using this.symm
    exact_mod_cast h
  have hge : ∀ i, i ≠ i₀ → m ≤ TauCeti.characterDegree ℂ (G := G) i := by
    intro i hne
    by_contra hlt
    exact hne (TauCeti.irreducibleCharacter_injective ℂ
      ((funext (characterDegree_eq_one_of_isQuasirandom hq i (not_le.1 hlt))).trans hi₀.symm))
  have hm0 : (0 : ℝ) < (m : ℝ) ^ e := by positivity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hdeg₀]
  have hsum : ∑ i ∈ Finset.univ.erase i₀, ((TauCeti.characterDegree ℂ (G := G) i : ℝ) ^ e)⁻¹ ≤
      (Finset.univ.erase i₀).card • ((m : ℝ) ^ e)⁻¹ := by
    apply Finset.sum_le_card_nsmul
    intro i hi
    have := hge i (Finset.ne_of_mem_erase hi)
    exact inv_anti₀ hm0 (pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) e)
  have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ Nat.card (ConjClasses G) := by
    have : (Finset.univ.erase i₀).card ≤ Nat.card (ConjClasses G) := by
      calc _ ≤ (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
        _ = _ := by simp
    exact_mod_cast this
  have h1 : (((1 : ℕ) : ℝ) ^ e)⁻¹ = 1 := by simp
  rw [h1]
  refine add_le_add_right ?_ 1
  calc _ ≤ _ := hsum
    _ = ((Finset.univ.erase i₀).card : ℝ) * ((m : ℝ) ^ e)⁻¹ := nsmul_eq_mul _ _
    _ ≤ (Nat.card (ConjClasses G) : ℝ) * ((m : ℝ) ^ e)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (inv_nonneg.2 hm0.le)
    _ = _ := by rw [div_eq_mul_inv]

end NikolovSegal.KeyThm.T1
