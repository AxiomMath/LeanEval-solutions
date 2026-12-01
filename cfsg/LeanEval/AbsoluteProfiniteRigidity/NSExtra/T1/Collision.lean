module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs

/-!
# T1: commutator images of dense sets (NS12 Lemma 4.13, Prop. 4.15, combinatorial form)

`commCollisions G = #{(x, y, u, v) : [x, y] = [u, v]}` (`= |G|³ ζ_G(2)` by character theory,
not needed here).  Cauchy–Schwarz on the fibres of the commutator map gives
`|W|² ≤ |[W]| · commCollisions G`, which replaces Garion–Shalev's Prop. 4.15 (we only need
`λ = 3/4`, see `Inner.lean`).

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Collision`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Lemma 4.13 and Prop. 4.15 (Garion–Shalev, *Commutator maps, measure preservation, and T-systems*, Trans. AMS 361 (2009), Prop. 4.15).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-- The number of quadruples `(x, y, u, v)` with `⁅x, y⁆ = ⁅u, v⁆`. -/
noncomputable def commCollisions (G : Type u) [Group G] : ℕ :=
  Nat.card {q : (G × G) × (G × G) // ⁅q.1.1, q.1.2⁆ = ⁅q.2.1, q.2.2⁆}

/-- The commutator map on `G × G`. -/
private def commMap (G : Type u) [Group G] (p : G × G) : G := ⁅p.1, p.2⁆

/-- `commCollisions G` is the sum of the squared fibre sizes of the commutator map. -/
private lemma commCollisions_eq [Fintype G] [DecidableEq G] :
    commCollisions G =
      ∑ g : G, (Finset.univ.filter (fun p : G × G => commMap G p = g)).card ^ 2 := by
  let e : {q : (G × G) × (G × G) // ⁅q.1.1, q.1.2⁆ = ⁅q.2.1, q.2.2⁆} ≃
      Σ g : G, {p : G × G // commMap G p = g} × {p : G × G // commMap G p = g} :=
    { toFun := fun q => ⟨commMap G q.1.1, ⟨q.1.1, rfl⟩, ⟨q.1.2, q.2.symm⟩⟩
      invFun := fun r => ⟨(r.2.1.1, r.2.2.1), r.2.1.2.trans r.2.2.2.symm⟩
      left_inv := fun q => rfl
      right_inv := by
        rintro ⟨g, ⟨p, rfl⟩, ⟨q, hq⟩⟩
        rfl }
  unfold commCollisions
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.card_prod, sq, Fintype.card_subtype]

/-- **Cauchy–Schwarz for the commutator map**: `|W|² ≤ |{⁅x, y⁆ : (x, y) ∈ W}| · commCollisions G`. -/
theorem card_sq_le_card_commImage_mul [Finite G] (W : Set (G × G)) :
    (Nat.card W : ℝ) ^ 2 ≤
      Nat.card ((fun p : G × G => ⁅p.1, p.2⁆) '' W) * (commCollisions G : ℝ) := by
  classical
  haveI := Fintype.ofFinite G
  set I : Finset G := (W.toFinset).image (commMap G) with hI
  have himg : ((fun p : G × G => ⁅p.1, p.2⁆) '' W) = (I : Set G) := by
    ext g; simp [hI, commMap]
  have hW : Nat.card W = ∑ g ∈ I, (W.toFinset.filter (fun p => commMap G p = g)).card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
  have hI' : Nat.card ((fun p : G × G => ⁅p.1, p.2⁆) '' W) = I.card := by
    rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hle : ∑ g ∈ I, (W.toFinset.filter (fun p => commMap G p = g)).card ^ 2 ≤ commCollisions G := by
    rw [commCollisions_eq]
    calc _ ≤ ∑ g ∈ I, (Finset.univ.filter (fun p : G × G => commMap G p = g)).card ^ 2 :=
          Finset.sum_le_sum fun g _ => Nat.pow_le_pow_left
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ))
    (fun g => ((W.toFinset.filter (fun p => commMap G p = g)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hI', hW]
  push_cast
  have hle' : ∑ g ∈ I, ((W.toFinset.filter (fun p => commMap G p = g)).card : ℝ) ^ 2
      ≤ (commCollisions G : ℝ) := by exact_mod_cast hle
  calc _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg _)


/-- **NS12 Lemma 4.13** (inner twisted commutators are translated commutators): for inner
`α = conj a`, `β = conj b` there are a bijection `e` of `S × S` and `t ∈ S` with
`T_{α,β}(x, y) = ⁅e(x, y)⁆ · t`. -/
theorem twistComm_conj_eq (a b : G) : ∃ (e : G × G ≃ G × G) (t : G), ∀ p : G × G,
    twistComm (MulAut.conj a) (MulAut.conj b) p.1 p.2 = ⁅(e p).1, (e p).2⁆ * t := by
  refine ⟨⟨fun p => (p.1⁻¹ * (a⁻¹ * b * a)⁻¹, (a⁻¹ * b * a) * p.2⁻¹ * a * (a⁻¹ * b * a)⁻¹),
    fun p => ((a⁻¹ * b * a)⁻¹ * p.1⁻¹, a * (a⁻¹ * b * a)⁻¹ * p.2⁻¹ * (a⁻¹ * b * a)),
    fun p => ?_, fun p => ?_⟩, (a⁻¹ * b * a) * b⁻¹, fun p => ?_⟩
  · refine Prod.ext ?_ ?_ <;> dsimp only <;> group
  · refine Prod.ext ?_ ?_ <;> dsimp only <;> group
  · simp only [twistComm, commutatorElement_def, MulAut.conj_apply, Equiv.coe_fn_mk]
    group

end NikolovSegal.KeyThm.T1
