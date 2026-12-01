module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Collision

/-!
# T1: `D`-fold commutator products and their collisions

Generalises `Collision.lean` from one commutator to products of `D` commutators:
`commProd p = ∏ᵢ ⁅pᵢ.1, pᵢ.2⁆` and `prodCommCollisions G D = #{(p, q) : commProd p = commProd q}`
(`= |G|^(4D-1) · Σ_χ χ(1)^(2-4D)`, see `Character.lean`).  Used for the *bounded* version of the
inner case (`InnerBdd.lean`), which needs only `ζ_S(4D-2) ≤ C` instead of Liebeck–Shalev's
`ζ_S(2) → 1`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Collision`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), Lemma 4.13, Prop. 4.15 (iterated form; our adaptation).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-- `∏ᵢ ⁅pᵢ.1, pᵢ.2⁆` (ordered product). -/
def commProd {D : ℕ} (p : Fin D → G × G) : G :=
  prodFin fun i => ⁅(p i).1, (p i).2⁆

/-- The number of pairs `(p, q)` of `D`-tuples with `commProd p = commProd q`. -/
noncomputable def prodCommCollisions (G : Type u) [Group G] (D : ℕ) : ℕ :=
  Nat.card {q : (Fin D → G × G) × (Fin D → G × G) // commProd q.1 = commProd q.2}

/-- **Cauchy–Schwarz** for an arbitrary map `f`: `|W|² ≤ |f '' W| · #{(x, y) : f x = f y}`. -/
theorem card_sq_le_card_image_mul {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) (W : Set X) :
    (Nat.card W : ℝ) ^ 2 ≤
      Nat.card (f '' W) * (Nat.card {q : X × X // f q.1 = f q.2} : ℝ) := by
  classical
  haveI := Fintype.ofFinite X
  haveI := Fintype.ofFinite Y
  set I : Finset Y := W.toFinset.image f with hI
  have himg : f '' W = (I : Set Y) := by ext g; simp [hI]
  have hW : Nat.card W = ∑ g ∈ I, (W.toFinset.filter (fun p => f p = g)).card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
  have hI' : Nat.card (f '' W) = I.card := by
    rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcol : Nat.card {q : X × X // f q.1 = f q.2} =
      ∑ y : Y, (Finset.univ.filter (fun p : X => f p = y)).card ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun q : X × X => f q.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm ▸ h2 ▸ rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  have hle : ∑ g ∈ I, (W.toFinset.filter (fun p => f p = g)).card ^ 2 ≤
      Nat.card {q : X × X // f q.1 = f q.2} := by
    rw [hcol]
    calc _ ≤ ∑ g ∈ I, (Finset.univ.filter (fun p : X => f p = g)).card ^ 2 :=
          Finset.sum_le_sum fun g _ => Nat.pow_le_pow_left
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))) 2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ))
    (fun g => ((W.toFinset.filter (fun p => f p = g)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hI', hW]
  push_cast
  have hle' : ∑ g ∈ I, ((W.toFinset.filter (fun p => f p = g)).card : ℝ) ^ 2
      ≤ (Nat.card {q : X × X // f q.1 = f q.2} : ℝ) := by exact_mod_cast hle
  calc _ ≤ _ := hcs
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (Nat.cast_nonneg _)

/-- **Cauchy–Schwarz** for `commProd`: `|W|² ≤ |commProd '' W| · prodCommCollisions G D`. -/
theorem card_sq_le_card_commProdImage_mul [Finite G] {D : ℕ} (W : Set (Fin D → G × G)) :
    (Nat.card W : ℝ) ^ 2 ≤ Nat.card (commProd '' W) * (prodCommCollisions G D : ℝ) :=
  card_sq_le_card_image_mul commProd W

private lemma prodFin_zero_aux (f : Fin 0 → G) : prodFin f = 1 := by simp [prodFin]

private lemma prodFin_succ_aux {n : ℕ} (f : Fin (n + 1) → G) :
    prodFin f = f 0 * prodFin (fun i : Fin n => f i.succ) := by
  unfold prodFin
  rw [List.ofFn_succ, List.prod_cons]

private lemma map_prodFin_aux {H : Type*} [Group H] (f : G →* H) {n : ℕ} (g : Fin n → G) :
    f (prodFin g) = prodFin (fun i => f (g i)) := by
  simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Conjugating `commProd` conjugates every entry. -/
lemma conj_commProd {D : ℕ} (c : G) (p : Fin D → G × G) :
    c * commProd p * c⁻¹ =
      commProd (fun i => (c * (p i).1 * c⁻¹, c * (p i).2 * c⁻¹)) := by
  have := map_prodFin_aux (MulAut.conj c).toMonoidHom (fun i => ⁅(p i).1, (p i).2⁆)
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at this
  unfold commProd
  rw [this]
  congr 1; ext i
  simp only [commutatorElement_def]; group

/-- Coordinatewise conjugation by `c` as an equivalence of `(Fin D → G × G)`. -/
def conjTupleEquiv (D : ℕ) (c : G) : (Fin D → G × G) ≃ (Fin D → G × G) :=
  Equiv.piCongrRight fun _ =>
    Equiv.prodCongr (MulAut.conj c).toEquiv (MulAut.conj c).toEquiv

/-- Splitting off the first coordinate of a tuple. -/
def pairConsEquiv (D : ℕ) : (G × G) × (Fin D → G × G) ≃ (Fin (D + 1) → G × G) where
  toFun p := Fin.cons p.1 p.2
  invFun q := (q 0, Fin.tail q)
  left_inv p := by simp
  right_inv q := by simp

/-- **`D`-fold NS12 Lemma 4.13**: for inner `αᵢ = conj aᵢ`, `βᵢ = conj bᵢ` there are a bijection
`e` of `(G × G)^D` and `t ∈ G` with `T_{α,β}(p) = commProd (e p) · t`. (Use
`c ⁅u, v⁆ = ⁅c u c⁻¹, c v c⁻¹⁆ c` to move the translates of `twistComm_conj_eq` to the right.) -/
theorem twistProd_conj_eq : ∀ {D : ℕ} (a b : Fin D → G),
    ∃ (e : (Fin D → G × G) ≃ (Fin D → G × G)) (t : G), ∀ p,
      twistProd (fun i => MulAut.conj (a i)) (fun i => MulAut.conj (b i)) p =
        commProd (e p) * t
  | 0, a, b => ⟨Equiv.refl _, 1, fun p => by simp [twistProd, commProd, prodFin_zero_aux]⟩
  | D + 1, a, b => by
    obtain ⟨e0, t0, h0⟩ := twistComm_conj_eq (a 0) (b 0)
    obtain ⟨e', t', h'⟩ := twistProd_conj_eq (fun i : Fin D => a i.succ) (fun i => b i.succ)
    refine ⟨(pairConsEquiv D).symm.trans
      ((e0.prodCongr (e'.trans (conjTupleEquiv D t0))).trans (pairConsEquiv D)),
      t0 * t', fun p => ?_⟩
    have hp : ∀ q : Fin (D + 1) → G × G,
        ((pairConsEquiv D).symm.trans
          ((e0.prodCongr (e'.trans (conjTupleEquiv D t0))).trans (pairConsEquiv D))) q =
          Fin.cons (e0 (q 0)) (conjTupleEquiv D t0 (e' (Fin.tail q))) := fun q => rfl
    rw [hp]
    unfold twistProd commProd
    rw [prodFin_succ_aux, prodFin_succ_aux]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : prodFin (fun i : Fin D => twistComm (MulAut.conj (a i.succ))
        (MulAut.conj (b i.succ)) (p i.succ).1 (p i.succ).2) =
        commProd (e' (Fin.tail p)) * t' := h' _
    have h4 : prodFin (fun i : Fin D => ⁅(conjTupleEquiv D t0 (e' (Fin.tail p)) i).1,
        (conjTupleEquiv D t0 (e' (Fin.tail p)) i).2⁆) =
        t0 * commProd (e' (Fin.tail p)) * t0⁻¹ := (conj_commProd _ _).symm
    rw [h0 (p 0), h1, h4]
    group

/-- Fibres of the coordinatewise projection to `G ⧸ Z` have size at most `|Z|^(2D)`. -/
lemma card_fiber_le [Finite G] (Z : Subgroup G) [Z.Normal] {D : ℕ} (a : Fin D → (G ⧸ Z) × (G ⧸ Z)) :
    Nat.card {p : Fin D → G × G // (fun i => (((p i).1 : G ⧸ Z), ((p i).2 : G ⧸ Z))) = a} ≤
      Nat.card Z ^ (2 * D) := by
  classical
  by_cases hne : Nonempty {p : Fin D → G × G //
      (fun i => (((p i).1 : G ⧸ Z), ((p i).2 : G ⧸ Z))) = a}
  · obtain ⟨⟨p0, hp0⟩⟩ := hne
    have key : ∀ (p : {p : Fin D → G × G //
        (fun i => (((p i).1 : G ⧸ Z), ((p i).2 : G ⧸ Z))) = a}) (i : Fin D),
        (p0 i).1⁻¹ * (p.1 i).1 ∈ Z ∧ (p0 i).2⁻¹ * (p.1 i).2 ∈ Z := fun p i => by
      have := congrFun (p.2.trans hp0.symm) i
      exact ⟨QuotientGroup.eq.mp (congrArg Prod.fst this).symm,
        QuotientGroup.eq.mp (congrArg Prod.snd this).symm⟩
    have hinj : Function.Injective (fun (p : {p : Fin D → G × G //
        (fun i => (((p i).1 : G ⧸ Z), ((p i).2 : G ⧸ Z))) = a}) (i : Fin D) =>
        ((⟨_, (key p i).1⟩ : Z), (⟨_, (key p i).2⟩ : Z))) := by
      intro p q h
      refine Subtype.ext (funext fun i => Prod.ext ?_ ?_)
      · have := congrArg (fun f => ((f i).1 : G)) h
        simpa using this
      · have := congrArg (fun f => ((f i).2 : G)) h
        simpa using this
    have := Nat.card_le_card_of_injective _ hinj
    refine this.trans (le_of_eq ?_)
    rw [Nat.card_pi, Nat.card_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← sq, ← pow_mul, mul_comm]
  · rw [not_nonempty_iff] at hne
    simp [Nat.card_of_isEmpty]

/-- Coordinatewise projection of a tuple of pairs to a quotient. -/
def projTuple (Z : Subgroup G) [Z.Normal] (D : ℕ) (p : Fin D → G × G) :
    Fin D → (G ⧸ Z) × (G ⧸ Z) :=
  fun i => (((p i).1 : G ⧸ Z), ((p i).2 : G ⧸ Z))

/-- `commProd` commutes with group homomorphisms. -/
lemma commProd_map {H : Type*} [Group H] (f : G →* H) {D : ℕ} (p : Fin D → G × G) :
    commProd (fun i => (f (p i).1, f (p i).2)) = f (commProd p) := by
  unfold commProd
  rw [map_prodFin_aux]
  congr 1; ext i
  simp [commutatorElement_def]

/-- A collision in `G` projects to a collision in `G ⧸ Z`, and the fibres of the projection have
size `≤ |Z|^(4D)`: `C_D(G) ≤ |Z|^(4D) · C_D(G ⧸ Z)`. -/
lemma prodCommCollisions_le_quot [Finite G] (Z : Subgroup G) [Z.Normal] (D : ℕ) :
    prodCommCollisions G D ≤ Nat.card Z ^ (4 * D) * prodCommCollisions (G ⧸ Z) D := by
  classical
  haveI := Fintype.ofFinite G
  haveI := Fintype.ofFinite (G ⧸ Z)
  let S : Finset ((Fin D → G × G) × (Fin D → G × G)) :=
    Finset.univ.filter fun q => commProd q.1 = commProd q.2
  let T : Finset ((Fin D → (G ⧸ Z) × (G ⧸ Z)) × (Fin D → (G ⧸ Z) × (G ⧸ Z))) :=
    Finset.univ.filter fun q => commProd q.1 = commProd q.2
  have hS : prodCommCollisions G D = S.card := by
    unfold prodCommCollisions
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hT : prodCommCollisions (G ⧸ Z) D = T.card := by
    unfold prodCommCollisions
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let F : (Fin D → G × G) × (Fin D → G × G) →
      (Fin D → (G ⧸ Z) × (G ⧸ Z)) × (Fin D → (G ⧸ Z) × (G ⧸ Z)) :=
    fun q => (projTuple Z D q.1, projTuple Z D q.2)
  have hcomm : ∀ p : Fin D → G × G, commProd (projTuple Z D p) =
      ((commProd p : G) : G ⧸ Z) := fun p => commProd_map (QuotientGroup.mk' Z) p
  have hmaps : ∀ q ∈ S, F q ∈ T := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and, hcomm, hq]
  have hfib : ∀ a : Fin D → (G ⧸ Z) × (G ⧸ Z),
      (Finset.univ.filter fun p : Fin D → G × G => projTuple Z D p = a).card ≤
        Nat.card Z ^ (2 * D) := by
    intro a
    refine le_trans (le_of_eq ?_) (card_fiber_le Z a)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps
    (Nat.card Z ^ (2 * D) * Nat.card Z ^ (2 * D))
    (fun b _ => by
      calc (S.filter fun q => F q = b).card
          ≤ ((Finset.univ.filter fun p : Fin D → G × G => projTuple Z D p = b.1) ×ˢ
              (Finset.univ.filter fun p : Fin D → G × G => projTuple Z D p = b.2)).card := by
            refine Finset.card_le_card fun q hq => ?_
            simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at hq
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hq.2]
            exact ⟨rfl, rfl⟩
        _ ≤ _ := by
            rw [Finset.card_product]
            exact Nat.mul_le_mul (hfib _) (hfib _))
  rw [hS, hT]
  calc S.card ≤ _ := h
    _ = Nat.card Z ^ (4 * D) * T.card := by
        rw [← pow_add]; ring_nf

/-- **Central quotients** lose at most a factor `|Z|`: for a central subgroup `Z`,
`C_D(G) / |G|^(4D-1) ≤ |Z| · C_D(G/Z) / |G/Z|^(4D-1)` (a commutator only depends on the classes
mod `Z`; a collision in `G` maps to one in `G/Z`, with fibres of size `|Z|^(4D)`). -/
theorem prodCommCollisions_le_of_le_center [Finite G] (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    [Z.Normal] (D : ℕ) :
    (prodCommCollisions G D : ℝ) * (Nat.card (G ⧸ Z) : ℝ) ^ (4 * D - 1) ≤
      Nat.card Z * (prodCommCollisions (G ⧸ Z) D : ℝ) * (Nat.card G : ℝ) ^ (4 * D - 1) := by
  have hz : 0 < Nat.card Z := Nat.card_pos
  have hpow : Nat.card Z ^ (4 * D) ≤ Nat.card Z * Nat.card Z ^ (4 * D - 1) := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simpa using Nat.succ_le_of_lt hz
    · rw [← pow_succ']; exact Nat.pow_le_pow_right hz (by omega)
  have hcard : Nat.card G = Nat.card (G ⧸ Z) * Nat.card Z :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup Z
  have key : prodCommCollisions G D * Nat.card (G ⧸ Z) ^ (4 * D - 1) ≤
      Nat.card Z * prodCommCollisions (G ⧸ Z) D * Nat.card G ^ (4 * D - 1) := by
    rw [hcard, mul_pow]
    calc _ ≤ (Nat.card Z ^ (4 * D) * prodCommCollisions (G ⧸ Z) D) *
          Nat.card (G ⧸ Z) ^ (4 * D - 1) :=
          Nat.mul_le_mul_right _ (prodCommCollisions_le_quot Z D)
      _ ≤ (Nat.card Z * Nat.card Z ^ (4 * D - 1) * prodCommCollisions (G ⧸ Z) D) *
          Nat.card (G ⧸ Z) ^ (4 * D - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpow)
      _ = _ := by ring
  exact_mod_cast key

end NikolovSegal.KeyThm.T1
