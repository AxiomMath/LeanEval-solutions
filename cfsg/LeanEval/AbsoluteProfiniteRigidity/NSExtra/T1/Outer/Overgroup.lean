module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.CollisionProd
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs

/-!
# T1 (outer route): robustness of `Γ ≤ Aut(S)` from collisions of `Γ`

For `Γ ≤ Aut(S)` containing `Inn(S)`, the map `c : S → Γ`, `x ↦ conj x`, intertwines the twisted
commutators `T_{α,β}` of `S` with the twisted commutators of `Γ` for the *inner* automorphisms
`conj α`, `conj β` of `Γ`; the latter are translated commutator products
(`twistProd_conj_eq`).  Cauchy–Schwarz then bounds `|T_{α,β}(W)|` from below by the commutator
collisions `prodCommCollisions Γ D`.

Blueprint node: `Outer/Overgroup` (done) of the "Outer route for Lie type" in `BLUEPRINT.md`.
Main result: lower bound for twisted commutator products of `S` in terms of the commutator
collisions of an overgroup `Γ ≤ Aut(S)`.
Reference: Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

section fibre

variable {G H : Type*} [Group G] [Group H]

/-- Coordinatewise application of `f` to a tuple of pairs. -/
def mapTuple (f : G →* H) (D : ℕ) (p : Fin D → G × G) : Fin D → H × H :=
  fun i => (f (p i).1, f (p i).2)

/-- Each fibre of `mapTuple f D` has at most `|ker f| ^ (2D)` elements. -/
lemma card_mapTuple_fiber_le [Finite G] (f : G →* H) {D : ℕ} (a : Fin D → H × H) :
    Nat.card {p : Fin D → G × G // mapTuple f D p = a} ≤ Nat.card f.ker ^ (2 * D) := by
  classical
  by_cases hne : Nonempty {p : Fin D → G × G // mapTuple f D p = a}
  · obtain ⟨⟨p0, hp0⟩⟩ := hne
    have key : ∀ (p : {p : Fin D → G × G // mapTuple f D p = a}) (i : Fin D),
        f ((p0 i).1⁻¹ * (p.1 i).1) = 1 ∧ f ((p0 i).2⁻¹ * (p.1 i).2) = 1 := fun p i => by
      have := congrFun (p.2.trans hp0.symm) i
      have h1 : f (p.1 i).1 = f (p0 i).1 := congrArg Prod.fst this
      have h2 : f (p.1 i).2 = f (p0 i).2 := congrArg Prod.snd this
      simp [map_mul, map_inv, h1, h2]
    have hinj : Function.Injective (fun (p : {p : Fin D → G × G // mapTuple f D p = a})
        (i : Fin D) => ((⟨_, (key p i).1⟩ : f.ker), (⟨_, (key p i).2⟩ : f.ker))) := by
      intro p q h
      refine Subtype.ext (funext fun i => Prod.ext ?_ ?_)
      · have := congrArg (fun g => ((g i).1 : G)) h
        simpa using this
      · have := congrArg (fun g => ((g i).2 : G)) h
        simpa using this
    have := Nat.card_le_card_of_injective _ hinj
    refine this.trans (le_of_eq ?_)
    rw [Nat.card_pi, Nat.card_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← sq, ← pow_mul, mul_comm]
  · rw [not_nonempty_iff] at hne
    simp [Nat.card_of_isEmpty]

/-- `|W| ≤ |mapTuple f D '' W| · |ker f| ^ (2D)` for any set `W` of tuples. -/
lemma card_le_card_mapTuple_image [Finite G] [Finite H] (f : G →* H) {D : ℕ}
    (W : Set (Fin D → G × G)) :
    Nat.card W ≤ Nat.card (mapTuple f D '' W) * Nat.card f.ker ^ (2 * D) := by
  classical
  haveI := Fintype.ofFinite G
  haveI := Fintype.ofFinite H
  set I : Finset (Fin D → H × H) := W.toFinset.image (mapTuple f D) with hI
  have himg : mapTuple f D '' W = (I : Set _) := by ext g; simp [hI]
  have hI' : Nat.card (mapTuple f D '' W) = I.card := by
    rw [himg, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hI', Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to (s := W.toFinset) (t := I)
    (f := mapTuple f D) (fun p hp => Finset.mem_image_of_mem _ hp) _ fun a _ => ?_
  have hf := card_mapTuple_fiber_le f a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hf
  refine le_trans (Finset.card_le_card ?_) hf
  intro p hp
  have := (Finset.mem_filter.mp hp).2
  simp [this]

end fibre

private lemma map_prodFin' {G H : Type*} [Group G] [Group H] (f : G →* H) {n : ℕ}
    (g : Fin n → G) : f (prodFin g) = prodFin (fun i => f (g i)) := by
  simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]

section overgroup

variable {S : Type u} [Group S] (Γ : Subgroup (MulAut S))

/-- `x ↦ conj x` as a homomorphism `S →* Γ`, for `Γ ⊇ Inn(S)`. -/
def conjHom (hΓ : (MulAut.conj (G := S)).range ≤ Γ) : S →* Γ :=
  (MulAut.conj (G := S)).codRestrict Γ fun x => hΓ ⟨x, rfl⟩

/-- The kernel of the conjugation map `S → Γ` lies in the center of `S`. -/
lemma conjHom_ker_le_center (hΓ : (MulAut.conj (G := S)).range ≤ Γ) :
    (conjHom Γ hΓ).ker ≤ Subgroup.center S := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro g
  have h : MulAut.conj z = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).mp hz)
  have := congrArg (fun φ : MulAut S => φ g) h
  simp only [MulAut.conj_apply] at this
  have h2 : z * g * z⁻¹ = g := this
  calc g * z = (z * g * z⁻¹) * z := by rw [h2]
    _ = z * g := by group

/-- `conjHom` intertwines the twisted commutator of `S` with that of `Γ` for inner automorphisms. -/
lemma twistComm_conjHom (hΓ : (MulAut.conj (G := S)).range ≤ Γ) (α β : MulAut S)
    (hα : α ∈ Γ) (hβ : β ∈ Γ) (x y : S) :
    twistComm (MulAut.conj (⟨α, hα⟩ : Γ)) (MulAut.conj (⟨β, hβ⟩ : Γ))
      (conjHom Γ hΓ x) (conjHom Γ hΓ y) = conjHom Γ hΓ (twistComm α β x y) := by
  have key : ∀ (γ : MulAut S) (z : S), γ * MulAut.conj z * γ⁻¹ = MulAut.conj (γ z) := by
    intro γ z
    ext g
    simp [MulAut.conj_apply]
  apply Subtype.ext
  simp only [twistComm, conjHom, MonoidHom.codRestrict_apply, map_mul, map_inv,
    MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  have := key α x
  have h2 := key β y
  rw [this, h2]

/-- `conjHom` intertwines twisted commutator products of `S` with those of `Γ` for inner automorphisms. -/
lemma twistProd_conjHom (hΓ : (MulAut.conj (G := S)).range ≤ Γ) {D : ℕ} (α β : Fin D → MulAut S)
    (hα : ∀ i, α i ∈ Γ) (hβ : ∀ i, β i ∈ Γ) (p : Fin D → S × S) :
    twistProd (fun i => MulAut.conj (⟨α i, hα i⟩ : Γ)) (fun i => MulAut.conj (⟨β i, hβ i⟩ : Γ))
      (mapTuple (conjHom Γ hΓ) D p) = conjHom Γ hΓ (twistProd α β p) := by
  unfold twistProd
  rw [map_prodFin']
  refine congrArg prodFin (funext fun i => ?_)
  exact twistComm_conjHom Γ hΓ _ _ (hα i) (hβ i) _ _

/-- **Twisted products in `S` versus commutator products in `Γ ≤ Aut(S)`.** -/
theorem card_twistProd_image_ge [Finite S] (hΓ : (MulAut.conj (G := S)).range ≤ Γ) {D : ℕ}
    (α β : Fin D → MulAut S) (hα : ∀ i, α i ∈ Γ) (hβ : ∀ i, β i ∈ Γ)
    (W : Set (Fin D → S × S)) :
    (Nat.card W : ℝ) ^ 2 ≤ (Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) *
      prodCommCollisions Γ D *
      Nat.card ((fun p => prodFin fun i => twistComm (α i) (β i) (p i).1 (p i).2) '' W) := by
  classical
  haveI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S → S))
    (fun f g h => MulEquiv.ext (congrFun h))
  haveI : Finite Γ := inferInstance
  set c := conjHom Γ hΓ
  set a : Fin D → Γ := fun i => ⟨α i, hα i⟩
  set b : Fin D → Γ := fun i => ⟨β i, hβ i⟩
  obtain ⟨e, t, he⟩ := twistProd_conj_eq a b
  obtain ⟨W', hW'⟩ : ∃ W', W' = mapTuple c D '' W := ⟨_, rfl⟩
  have h1 : Nat.card W ≤ Nat.card W' * Nat.card (Subgroup.center S) ^ (2 * D) :=
    hW' ▸ (card_le_card_mapTuple_image c W).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Subgroup.card_le_of_le
        (conjHom_ker_le_center Γ hΓ)) _))
  have h2 := card_sq_le_card_commProdImage_mul (e '' W')
  have h3 : Nat.card W' ≤ Nat.card (e '' W') := by
    rw [Nat.card_image_of_injective e.injective]
  have h2' : (Nat.card W' : ℝ) ^ 2 ≤ Nat.card (commProd '' (e '' W')) * prodCommCollisions Γ D := by
    refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h3) 2) h2
  -- the image under `commProd ∘ e` has the size of the twisted image in `Γ`
  have h4 : Nat.card (commProd '' (e '' W')) ≤
      Nat.card ((fun p => prodFin fun i => twistComm (α i) (β i) (p i).1 (p i).2) '' W) := by
    have e1 : (fun q => commProd (e q) * t) '' W' =
        (fun x => x * t) '' (commProd '' (e '' W')) := by
      simp only [Set.image_image]
    have e2 : (fun q => commProd (e q) * t) '' W' =
        c '' ((fun p => prodFin fun i => twistComm (α i) (β i) (p i).1 (p i).2) '' W) := by
      rw [hW', Set.image_image, Set.image_image]
      refine Set.image_congr fun p _ => ?_
      rw [← he, twistProd_conjHom Γ hΓ α β hα hβ]
      rfl
    have := congrArg (fun A : Set Γ => Nat.card A) (e1.symm.trans e2)
    rw [Nat.card_image_of_injective (mul_left_injective t)] at this
    rw [this]
    exact Nat.card_image_le (Set.toFinite _)
  have hm : (Nat.card W : ℝ) ≤ Nat.card W' * (Nat.card (Subgroup.center S) : ℝ) ^ (2 * D) := by
    exact_mod_cast h1
  calc (Nat.card W : ℝ) ^ 2 ≤ (Nat.card W' * (Nat.card (Subgroup.center S) : ℝ) ^ (2 * D)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
    _ = (Nat.card W' : ℝ) ^ 2 * (Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) := by
        rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ (Nat.card (commProd '' (e '' W')) * prodCommCollisions Γ D) *
          (Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) :=
        mul_le_mul_of_nonneg_right h2' (by positivity)
    _ ≤ _ := by
        have h4' := (Nat.cast_le (α := ℝ)).mpr h4
        have hpos : (0 : ℝ) ≤ prodCommCollisions Γ D * (Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) :=
          by positivity
        have := mul_le_mul_of_nonneg_right h4' hpos
        linarith

/-- **Robustness of `Γ`** from commutator collisions of `Γ` (requires `D ≥ 1`; for `D = 0`
the statement is false as the exponent `4D - 1` truncates). -/
theorem robust_of_overgroup [Finite S] (hΓ : (MulAut.conj (G := S)).range ≤ Γ) {D : ℕ}
    (hD : 0 < D) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Robust Γ D ε ((1 - ε) ^ 2 * (Nat.card S : ℝ) ^ (4 * D - 1) /
      ((Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) * prodCommCollisions Γ D)) := by
  classical
  haveI : Finite (MulAut S) := Finite.of_injective (fun f : MulAut S => (f : S → S))
    (fun f g h => MulEquiv.ext (congrFun h))
  intro α β hα hβ X hX
  have h := card_twistProd_image_ge Γ hΓ α β hα hβ X
  have hZ : (0 : ℝ) < (Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) := by
    have : 0 < Nat.card (Subgroup.center S) := Nat.card_pos
    positivity
  have hPC : (0 : ℝ) < prodCommCollisions Γ D := by
    have : 0 < prodCommCollisions Γ D := by
      unfold prodCommCollisions
      haveI : Finite (Fin D → Γ × Γ) := inferInstance
      haveI : Nonempty {q : (Fin D → Γ × Γ) × (Fin D → Γ × Γ) // commProd q.1 = commProd q.2} :=
        ⟨⟨(fun _ => 1, fun _ => 1), rfl⟩⟩
      exact Nat.card_pos
    exact_mod_cast this
  have hN : (0 : ℝ) < Nat.card S := by exact_mod_cast Nat.card_pos
  have hcard : (Nat.card (Fin D → S × S) : ℝ) = (Nat.card S : ℝ) ^ (2 * D) := by
    rw [Nat.card_pi, Nat.card_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rw [← sq, ← pow_mul, mul_comm]
  rw [hcard] at hX
  have h1 : 0 ≤ 1 - ε := by linarith
  have hsq : ((1 - ε) * (Nat.card S : ℝ) ^ (2 * D)) ^ 2 ≤ (Nat.card X : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hX 2
  have hpow : (Nat.card S : ℝ) ^ (4 * D) = (Nat.card S : ℝ) ^ (4 * D - 1) * Nat.card S := by
    rw [← pow_succ]; congr 1; omega
  set P := (Nat.card (Subgroup.center S) : ℝ) ^ (4 * D) * prodCommCollisions Γ D with hP
  have hP0 : 0 < P := mul_pos hZ hPC
  rw [div_mul_eq_mul_div, div_le_iff₀ hP0]
  calc (1 - ε) ^ 2 * (Nat.card S : ℝ) ^ (4 * D - 1) * Nat.card S
      = ((1 - ε) * (Nat.card S : ℝ) ^ (2 * D)) ^ 2 := by
        rw [mul_pow, ← pow_mul, show 2 * D * 2 = 4 * D by ring, hpow]; ring
    _ ≤ (Nat.card X : ℝ) ^ 2 := hsq
    _ ≤ _ := by rw [hP]; unfold twistProd; linarith

end overgroup

end NikolovSegal.KeyThm.T1
