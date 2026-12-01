module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Lie.ClassNumberDef
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Inner
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.InnerBdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.QSAssembly

/-!
# T1: `CollisionBounded` from the classification

`ζ_S(4D-2) ≤ C` uniformly over finite quasisimple `S` (for one `D`), case by case on `S̄ = S/Z(S)`
(`Quasisimple.simple_cases`):
* `|S̄| ≤ c₀` (sporadic, `A₅, A₆, A₇`): `|S| ≤ N₀ := c₀^(c₀³+1)` (`card_le_of_perfect_center`) and
  trivially `prodCommCollisions S D ≤ |S|^(4D) ≤ N₀ |S|^(4D-1)`;
* `S̄ ≅ A_n`, `n ≥ 8`: `prodCommCollisions_le_of_le_center` with `|Z| ≤ 2`
  (`card_center_le_two_of_alternating`), `prodCommCollisions_eq_sum_characterDegree` and
  `exists_sum_characterDegree_alternating_le` (need `4D-2 ≥ s`; degrees are `≥ 1`);
* Lie type: `prodCommCollisions_le_of_isQuasirandom` with `LieClassNumberBound`
  (need `4D-2 ≥ s`: `k/m^(4D-2) ≤ C`).

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Zeta`.

Reference: N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*, Invent. Math. 190 (2012), §4.1 (arXiv:1102.3037), §4.1.6; Liebeck–Shalev, Invent. Math. 159 (2005) (class numbers of Lie type groups); Landazuri–Seitz, J. Algebra 32 (1974) (minimal degrees).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open NikolovSegal.Quasisimple

/-- `prodCommCollisions` is invariant under group isomorphism. -/
theorem prodCommCollisions_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (D : ℕ) :
    prodCommCollisions G D = prodCommCollisions H D := by
  let f : (Fin D → G × G) ≃ (Fin D → H × H) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr e.toEquiv e.toEquiv)
  have hf : ∀ p, commProd (f p) = e (commProd p) := by
    intro p
    simp only [commProd, map_prodFin e]
    congr 1
    funext i
    simp [f, commutatorElement_def]
  unfold prodCommCollisions
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr f f) fun q => ?_)
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hf]
  exact e.injective.eq_iff.symm

/-- Trivial bound `prodCommCollisions G D ≤ |G|^(4D)`. -/
theorem prodCommCollisions_le_pow {G : Type*} [Group G] [Finite G] (D : ℕ) :
    prodCommCollisions G D ≤ Nat.card G ^ (4 * D) := by
  unfold prodCommCollisions
  have h : Nat.card ((Fin D → G × G) × (Fin D → G × G)) = Nat.card G ^ (4 * D) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    ring
  rw [← h]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Groups with `|S| ≤ N` have `C_D(S) ≤ N |S|^(4D-1)`. -/
theorem prodCommCollisions_le_of_card_le {S : Type*} [Group S] [Finite S] {D N : ℕ} (hD : 1 ≤ D)
    (h : Nat.card S ≤ N) :
    (prodCommCollisions S D : ℝ) ≤ N * (Nat.card S : ℝ) ^ (4 * D - 1) := by
  have h1 : (prodCommCollisions S D : ℝ) ≤ (Nat.card S : ℝ) ^ (4 * D) := by
    exact_mod_cast prodCommCollisions_le_pow D
  have h2 : (Nat.card S : ℝ) ^ (4 * D) = Nat.card S * (Nat.card S : ℝ) ^ (4 * D - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2] at h1
  refine h1.trans ?_
  gcongr

/-- Alternating case of `CollisionBounded`. -/
theorem prodCommCollisions_le_of_alternating {S : Type u} [Group S] [Finite S] (hS : IsQuasisimple S)
    {n : ℕ} (hn : 8 ≤ n) (e : S ⧸ Subgroup.center S ≃* alternatingGroup (Fin n)) {D s : ℕ}
    {C : ℝ} (hD : 1 ≤ D) (hs : s ≤ 4 * D - 2)
    (hC : ∑ i, ((TauCeti.characterDegree ℂ (G := alternatingGroup (Fin n)) i : ℝ) ^ s)⁻¹ ≤ C) :
    (prodCommCollisions S D : ℝ) ≤ 2 * max C 0 * (Nat.card S : ℝ) ^ (4 * D - 1) := by
  have hc := card_center_le_two_of_alternating hS hn e
  have hZ := prodCommCollisions_le_of_le_center (Subgroup.center S) le_rfl D
  set q := Nat.card (S ⧸ Subgroup.center S) with hq
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (4 * D - 1) := by
    have : 0 < q := Nat.card_pos
    positivity
  have hsum : (prodCommCollisions (S ⧸ Subgroup.center S) D : ℝ) ≤ (q : ℝ) ^ (4 * D - 1) * C := by
    rw [prodCommCollisions_congr e D, prodCommCollisions_eq_sum_characterDegree hD]
    have hcard : Nat.card (alternatingGroup (Fin n)) = q := (Nat.card_congr e.toEquiv).symm
    have hcard' : (Nat.card (alternatingGroup (Fin n)) : ℝ) ^ (4 * D - 1) = (q : ℝ) ^ (4 * D - 1) := by
      rw [hcard]
    rw [hcard']
    gcongr
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hC
    have h1 : (1 : ℝ) ≤ TauCeti.characterDegree ℂ (G := alternatingGroup (Fin n)) i := by
      exact_mod_cast TauCeti.characterDegree_pos ℂ i
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 hs)
  have hZ2 : (Nat.card (Subgroup.center S) : ℝ) ≤ 2 := by exact_mod_cast hc
  have hP : (0 : ℝ) ≤ (Nat.card S : ℝ) ^ (4 * D - 1) := by positivity
  have hX : (0 : ℝ) ≤ (prodCommCollisions (S ⧸ Subgroup.center S) D : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hqpos
  calc (prodCommCollisions S D : ℝ) * (q : ℝ) ^ (4 * D - 1)
      ≤ Nat.card (Subgroup.center S) * (prodCommCollisions (S ⧸ Subgroup.center S) D : ℝ) *
          (Nat.card S : ℝ) ^ (4 * D - 1) := hZ
    _ ≤ 2 * ((q : ℝ) ^ (4 * D - 1) * max C 0) * (Nat.card S : ℝ) ^ (4 * D - 1) := by
        gcongr
        exact hsum.trans (by gcongr; exact le_max_left _ _)
    _ = _ := by ring

/-- Lie-type case of `CollisionBounded`. -/
theorem prodCommCollisions_le_of_classNumber {S : Type u} [Group S] [Finite S]
    (hS : IsQuasisimple S) {m C s D : ℕ} (hD : 1 ≤ D) (hs : s ≤ 4 * D - 2) (hm : 1 ≤ m)
    (hq : IsQuasirandom S m) (hk : Nat.card (ConjClasses S) ≤ C * m ^ s) :
    (prodCommCollisions S D : ℝ) ≤ (1 + C) * (Nat.card S : ℝ) ^ (4 * D - 1) := by
  have h := prodCommCollisions_le_of_isQuasirandom hS.1 hm hq hD
  refine h.trans ?_
  have hm' : (0 : ℝ) < (m : ℝ) ^ (4 * D - 2) := by positivity
  have hk' : (Nat.card (ConjClasses S) : ℝ) / (m : ℝ) ^ (4 * D - 2) ≤ C := by
    rw [div_le_iff₀ hm']
    have : (m : ℝ) ^ s ≤ (m : ℝ) ^ (4 * D - 2) :=
      pow_le_pow_right₀ (by exact_mod_cast hm) hs
    calc (Nat.card (ConjClasses S) : ℝ) ≤ C * (m : ℝ) ^ s := by exact_mod_cast hk
      _ ≤ _ := by gcongr
  have hP : (0 : ℝ) ≤ (Nat.card S : ℝ) ^ (4 * D - 1) := by positivity
  nlinarith

/-- Alternating groups of degree `5 ≤ n ≤ 7` have order `≤ 2520`. -/
theorem card_alternatingGroup_le_of_le_seven {n : ℕ} (h5 : 5 ≤ n) (h7 : n ≤ 7) :
    Nat.card (alternatingGroup (Fin n)) ≤ 2520 := by
  rw [Nat.card_eq_fintype_card]
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [card_alternatingGroup, Fintype.card_fin]
  interval_cases n <;> simp [Nat.factorial]

/-- **Uniformly bounded `ζ_S(4D-2)`** for finite quasisimple groups, from the classification. -/
theorem collisionBounded_of_lieClassNumberBound (hCFSG : TauCeti.ClassificationStatement.{u})
    (hLie : LieClassNumberBound.{u}) :
    CollisionBounded.{u} := by
  obtain ⟨B, hB⟩ := exists_card_sporadic_le
  obtain ⟨sa, Ca, hCa⟩ := exists_sum_characterDegree_alternating_le
  obtain ⟨Cl, sl, hl⟩ := hLie
  set c0 := max 2520 B with hc0
  set D := max 1 (max sa sl) with hDdef
  have hD : 1 ≤ D := le_max_left _ _
  have hsa : sa ≤ 4 * D - 2 := by
    have : sa ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hsl : sl ≤ 4 * D - 2 := by
    have : sl ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    omega
  set N0 : ℕ := c0 ^ (c0 ^ 3 + 1) with hN0
  set C : ℝ := max (N0 : ℝ) (max (2 * max Ca 0) (1 + Cl)) + 1 with hCdef
  have hCpos : 0 < C := by
    have : (0 : ℝ) ≤ max (N0 : ℝ) (max (2 * max Ca 0) (1 + Cl)) :=
      (Nat.cast_nonneg _).trans (le_max_left _ _)
    linarith
  have hN0C : (N0 : ℝ) ≤ C := by
    have := le_max_left (N0 : ℝ) (max (2 * max Ca 0) (1 + Cl)); linarith
  have hAC : 2 * max Ca 0 ≤ C := by
    have := (le_max_left (2 * max Ca 0) ((1 : ℝ) + Cl)).trans (le_max_right (N0 : ℝ) _); linarith
  have hLC : (1 : ℝ) + Cl ≤ C := by
    have := (le_max_right (2 * max Ca 0) ((1 : ℝ) + Cl)).trans (le_max_right (N0 : ℝ) _); linarith
  refine ⟨D, hD, C, hCpos, fun S _ _ hQ => ?_⟩
  have small : ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      Nat.card (S ⧸ Subgroup.center S) ≤ c0 →
      (prodCommCollisions S D : ℝ) ≤ C * (Nat.card S : ℝ) ^ (4 * D - 1) := by
    intro S _ _ hQ hc
    have h1 := prodCommCollisions_le_of_card_le (D := D) hD (card_le_of_perfect_center hQ.1 hc)
    refine h1.trans ?_
    gcongr
  have key := simple_cases hCFSG
    (fun T _ => ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
      (S ⧸ Subgroup.center S ≃* T) →
      (prodCommCollisions S D : ℝ) ≤ C * (Nat.card S : ℝ) ^ (4 * D - 1))
    (fun e h S _ _ hQ e' => h S hQ (e'.trans e.symm))
    ?_ ?_ ?_
  · obtain ⟨hp, hs⟩ := hQ
    exact key (S ⧸ Subgroup.center S) ⟨inferInstance, hs, qsasm_not_comm_quot hp hs⟩ S ⟨hp, hs⟩
      (MulEquiv.refl _)
  · intro n hn S _ _ hQ e
    have e' : S ⧸ Subgroup.center S ≃* alternatingGroup (Fin n) := e.trans MulEquiv.ulift
    by_cases h8 : 8 ≤ n
    · refine (prodCommCollisions_le_of_alternating hQ h8 e' hD hsa (hCa n)).trans ?_
      gcongr
    · apply small S hQ
      rw [Nat.card_congr e'.toEquiv]
      exact (card_alternatingGroup_le_of_le_seven hn (by omega)).trans (le_max_left _ _)
  · intro d S _ _ hQ e
    haveI : Finite d.Group := (lie_isNonabSimple d).1
    have e' : S ⧸ Subgroup.center S ≃* d.Group := e.trans MulEquiv.ulift
    obtain ⟨m, hm, hq, hk⟩ := hl d S hQ e'
    refine (prodCommCollisions_le_of_classNumber hQ hD hsl hm hq hk).trans ?_
    gcongr
  · intro s S _ _ hQ e
    apply small S hQ
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Equiv.ulift]
    exact (hB s).trans (le_max_right _ _)

end NikolovSegal.KeyThm.T1
