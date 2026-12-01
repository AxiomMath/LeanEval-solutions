module

public import LeanEval.Ore.Sporadic.ThM.Basic
public import CFSG.Sporadic.Th.Certificate

/-!
# Th, Ore: centraliser computations in `M`

Transfers centralisers from `M = 2^{1+8}.A9` to the quotient `A9` (`kappa`) and evaluates word products there; supports the centraliser bounds of the `Inst*` files.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.Sporadic.Th.Max3.AltQuot

theorem kappa_proj_wordProd (w : List Gen) :
    (kappa (proj ⟨wordProd w, wordProd_mem_M w⟩) : Equiv.Perm (Fin 9)) =
      (w.map (Gen.eval aPerm bPerm)).prod := by
  induction w with
  | nil =>
    have : (⟨wordProd [], wordProd_mem_M []⟩ : ↥M) = 1 := by
      apply Subtype.ext; simp [wordProd]
    rw [this]; simp
  | cons l w ih =>
    have : (⟨wordProd (l :: w), wordProd_mem_M _⟩ : ↥M) =
        ⟨Gen.eval x y l, by cases l; exact x_mem_M; exact y_mem_M⟩ * ⟨wordProd w, wordProd_mem_M w⟩ := by
      apply Subtype.ext; simp [wordProd]
    rw [this, map_mul, map_mul]
    simp only [List.map_cons, List.prod_cons]
    rw [Subgroup.coe_mul, ih]
    congr 1
    cases l
    · exact kappa_mk_x
    · exact kappa_mk_y

theorem cent_le_of_pow {G : Type*} [Group G] {g a : G} {n : ℕ} (h : g ^ n = a) :
    Subgroup.centralizer ({g} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := by
  intro t ht
  rw [Subgroup.mem_centralizer_singleton_iff] at ht ⊢
  rw [← h]
  exact (Commute.pow_right ht n).eq

@[expose] noncomputable def fM : ↥M →* alternatingGroup (Fin 9) :=
  (kappa : _ ≃* alternatingGroup (Fin 9)).toMonoidHom.comp proj

/-- the centraliser bound in `J`, with the image of `C_M(g)` in `A9` kept symbolic -/
theorem card_cent_le_range {g : J} (hg : g ∈ M) {n : ℕ} (hn : g ^ n = z)
    (rg : Array V4) (hrg : IsRows rg g) (nQ : ℕ)
    (hQ : (Finset.univ.filter (fun k : Fin 512 =>
      eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true)).card ≤ nQ) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ nQ *
      Nat.card ((fM.comp (Subgroup.centralizer ({(⟨g, hg⟩ : ↥M)} : Set ↥M)).subtype).range) := by
  haveI : Finite ↥M := Nat.finite_of_card_ne_zero (by rw [card_M]; decide)
  set g' : ↥M := ⟨g, hg⟩ with hg'
  have hC : ∀ t : J, t ∈ Subgroup.centralizer ({g} : Set J) → t ∈ M := by
    intro t ht
    have := cent_le_of_pow (g := g) (a := a) (n := n) (by rw [hn, z_eq_a]) ht
    rwa [centralizer_a_eq_M_kernel] at this
  have step1 : Nat.card (Subgroup.centralizer ({g} : Set J)) ≤
      Nat.card (Subgroup.centralizer ({g'} : Set ↥M)) := by
    refine Nat.card_le_card_of_injective
      (fun t => ⟨⟨t.1, hC t.1 t.2⟩, ?_⟩) ?_
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 t.2)
    · intro a b hab
      exact Subtype.ext (congrArg (fun u => (u.1 : J)) hab)
  have step2 := card_centralizer_le_range fM g'
  have step3 : Nat.card {m : ↥M // fM m = 1 ∧ m * g' = g' * m} ≤ nQ := by
    refine le_trans ?_ hQ
    have hmem : ∀ m : {m : ↥M // fM m = 1 ∧ m * g' = g' * m}, (m.1 : J) ∈ Q := by
      intro m
      have : proj m.1 = 1 := by simpa [fM] using m.2.1
      exact (proj_eq_one_iff).1 this
    choose k hk using fun m => InvRep.exists_nfAt_eq (hmem m)
    have hinj : Function.Injective k := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      rw [← hk a, ← hk b, hab]
    have hpred : ∀ m, k m ∈ Finset.univ.filter (fun k : Fin 512 =>
        eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true) := by
      intro m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eqRows_iff]
      have hc : g * nfAt (k m) = nfAt (k m) * g := by
        rw [hk m]
        exact (congrArg Subtype.val m.2.2).symm
      have h1 := hrg.mul (isRows_nfAt (k m))
      have h2 := (isRows_nfAt (k m)).mul hrg
      rw [hc] at h1
      exact h1.rows_eq h2
    have := Nat.card_le_card_of_injective
      (fun m => (⟨k m, hpred m⟩ : ↥(Finset.univ.filter (fun k : Fin 512 =>
        eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true)))) (by
          intro a b hab; exact hinj (congrArg Subtype.val hab))
    refine this.trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  calc Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ _ := Nat.mul_le_mul_right _ step3

/-- the centraliser bound in `J` for an element of `M` whose power is `z` -/
theorem card_cent_le {g : J} (hg : g ∈ M) {n : ℕ} (hn : g ^ n = z)
    (rg : Array V4) (hrg : IsRows rg g) (nQ : ℕ)
    (hQ : (Finset.univ.filter (fun k : Fin 512 =>
      eqRows (mulRows rg (rowsNfAt k)) (mulRows (rowsNfAt k) rg) = true)).card ≤ nQ)
    (σ : Equiv.Perm (Fin 9)) (hσ : σ ∈ alternatingGroup (Fin 9))
    (hκ : (kappa (proj ⟨g, hg⟩) : Equiv.Perm (Fin 9)) = σ) (nA : ℕ)
    (hA : Nat.card (Subgroup.centralizer {(⟨σ, hσ⟩ : alternatingGroup (Fin 9))}) ≤ nA) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ nQ * nA := by
  haveI : Finite ↥M := Nat.finite_of_card_ne_zero (by rw [card_M]; decide)
  refine (card_cent_le_range hg hn rg hrg nQ hQ).trans (Nat.mul_le_mul_left _ ?_)
  have hfg : fM ⟨g, hg⟩ = ⟨σ, hσ⟩ := Subtype.ext hκ
  refine le_trans ?_ hA
  rw [← hfg]
  refine Subgroup.card_le_of_le ?_
  rintro _ ⟨c, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  have := Subgroup.mem_centralizer_singleton_iff.1 c.2
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
  rw [← map_mul, ← map_mul, this]

end CFSG.LeanEval.Ore.ThM
