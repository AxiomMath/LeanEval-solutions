module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.AutBound
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.Scott
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Diag

/-! # Counting maximal supplements of diagonal type (NS07 Lemma `M(e)`, types 2 and 3)

`M` coatom, `M ⊔ N = ⊤`, not of product type.  Then `M = N_G(D)` (`D = M ⊓ N` is not normal)
so `M` is determined by `D`.  The projections of `D` to the `T i` are onto (otherwise
`R̃ = ∏ R_i < N`, `R̃ M ≠ G`, `D = R̃` is of product type); by Scott's lemma
(`subdirect_simple_eq_diag`) `D = {x | ∀ i ~ j, x_j = φ_{ij}(x_i)}` for an equivalence relation
`~` (a `G`-invariant block system: a block system for the transitive `G` is determined by the
block of `1`, `≤ 2ⁿ` choices) with blocks of size `r ≥ 2`, and isomorphisms `φ_{ij}`
(`≤ |Aut T| ≤ |T|^c` choices for each of the `n - n/r` non-initial factors; `φ` on a block is
determined by its values from the first factor).  With `e = |T|^{n - n/r}` (`r ≥ 2`):
`2ⁿ ≤ e²` (`|T| ≥ 6`), `|Aut T|^{n - n/r} ≤ e^c`.  So `≤ e^{c+2}`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

theorem card_diagType_le (hB : NikolovSegal.BoundedGenSimple.{u}) :
    ∃ K : ℕ, ∀ (G : Type u) [Group G] [Finite G] (N : Subgroup G) (n : ℕ) (T : Fin n → Subgroup G),
      NonabSetup N T → ∀ e : ℕ,
      Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ ¬ IsProdType N T M ∧
        M.index = e} ≤ e ^ K := by
  obtain ⟨c, hc⟩ := autBound_of_boundedGen hB
  refine ⟨c + 2, fun G _ _ N n T hS e => ?_⟩
  classical
  haveI := hS.normal
  let P := hS.prodSetup
  let i0 : Fin n := ⟨0, by have := hS.three_le; omega⟩
  have hψ : ∀ i, Nonempty (T i0 ≃* T i) := fun i => ⟨(MulEquiv.subgroupMap
    (MulAut.conj (Classical.choose (hS.exists_conj_eq_d i0 i))) (T i0)).trans
      (MulEquiv.subgroupCongr (Classical.choose_spec (hS.exists_conj_eq_d i0 i)))⟩
  let ψ : ∀ i, T i0 ≃* T i := fun i => (hψ i).some
  set t := Nat.card (T i0) with ht_def
  have ht : ∀ i, Nat.card (T i) = t := fun i => Nat.card_congr (ψ i).toEquiv.symm
  haveI : Nontrivial (T i0) := (hS.simple i0).toNontrivial
  have ht2 : 2 ≤ t := Finite.one_lt_card_iff_nontrivial.2 inferInstance
  have hA : Nat.card (MulAut (T i0)) ≤ t ^ c := hc (T i0) (hS.simple i0) (hS.nonab_factor i0)
  haveI : Finite (MulAut (T i0)) :=
    Finite.of_injective (fun f : MulAut (T i0) => (f : T i0 → T i0)) DFunLike.coe_injective
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let X := {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ ¬ IsProdType N T M ∧ M.index = e}
  show Nat.card X ≤ e ^ (c + 2)
  haveI : Fintype X := Fintype.ofFinite X
  haveI : Fintype (MulAut (T i0)) := Fintype.ofFinite _
  have hdata : ∀ x : X, ∃ φ : ∀ i j, (piSetoid (Dsub P (N ⊓ x.1))) i j → T i ≃* T j,
      IsDiag (piSetoid (Dsub P (N ⊓ x.1))) φ (Dsub P (N ⊓ x.1)) :=
    fun x => hS.diag_data x.2.1 x.2.2.1 x.2.2.2.1
  choose φ hφ using hdata
  let D : X → Subgroup (∀ i, T i) := fun x => Dsub P (N ⊓ x.1)
  have hsub : ∀ x : X, PiSubdir (D x) := fun x => hS.dsub_subdir x.2.1 x.2.2.1 x.2.2.2.1
  let r : X → Setoid (Fin n) := fun x => piSetoid (D x)
  let C : X → Finset (Fin n) := fun x => Finset.univ.filter (fun j => RelD P (N ⊓ x.1) i0 j)
  let α : X → Fin n → MulAut (T i0) := fun x => alphaAux i0 ψ (r x) (φ x)
  have hkey : ∀ x i j, (r x) i j ↔ ∀ g : G, hS.act g i = i0 → hS.act g j ∈ C x := by
    intro x i j
    show RelD P (N ⊓ x.1) i j ↔ _
    rw [hS.relD_iff x.1 x.2.2.1 i0 i j]
    simp [C]
  have hr : ∀ x y : X, C x = C y → r x = r y := by
    intro x y h
    refine Setoid.ext fun i j => ?_
    rw [hkey, hkey, h]
  have hreps : ∀ x : X, 2 * (reps (r x)).card ≤ n := fun x =>
    two_mul_card_reps_le (fun i => hS.exists_related x.2.1 x.2.2.1 x.2.2.2.1 i)
  have hcard : ∀ x : X, e * Nat.card (D x) = t ^ n := by
    intro x
    have := hS.index_mul_card x.2.2.1
    rw [x.2.2.2.2] at this
    rw [show Nat.card (D x) = Nat.card (Dsub P (N ⊓ x.1)) from rfl, this]
    simp [ht]
  have hq : ∀ x : X, t ^ (n - (reps (r x)).card) ≤ e := by
    intro x
    have h1 := (hφ x).card_le t ht
    have h2 := hcard x
    have hq : (reps (r x)).card ≤ n := by have := hreps x; omega
    have : t ^ (n - (reps (r x)).card) * t ^ (reps (r x)).card ≤ e * t ^ (reps (r x)).card := by
      rw [← pow_add, Nat.sub_add_cancel hq, ← h2]
      exact Nat.mul_le_mul_left _ h1
    exact Nat.le_of_mul_le_mul_right this (pow_pos (by omega) _)
  have hsq : ∀ x : X, 2 ^ n ≤ e ^ 2 := by
    intro x
    have hh := hreps x
    calc 2 ^ n ≤ t ^ n := Nat.pow_le_pow_left ht2 n
      _ ≤ t ^ (2 * (n - (reps (r x)).card)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (t ^ (n - (reps (r x)).card)) ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ e ^ 2 := Nat.pow_le_pow_left (hq x) 2
  have hfib : ∀ x1 : X, (Finset.univ.filter (fun y : X => C y = C x1)).card ≤ e ^ c := by
    intro x1
    let Z : Finset (Fin n → MulAut (T i0)) :=
      Finset.univ.filter (fun a => ∀ i ∈ reps (r x1), a i = 1)
    have hZ : Z.card ≤ Nat.card (MulAut (T i0)) ^ (n - (reps (r x1)).card) := by
      have := card_funOne_le (MulAut (T i0)) (reps (r x1))
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
      exact this
    have hmaps : ∀ y ∈ Finset.univ.filter (fun y : X => C y = C x1), α y ∈ Z := by
      intro y hy
      have hy' : C y = C x1 := (Finset.mem_filter.1 hy).2
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      rw [← hr y x1 hy'] at hi
      exact alphaAux_eq_one i0 ψ (hφ y) (hsub y) hi
    have hinj : Set.InjOn α (Finset.univ.filter (fun y : X => C y = C x1) : Set X) := by
      intro y hy z hz hyz
      have hy' : C y = C x1 := (Finset.mem_filter.1 hy).2
      have hz' : C z = C x1 := (Finset.mem_filter.1 hz).2
      have hD : D y = D z :=
        diag_inj i0 ψ (hr y z (hy'.trans hz'.symm)) (hφ y) (hφ z) (hsub y) (hsub z) (by
          simpa [α] using hyz)
      have hN : N ⊓ y.1 = N ⊓ z.1 :=
        le_antisymm (dsub_le_of_eq P inf_le_left (show Dsub P (N ⊓ y.1) = Dsub P (N ⊓ z.1) from hD))
          (dsub_le_of_eq P inf_le_left (show Dsub P (N ⊓ z.1) = Dsub P (N ⊓ y.1) from hD.symm))
      refine Subtype.ext ?_
      rw [← hS.normalizer_eq y.2.1 y.2.2.1 y.2.2.2.1, ← hS.normalizer_eq z.2.1 z.2.2.1 z.2.2.2.1, hN]
    refine (Finset.card_le_card_of_injOn α hmaps hinj).trans (hZ.trans ?_)
    calc Nat.card (MulAut (T i0)) ^ (n - (reps (r x1)).card)
        ≤ (t ^ c) ^ (n - (reps (r x1)).card) := Nat.pow_le_pow_left hA _
      _ = (t ^ (n - (reps (r x1)).card)) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ e ^ c := Nat.pow_le_pow_left (hq x1) c
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have h1 := Finset.card_le_mul_card_image (f := C) (Finset.univ : Finset X) (e ^ c) (fun a ha => by
      obtain ⟨x1, -, rfl⟩ := Finset.mem_image.1 ha
      exact hfib x1)
    have h2 : (Finset.univ.image C).card ≤ 2 ^ n := by
      refine (Finset.card_le_univ _).trans ?_
      rw [Fintype.card_finset, Fintype.card_fin]
    calc _ ≤ e ^ c * (Finset.univ.image C).card := h1
      _ ≤ e ^ c * 2 ^ n := Nat.mul_le_mul_left _ h2
      _ ≤ e ^ c * e ^ 2 := Nat.mul_le_mul_left _ (hsq hX.some)
      _ = e ^ (c + 2) := by rw [pow_add]

end NikolovSegal.RelComm
