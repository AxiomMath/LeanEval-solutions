module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CocycleLinearMulti
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteIndexCompletionEquivalenceFiveTransport

@[expose] public section

open Group

namespace Submission.Section7FiveCoverLift

open AbsoluteProfiniteRigidity
open Submission.BianchiPresentationGenerators
open Submission.Section7SchreierCocycle
open Submission.Section7CocycleLinear
open Submission.Section7CocycleLinearMulti
open Submission.Section7LowIndexCocycleBound

noncomputable section

universe u

variable {G : Type u} [Group G]

def representative (H : Subgroup G) (a : G ⧸ H) : G :=
  orbitRepresentative (G := G) (↑(1 : G) : G ⧸ H) a

theorem representative_mk (H : Subgroup G) :
    Function.RightInverse (representative H) QuotientGroup.mk := by
  intro a
  simpa [representative] using orbitRepresentative_smul
    (G := G) (↑(1 : G) : G ⧸ H) a

def chainEquiv (K H : Subgroup G) (hKH : K ≤ H) :
    G ⧸ K ≃ (G ⧸ H) × (H ⧸ K.subgroupOf H) :=
  Subgroup.quotientEquivProdOfLE' hKH (representative H)
    (representative_mk H)

theorem chainEquiv_apply_mk (K H : Subgroup G) (hKH : K ≤ H)
    (g : G) :
    chainEquiv K H hKH (QuotientGroup.mk g) =
      (QuotientGroup.mk g,
        QuotientGroup.mk
          (⟨(representative H (QuotientGroup.mk g))⁻¹ * g, by
            let s := schreierCocycle (G := G)
              (↑(1 : G) : G ⧸ H) g
                (↑(1 : G) : G ⧸ H)
            have hs : (s : G) ∈ H := by
              have hcarrier :
                  (MulAction.stabilizer G
                    (↑(1 : G) : G ⧸ H) : Set G) = (H : Set G) :=
                congrArg (fun L : Subgroup G => (L : Set G))
                  (MulAction.stabilizer_quotient H)
              have hmem :
                  (s : G) ∈ (MulAction.stabilizer G
                      (↑(1 : G) : G ⧸ H) : Set G) ↔
                    (s : G) ∈ (H : Set G) := by
                rw [hcarrier]
              exact hmem.mp s.property
            change (representative H (QuotientGroup.mk g))⁻¹ * g ∈ H
            simpa [s, representative, schreierCocycle] using hs⟩ : H)) := by
  rw [chainEquiv, Subgroup.quotientEquivProdOfLE'_apply]
  rfl

theorem chainEquiv_smul
    (K H : Subgroup G) (hKH : K ≤ H)
    [hnormal : (K.subgroupOf H).Normal]
    (g : G) (a : G ⧸ K) :
    chainEquiv K H hKH (g • a) =
      (g • (chainEquiv K H hKH a).1,
        QuotientGroup.mk' (K.subgroupOf H)
            (quotientSchreierCocycle H g
              (chainEquiv K H hKH a).1) *
          (chainEquiv K H hKH a).2) := by
  refine Quotient.inductionOn a ?_
  intro x
  rw [show g • QuotientGroup.mk x = QuotientGroup.mk (g * x) by rfl]
  rw [chainEquiv_apply_mk, chainEquiv_apply_mk]
  apply Prod.ext
  · rfl
  · apply congrArg QuotientGroup.mk
    apply Subtype.ext
    simp [quotientSchreierCocycle, quotientStabilizerEquiv,
      representative, schreierCocycle]
    group

/-- The skew-product permutation attached to a scalar Schreier cocycle. -/
def fiveProductPermutation {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → ZMod 5) (g : Generator) :
    Equiv.Perm (Fin n × ZMod 5) where
  toFun ia := (permutation g ia.1, ia.2 + residual (g, ia.1))
  invFun jb := ((permutation g)⁻¹ jb.1,
    jb.2 - residual (g, (permutation g)⁻¹ jb.1))
  left_inv ia := by
    rcases ia with ⟨i, a⟩
    simp
  right_inv jb := by
    rcases jb with ⟨j, b⟩
    simp

/-- Flatten the base point and five-element fibre in base-major order. -/
def fiveProductEquiv (n : ℕ) : Fin n × ZMod 5 ≃ Fin (n * 5) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) (ZMod.finEquiv 5).symm.toEquiv).trans
    finProdFinEquiv

/-- The degree-`5n` permutation model of the five-cover represented by a
scalar residual cocycle. -/
def fiveLiftPermutation {n : ℕ}
    (permutation : Generator → Equiv.Perm (Fin n))
    (residual : Coordinate n → ZMod 5) (g : Generator) :
    Equiv.Perm (Fin (n * 5)) :=
  (fiveProductEquiv n).permCongr
    (fiveProductPermutation permutation residual g)

/-- The additive structure hidden under the two multiplicative wrappers. -/
def fiveAddEquiv :
    Additive (Multiplicative (ZMod 5)) ≃+ ZMod 5 where
  toFun x := x.toMul.toAdd
  invFun x := Additive.ofMul (Multiplicative.ofAdd x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A normal subgroup of index five gives a fixed identification of its
quotient with the additive cyclic group of order five, written
multiplicatively. -/
noncomputable def normalFiveQuotientMulEquiv
    {H : Type u} [Group H] (N : Subgroup H) [N.Normal]
    (hindex : N.index = 5) :
    H ⧸ N ≃* Multiplicative (ZMod 5) := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply mulEquivOfPrimeCardEq (p := 5)
  · rw [← N.index_eq_card]
    exact hindex
  · simp

def normalFiveQuotientHom
    {H : Type u} [Group H] (N : Subgroup H) [N.Normal]
    (hindex : N.index = 5) : H →* Multiplicative (ZMod 5) :=
  (normalFiveQuotientMulEquiv N hindex).toMonoidHom.comp
    (QuotientGroup.mk' N)

theorem normalFiveQuotientHom_surjective
    {H : Type u} [Group H] (N : Subgroup H) [N.Normal]
    (hindex : N.index = 5) :
    Function.Surjective (normalFiveQuotientHom N hindex) :=
  (normalFiveQuotientMulEquiv N hindex).surjective.comp
    (QuotientGroup.mk'_surjective N)

theorem embedded_subgroupOf
    (H : Subgroup G) (N : Subgroup H) :
    (Subgroup.map H.subtype N).subgroupOf H = N := by
  ext x
  change (x : G) ∈ Subgroup.map H.subtype N ↔ x ∈ N
  exact Subgroup.mem_map_iff_mem H.subtype_injective

noncomputable def embeddedFiberMulEquiv
    (H : Subgroup G) (N : Subgroup H) [N.Normal]
    [(Subgroup.map H.subtype N).subgroupOf H |>.Normal]
    (hindex : N.index = 5) :
    H ⧸ (Subgroup.map H.subtype N).subgroupOf H ≃*
      Multiplicative (ZMod 5) := by
  exact (QuotientGroup.quotientMulEquivOfEq
    (embedded_subgroupOf H N)).trans
      (normalFiveQuotientMulEquiv N hindex)

/-- Fibrewise translation and rescaling which removes the coboundary and
normalizes the nonzero residual parameter. -/
def affineProductEquiv {T E : Type*} [Group E] {n : ℕ}
    (φ : T ≃ Fin n) (e : E ≃* Multiplicative (ZMod 5))
    (b : Fin n → ZMod 5) (r : ZMod 5) (hr : r ≠ 0) :
    T × E ≃ Fin n × ZMod 5 where
  toFun ta := (φ ta.1, ((e ta.2).toAdd - b (φ ta.1)) * r⁻¹)
  invFun iz := (φ.symm iz.1,
    e.symm (Multiplicative.ofAdd (iz.2 * r + b iz.1)))
  left_inv ta := by
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rcases ta with ⟨t, a⟩
    apply Prod.ext
    · simp
    · apply e.injective
      simp only [MulEquiv.apply_symm_apply]
      change ((e a).toAdd - b (φ t)) * r⁻¹ * r + b (φ t) =
        (e a).toAdd
      rw [mul_assoc, inv_mul_cancel₀ hr]
      ring
  right_inv iz := by
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rcases iz with ⟨i, z⟩
    apply Prod.ext
    · simp
    · simp only [φ.symm_apply_apply, MulEquiv.apply_symm_apply,
        toAdd_ofAdd]
      rw [φ.apply_symm_apply]
      rw [add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hr]
      ring

/-- Product coordinates on the cosets of `K`, with the fibre normalized by
the supplied nonzero cohomology parameter. -/
def affineChainEquiv
    (K H : Subgroup G) (hKH : K ≤ H)
    [hnormal : (K.subgroupOf H).Normal]
    {n : ℕ} (φ : (G ⧸ H) ≃ Fin n)
    (e : H ⧸ K.subgroupOf H ≃* Multiplicative (ZMod 5))
    (b : Fin n → ZMod 5) (r : ZMod 5) (hr : r ≠ 0) :
    G ⧸ K ≃ Fin n × ZMod 5 :=
  (chainEquiv K H hKH).trans (affineProductEquiv φ e b r hr)

theorem affineChainEquiv_smul
    (K H : Subgroup G) (hKH : K ≤ H)
    [hnormal : (K.subgroupOf H).Normal]
    {n : ℕ} (φ : (G ⧸ H) ≃ Fin n)
    (e : H ⧸ K.subgroupOf H ≃* Multiplicative (ZMod 5))
    (generator : Generator → G)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr
        (MulAction.toPermHom G (G ⧸ H) (generator g)) = permutation g)
    (residual : Coordinate n → ZMod 5)
    (b : Fin n → ZMod 5) (r : ZMod 5) (hr : r ≠ 0)
    (hdecompose : ∀ g i,
      (e (QuotientGroup.mk' (K.subgroupOf H)
        (quotientSchreierCocycle H (generator g) (φ.symm i)))).toAdd =
          b (permutation g i) - b i + residual (g, i) * r)
    (g : Generator) (a : G ⧸ K) :
    affineChainEquiv K H hKH φ e b r hr (generator g • a) =
      fiveProductPermutation permutation residual g
        (affineChainEquiv K H hKH φ e b r hr a) := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [affineChainEquiv, Equiv.trans_apply, chainEquiv_smul]
  let c := chainEquiv K H hKH a
  have hcoord : φ (generator g • c.1) = permutation g (φ c.1) := by
    have h := DFunLike.congr_fun (hpermutation g) (φ c.1)
    simpa [Equiv.permCongr_apply] using h
  apply Prod.ext
  · exact hcoord
  · change
      ((e (QuotientGroup.mk' (K.subgroupOf H)
            (quotientSchreierCocycle H (generator g) c.1) * c.2)).toAdd -
          b (φ (generator g • c.1))) * r⁻¹ =
        ((e c.2).toAdd - b (φ c.1)) * r⁻¹ +
          residual (g, φ c.1)
    rw [map_mul, toAdd_mul, hcoord]
    have h := hdecompose g (φ c.1)
    simp only [φ.symm_apply_apply] at h
    rw [h]
    rw [show
      (b (permutation g (φ c.1)) - b (φ c.1) +
            residual (g, φ c.1) * r + (e c.2).toAdd -
          b (permutation g (φ c.1))) * r⁻¹ =
        ((e c.2).toAdd - b (φ c.1)) * r⁻¹ +
          residual (g, φ c.1) * (r * r⁻¹) by ring]
    rw [mul_inv_cancel₀ hr, mul_one]

/-- Decompose the actual quotient-valued Schreier cocycle using a checked
multi-residual certificate. -/
theorem quotientSchreier_decompose_of_multi_certificate
    (H : Subgroup PSL3) {p n r : ℕ}
    (φ : (PSL3 ⧸ H) ≃ Fin n)
    (permutation : Generator → Equiv.Perm (Fin n))
    (hpermutation : ∀ g,
      φ.permCongr
        (MulAction.toPermHom PSL3 (PSL3 ⧸ H) (bianchiGenerator g)) =
          permutation g)
    (residual : Fin r → Coordinate n → ZMod p)
    (hcertificate : HasMultiCocycleCertificate p permutation residual)
    {A : Type u} [CommGroup A] [Module (ZMod p) (Additive A)]
    (q : H →* A) :
    ∃ b : Fin n → Additive A, ∃ a : Fin r → Additive A,
      ∀ g i,
        Additive.ofMul
            (q (quotientSchreierCocycle H (bianchiGenerator g)
              (φ.symm i))) =
          b (permutation g i) - b i +
            ∑ k : Fin r, residual k (g, i) • a k := by
  let o : PSL3 ⧸ H := (↑(1 : PSL3) : PSL3 ⧸ H)
  let e := quotientStabilizerEquiv H
  let q' : MulAction.stabilizer PSL3 o →* A :=
    q.comp e.toMonoidHom
  let c : Coordinate n → Additive A := fun j => Additive.ofMul
    (q' (schreierCocycle o (bianchiGenerator j.1) (φ.symm j.2)))
  have hc : matrixApply (relatorMatrix p permutation) c = 0 :=
    schreierCocycle_relatorMatrix_eq_zero o φ bianchiGenerator permutation
      hpermutation bianchi_relators q'
  obtain ⟨b, a, hdecompose⟩ :=
    decompose_of_multi_certificate permutation residual hcertificate c hc
  refine ⟨b, a, ?_⟩
  intro g i
  have h := hdecompose g i
  exact h

end

end Submission.Section7FiveCoverLift
