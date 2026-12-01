module

public import LeanEval.Ore.Lie.OmMinus2.Dickson
public import LeanEval.Ore.Lie.OmMinus2.Chain
public import LeanEval.Ore.Sporadic.CertKitOm.Decomp

/-!
# Ω⁻_{2m+2}(2): Ore from a CertKitOm class-partition certificate

Generic bridge: if the permutation group `⟨ρ A, ρ B⟩ ≤ Sym(n)` (with `ρ` the action of
`O⁻_{2m+2}(2)` on its singular points) carries a CertKitOm certificate, and the stabiliser-chain
product of candidate sets is at most `2 · |Ω|`, then every element of `Ω = [O, O]` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open CFSG.LeanEval.Ore.CertKitOm Equiv
open scoped commutatorElement

variable {m : ℕ} {D : CertData}

/-- Certificate criterion: if the point data `P` admits a base `b` with per-level candidate sets `C`, a spanning family and explicit commutator words, then every element of the commutator subgroup of `Orth m` is a commutator. -/
theorem ore_commutator_of_certs (P : PtsData m D.n)
    (k : ℕ) (b : ℕ → Fin D.n) (C : ℕ → Finset (Fin D.n))
    (hC : ∀ i < k, ∀ g : Orth m, (∀ j < i, P.rho g (b j) = b j) → P.rho g (b i) ∈ C i)
    (hspan : ∀ j : Idx m, ∃ L : List ℕ, (∀ i ∈ L, i < k) ∧
      (L.map fun i => P.pts (b i)).sum = Pi.single j 1)
    (hprod : ∏ i ∈ Finset.range k, (C i).card ≤ 2 * D.order)
    (A B : Orth m)
    (hA : (A : V m ≃ₗ[ZMod 2] V m) ∈ (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)))
    (hB : (B : V m ≃ₗ[ZMod 2] V m) ∈ (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)))
    (hmn : D.m ≤ D.n)
    (hCA : D.E.PR D.CA (P.rho A)) (hCAi : D.E.PR D.CAi (P.rho A)⁻¹)
    (hCB : D.E.PR D.CB (P.rho B)) (hCBi : D.E.PR D.CBi (P.rho B)⁻¹)
    (hlab : D.labInvOK = true) (hcov : D.coverOK = true) (hTs : D.TsOK = true)
    (hfx : D.fxOK = true) (hdec : D.decompOK = true)
    (hrep : (List.range D.K).all D.repOK = true) (hsum : D.sumOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true ∨ D.sepOK j k = true) :
    commutatorSet (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) = Set.univ := by
  classical
  set H : Subgroup (V m ≃ₗ[ZMod 2] V m) := ⁅Orth m, Orth m⁆ with hH
  have hHO : H ≤ Orth m :=
    le_trans (commutator_le_omega m) (CFSG.RankThree.OrthogonalInvolutions.omegaGroup_le _ _)
  -- faithfulness
  have hbase : ∀ g : Orth m, (∀ j < k, P.rho g (b j) = b j) → g = 1 := by
    intro g hg
    have hfix : ∀ i < k, g.1 (P.pts (b i)) = P.pts (b i) := by
      intro i hi; rw [← P.pts_rho, hg i hi]
    have hsum' : ∀ L : List ℕ, (∀ i ∈ L, i < k) →
        g.1 (L.map fun i => P.pts (b i)).sum = (L.map fun i => P.pts (b i)).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a L ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, map_add]
        rw [hfix a (hL a (by simp)), ih (fun i hi => hL i (by simp [hi]))]
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.pi_ext
    intro j c
    obtain ⟨L, hLk, hL⟩ := hspan j
    have h1 : g.1 (Pi.single j 1) = Pi.single j 1 := by rw [← hL]; exact hsum' L hLk
    have h2 : (Pi.single j c : V m) = c • Pi.single j 1 := by
      ext x; simp [Pi.single_apply]
    show g.1 (Pi.single j c) = Pi.single j c
    rw [h2, map_smul, h1]
  have hspan' : ∀ j : Idx m, ∃ L : List (Fin D.n), (L.map P.pts).sum = Pi.single j 1 := by
    intro j
    obtain ⟨L, hLk, hL⟩ := hspan j
    exact ⟨L.map b, by simpa [List.map_map, Function.comp_def] using hL⟩
  have hinj : Function.Injective P.rho := P.rho_injective hspan'
  -- order bound
  have hO : Nat.card (Orth m) ≤ ∏ i ∈ Finset.range k, (C i).card :=
    card_le_prod_chain P.rho k b C hC hbase
  have hHcard : 2 * Nat.card H ≤ Nat.card (Orth m) := two_mul_card_commutator_le m
  -- the image subgroup
  let R : Subgroup (Perm (Fin D.n)) := (H.subgroupOf (Orth m)).map P.rho
  have hRcard : Nat.card R = Nat.card H := by
    have h1 : Nat.card R = Nat.card (H.subgroupOf (Orth m)) :=
      Subgroup.card_map_of_injective hinj
    have h2 : Nat.card (H.subgroupOf (Orth m)) = Nat.card H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHO).toEquiv
    rw [h1, h2]
  have hRle : Nat.card R ≤ D.order := by omega
  -- generators
  let A' : Perm (Fin D.n) := P.rho A
  let B' : Perm (Fin D.n) := P.rho B
  have hA' : A' ∈ R := ⟨A, Subgroup.mem_subgroupOf.2 hA, rfl⟩
  have hB' : B' ∈ R := ⟨B, Subgroup.mem_subgroupOf.2 hB, rfl⟩
  let Gp : Subgroup (Perm (Fin D.n)) := Subgroup.closure {A', B'}
  have hGpR : Gp ≤ R := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hA'
    · exact hB'
  have G : GenFacts D Gp A' B' := ⟨hmn, rfl, hCA, hCAi, hCB, hCBi⟩
  have hGle : Nat.card Gp ≤ D.order := le_trans (Subgroup.card_le_of_le hGpR) hRle
  have F : GpFacts D Gp A' B' := GpFacts.ofDecomp G hdec hGle
  have hore := ore_of_certs F hlab hcov hTs hfx hrep hsum hcls hpair
  have hGpR' : Gp = R := Subgroup.eq_of_le_of_card_ge hGpR (by rw [F.card]; exact hRle)
  -- transfer
  refine Set.eq_univ_of_forall fun h => ?_
  let o : Orth m := ⟨h.1, hHO h.2⟩
  have hmem : P.rho o ∈ Gp := by
    rw [hGpR']
    exact ⟨o, Subgroup.mem_subgroupOf.2 h.2, rfl⟩
  have hmemuniv : (⟨P.rho o, hmem⟩ : Gp) ∈ commutatorSet Gp := by rw [hore]; trivial
  obtain ⟨x, y, hxy⟩ := hmemuniv
  have hx : x.1 ∈ R := by rw [← hGpR']; exact x.2
  have hy : y.1 ∈ R := by rw [← hGpR']; exact y.2
  obtain ⟨x0, hx0, hx0e⟩ := hx
  obtain ⟨y0, hy0, hy0e⟩ := hy
  have key : P.rho ⁅x0, y0⁆ = P.rho o := by
    rw [map_commutatorElement, hx0e, hy0e]
    exact congrArg Subtype.val hxy
  have key2 : ⁅x0, y0⁆ = o := hinj key
  refine ⟨⟨x0.1, Subgroup.mem_subgroupOf.1 hx0⟩, ⟨y0.1, Subgroup.mem_subgroupOf.1 hy0⟩, ?_⟩
  apply Subtype.ext
  have := congrArg (fun z : Orth m => z.1) key2
  exact this

end CFSG.LeanEval.Ore.OmM2
