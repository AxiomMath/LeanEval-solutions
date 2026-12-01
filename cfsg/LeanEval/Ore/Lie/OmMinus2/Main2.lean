module

public import LeanEval.Ore.Lie.OmMinus2.Inst
public import LeanEval.Ore.Sporadic.CertKitOm.Sub

/-!
# Ω⁻_{2m+2}(2) via the certificate of the full orthogonal group

`Gp = ⟨ρ a, ρ b⟩ = ρ(O)` with `a ∈ Ω`, `b` a transvection.  The classes of `O` inside `Ω` cover `Ω`
(`CertKitOm.ore_of_certs_sub`), which handles the classes of `Ω` fused in `O` for free.
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open CFSG.LeanEval.Ore.CertKitOm Equiv
open scoped commutatorElement

variable {m : ℕ} {D : CertData}

theorem dickson_trv {m : ℕ} {u : V m} (hu : Q2 m u = 1) :
    CFSG.RankThree.OrthogonalInvolutions.dicksonHom (qs2 m) (nd m) (trv m u) =
      Multiplicative.ofAdd 1 := by
  rw [CFSG.RankThree.OrthogonalInvolutions.dicksonHom_apply, trv_eq hu]
  letI := invQ hu
  have := CFSG.RankThree.OrthogonalInvolutions.finrank_commSpace_reflection (nd m) u
  show Multiplicative.ofAdd ((Module.finrank (ZMod 2)
    (CFSG.RankThree.OrthogonalInvolutions.commSpace
      (TauCeti.QuadraticMap.reflectionOrthogonal (qs2 m) u : V m ≃ₗ[ZMod 2] V m)) : ℕ) : ZMod 2) = _
  rw [TauCeti.QuadraticMap.coe_reflectionOrthogonal, this]
  simp

/-- Certificate criterion for Ore's statement in the commutator subgroup of `Orth m`, using a base of points and a distinguished vector `u`, with word, span and counting checks as hypotheses. -/
theorem ore_commutator_inst_O (P : PtsData m D.n)
    (k : ℕ) (b : ℕ → Fin D.n)
    (hspanChk : ∀ j : Idx m, ∃ s < 2 ^ k, spv P b k s = Pi.single j 1)
    (hprod : ∏ i ∈ Finset.range k, (cand P b i).card ≤ D.order)
    (wXA wYA wXB wYB : List (V m)) (u : V m)
    (hXA : ∀ w ∈ wXA, Q2 m w = 1) (hYA : ∀ w ∈ wYA, Q2 m w = 1)
    (hXB : ∀ w ∈ wXB, Q2 m w = 1) (hYB : ∀ w ∈ wYB, Q2 m w = 1) (hu : Q2 m u = 1)
    (αA αB : Fin D.n → Fin D.n)
    (hαA : ∀ i, wordVec (wXB ++ wYB ++ wXB.reverse ++ wYB.reverse ++
        (wXA ++ wYA ++ wXA.reverse ++ wYA.reverse)) (P.pts i) = P.pts (αA i))
    (hαB : ∀ i, wordVec [u] (P.pts i) = P.pts (αB i))
    (hmn : D.m ≤ D.n)
    (hCA : ∀ σ : Perm (Fin D.n), (∀ i, σ i = αA i) → D.E.PR D.CA σ)
    (hCAi : ∀ σ : Perm (Fin D.n), (∀ i, σ (αA i) = i) → D.E.PR D.CAi σ)
    (hCB : ∀ σ : Perm (Fin D.n), (∀ i, σ i = αB i) → D.E.PR D.CB σ)
    (hCBi : ∀ σ : Perm (Fin D.n), (∀ i, σ (αB i) = i) → D.E.PR D.CBi σ)
    (hm : 2 ≤ m) (hlab : D.labInvOK = true) (hcov : D.coverOK = true) (hTs : D.TsOK = true)
    (hfx : D.fxOK = true) (hdec : D.decompOK = true)
    (hrep : (List.range D.K).all D.repOK = true) (hsum : D.sumOK2 = true)
    (hpar : D.parOK = true)
    (hcls : ∀ k < D.K, D.classOK k = true)
    (hpair : ∀ j k, j < D.K → k < D.K → j < k → D.pairOK j k = true ∨ D.sepOK j k = true) :
    commutatorSet (⁅Orth m, Orth m⁆ : Subgroup (V m ≃ₗ[ZMod 2] V m)) = Set.univ := by
  classical
  set H : Subgroup (V m ≃ₗ[ZMod 2] V m) := ⁅Orth m, Orth m⁆ with hH
  have hHO : H ≤ Orth m :=
    le_trans (commutator_le_omega m) (CFSG.RankThree.OrthogonalInvolutions.omegaGroup_le _ _)
  let XA : Orth m := (wXA.map (trv m)).prod
  let YA : Orth m := (wYA.map (trv m)).prod
  let XB : Orth m := (wXB.map (trv m)).prod
  let YB : Orth m := (wYB.map (trv m)).prod
  let a : Orth m := ⁅XB, YB⁆ * ⁅XA, YA⁆
  let bb : Orth m := trv m u
  have hAw : (⁅XA, YA⁆ : Orth m) =
      ((wXA ++ wYA ++ wXA.reverse ++ wYA.reverse).map (trv m)).prod := by
    simp only [commutatorElement_def, XA, YA, prod_word_inv _ hXA, prod_word_inv _ hYA,
      List.map_append, List.prod_append, mul_assoc]
  have hBw : (⁅XB, YB⁆ : Orth m) =
      ((wXB ++ wYB ++ wXB.reverse ++ wYB.reverse).map (trv m)).prod := by
    simp only [commutatorElement_def, XB, YB, prod_word_inv _ hXB, prod_word_inv _ hYB,
      List.map_append, List.prod_append, mul_assoc]
  have hAall : ∀ w ∈ wXB ++ wYB ++ wXB.reverse ++ wYB.reverse ++
      (wXA ++ wYA ++ wXA.reverse ++ wYA.reverse), Q2 m w = 1 := by
    intro w hw
    simp only [List.mem_append, List.mem_reverse] at hw
    rcases hw with (((h | h) | h) | h) | ((h | h) | h) | h
    exacts [hXB w h, hYB w h, hXB w h, hYB w h, hXA w h, hYA w h, hXA w h, hYA w h]
  have haw : a = ((wXB ++ wYB ++ wXB.reverse ++ wYB.reverse ++
      (wXA ++ wYA ++ wXA.reverse ++ wYA.reverse)).map (trv m)).prod := by
    show ⁅XB, YB⁆ * ⁅XA, YA⁆ = _
    rw [hAw, hBw]
    simp only [List.map_append, List.prod_append]
  have hbw : bb = (([u] : List (V m)).map (trv m)).prod := by
    show trv m u = _
    simp
  have hra : ∀ i, P.rho a i = αA i := by
    intro i
    apply P.inj
    rw [P.pts_rho, haw, prod_word_apply _ hAall, hαA]
  have hrb : ∀ i, P.rho bb i = αB i := by
    intro i
    apply P.inj
    rw [P.pts_rho, hbw, prod_word_apply _ (by simpa using hu), hαB]
  -- faithfulness and order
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
    obtain ⟨s, -, hs⟩ := hspanChk j
    have h1 : g.1 (Pi.single j 1) = Pi.single j 1 := by
      rw [← hs]
      exact hsum' _ (fun i hi => List.mem_range.1 (List.mem_of_mem_filter hi))
    have h2 : (Pi.single j c : V m) = c • Pi.single j 1 := by
      ext x; simp [Pi.single_apply]
    show g.1 (Pi.single j c) = Pi.single j c
    rw [h2, map_smul, h1]
  have hspan' : ∀ j : Idx m, ∃ L : List (Fin D.n), (L.map P.pts).sum = Pi.single j 1 := by
    intro j
    obtain ⟨s, -, hs⟩ := hspanChk j
    exact ⟨((List.range k).filter fun j => s.testBit j).map b, by rw [List.map_map]; exact hs⟩
  have hinj : Function.Injective P.rho := P.rho_injective hspan'
  have hO : Nat.card (Orth m) ≤ ∏ i ∈ Finset.range k, (cand P b i).card :=
    card_le_prod_chain P.rho k b (cand P b) (fun i _ g hg => rho_mem_cand P b i g hg) hbase
  let R : Subgroup (Perm (Fin D.n)) := P.rho.range
  have hRcard : Nat.card R = Nat.card (Orth m) := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm
  let A' : Perm (Fin D.n) := P.rho a
  let B' : Perm (Fin D.n) := P.rho bb
  let Gp : Subgroup (Perm (Fin D.n)) := Subgroup.closure {A', B'}
  have hGpR : Gp ≤ R := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨a, rfl⟩
    · exact ⟨bb, rfl⟩
  have G : GenFacts D Gp A' B' :=
    ⟨hmn, rfl, hCA _ hra, hCAi _ (fun i => by
      show (P.rho a)⁻¹ (αA i) = i
      rw [← hra i]; exact Equiv.symm_apply_apply _ _), hCB _ hrb, hCBi _ (fun i => by
      show (P.rho bb)⁻¹ (αB i) = i
      rw [← hrb i]; exact Equiv.symm_apply_apply _ _)⟩
  have hGle : Nat.card Gp ≤ D.order :=
    le_trans (Subgroup.card_le_of_le hGpR) (by rw [hRcard]; exact le_trans hO hprod)
  have F : GpFacts D Gp A' B' := GpFacts.ofDecomp G hdec hGle
  have hGpR' : Gp = R := Subgroup.eq_of_le_of_card_ge hGpR (by
    rw [F.card, hRcard]; exact le_trans hO hprod)
  -- the parity homomorphism on `Gp`
  let ε0 := CFSG.RankThree.OrthogonalInvolutions.dicksonHom (qs2 m) (nd m)
  let e : Orth m ≃* R := MonoidHom.ofInjective hinj
  let ι : Gp →* R := Subgroup.inclusion hGpR
  let ε : Gp →* Multiplicative (ZMod 2) := ε0.comp (e.symm.toMonoidHom.comp ι)
  have hAG : A' ∈ Gp := Subgroup.subset_closure (by simp)
  have hBG : B' ∈ Gp := Subgroup.subset_closure (by simp)
  have hεe : ∀ g : Orth m, ∀ hg : P.rho g ∈ Gp, ε ⟨P.rho g, hg⟩ = ε0 g := by
    intro g hg
    show ε0 (e.symm ⟨P.rho g, _⟩) = ε0 g
    congr 1
    apply e.injective
    rw [MulEquiv.apply_symm_apply]; rfl
  have hk : ∀ X Y : Orth m, ε0 ⁅X, Y⁆ = 1 := fun X Y => by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]; exact mul_comm _ _
  have hεa : ε ⟨A', hAG⟩ = 1 := by
    rw [hεe a hAG, map_mul, hk, hk, mul_one]
  have hεb : ε ⟨B', hBG⟩ = Multiplicative.ofAdd 1 := by
    rw [hεe bb hBG]; exact dickson_trv hu
  have key := ore_of_certs_sub F ε hAG hBG hεa hεb hlab hcov hTs hfx hrep hsum hpar hcls hpair
  refine Set.eq_univ_of_forall fun h => ?_
  let o : Orth m := ⟨h.1, hHO h.2⟩
  have hmem : P.rho o ∈ Gp := by rw [hGpR']; exact ⟨o, rfl⟩
  have hεo : ε ⟨P.rho o, hmem⟩ = 1 := by
    rw [hεe o hmem]; exact (dickson_eq_one_iff m hm o).2 h.2
  obtain ⟨x, y, hx, hy, hxy⟩ := key _ hεo
  have hxR : x.1 ∈ R := by rw [← hGpR']; exact x.2
  have hyR : y.1 ∈ R := by rw [← hGpR']; exact y.2
  obtain ⟨x0, hx0⟩ := hxR
  obtain ⟨y0, hy0⟩ := hyR
  have hx1 : ε0 x0 = 1 := by
    have := hεe x0 (by rw [hx0]; exact x.2)
    rw [← this]; convert hx using 2; exact Subtype.ext hx0
  have hy1 : ε0 y0 = 1 := by
    have := hεe y0 (by rw [hy0]; exact y.2)
    rw [← this]; convert hy using 2; exact Subtype.ext hy0
  have key2 : P.rho ⁅x0, y0⁆ = P.rho o := by
    rw [map_commutatorElement, hx0, hy0]
    exact congrArg Subtype.val hxy
  have key3 : ⁅x0, y0⁆ = o := hinj key2
  refine ⟨⟨x0.1, (dickson_eq_one_iff m hm x0).1 hx1⟩, ⟨y0.1, (dickson_eq_one_iff m hm y0).1 hy1⟩, ?_⟩
  apply Subtype.ext
  have := congrArg (fun z : Orth m => z.1) key3
  exact this

end CFSG.LeanEval.Ore.OmM2
