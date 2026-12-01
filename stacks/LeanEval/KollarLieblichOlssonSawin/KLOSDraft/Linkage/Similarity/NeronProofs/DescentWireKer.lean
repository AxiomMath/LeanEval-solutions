module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.DescentWire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.Ker

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# 8.4.7 from NTD, with the kernel statement  (`relations_and_ker_of_ntd`)

Sibling of `relations_of_base_points_of_ntd`: the same infinite set `N`, and in addition the kernel of
`Cl(S) → Pic(C_u)` is controlled by the classes of the `B_j` (used for 8.5.12).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

-- Slow steps: the big `haveI`/`letI` block after `exists_pencilModel` and the `smul_smul` rewrite chain.
set_option maxHeartbeats 400000 in
/-- **Corollary 8.4.7 from NTD, with kernel.**  The statement of `KLOS.relations_of_base_points`, together with: for `u ∈ N`, a class `y ∈ Pic V` restricting to `0` on `C_u` is, up to a multiple, a combination `Σ m_j [B_j]` of the classes of the `B_j` with `Σ_j m_j m_ij = 0`. -/
theorem relations_and_ker_of_ntd (hS : NPVar S K gS) [IsIntegral S] [IsLocallyNoetherian S] [IsNoetherian S]
    (hdim : topologicalKrullDim S = 2) (L : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (s₀ s₁ : Γ(L, ⊤))
    (r : ℕ) (p : Fin r → S) (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
    (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
    (V : S.Opens) [IsIntegral V.toScheme] [IsLocallyNoetherian V.toScheme] (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
    (G : Set K) (hGcof : Gᶜ.Finite)
    (hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι ≫ gS) ∧
      Set.range (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι ⊆ V)
    (J : Type) [Fintype J] (B : J → CodimOne S)
    (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
    (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
    (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS)) :
    ∃ N : Set K, N.Infinite ∧ ∀ u ∈ N, ∃ hu : u ∈ G,
      haveI := (hG u hu).1
      haveI := (hG u hu).2.1
      (∀ (a : Fin r → ℤ) (pu : Fin r → CodimOne (pencilMember L s₀ s₁ u gS)),
          (∀ i, (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι
            (pu i).1 = p i) →
          ((∃ q : ℕ, 0 < q ∧
            (q : ℤ) • ∑ i, a i • ptClass (pu i) ∈
              ImCl V (IsOpenImmersion.lift V.ι
                (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι
                (by rw [Scheme.Opens.range_ι]; exact (hG u hu).2.2.2)))
            ↔ ∃ b : J → ℚ, ∀ i, (a i : ℚ) =
              ∑ j, ((intersMult (Stacks.Chow.zeroSchemeOfSection S L
                (pencilSec L s₀ s₁ u gS)).subschemeι (pu i).1 (B j).1).toNat : ℚ) * b j)) ∧
      (∀ (pu : Fin r → CodimOne (pencilMember L s₀ s₁ u gS)),
        (∀ i, (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι
          (pu i).1 = p i) →
        ∀ y : V.toScheme.picardGroup,
        pullbackPicardHom (IsOpenImmersion.lift V.ι
          (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι
          (by rw [Scheme.Opens.range_ι]; exact (hG u hu).2.2.2)) y = 0 →
        ∃ n : ℕ, 0 < n ∧ ∃ m : J → ℤ, (∀ i, ∑ j, m j * ((intersMult (Stacks.Chow.zeroSchemeOfSection S L
            (pencilSec L s₀ s₁ u gS)).subschemeι (pu i).1 (B j).1).toNat : ℤ) = 0) ∧
          (n : ℤ) • picardToWeilDivisorClassGroup V.toScheme y = ∑ j, m j • divClassV V (B j)) := by
  obtain ⟨P⟩ := exists_pencilModel hS hdim L s₀ s₁ r p hp hpc hbase V hV G hGcof hG J B hBsub
    hBcomp hBirr
  letI := P.instField
  letI := P.instAlg
  haveI := P.instChar
  have hinf : {u : RatPt (P.j ≫ P1.toSpec P.k) |
      KLOS.Descent.SpecKerTorsionK (P.j ≫ P1.toSpec P.k) P.π u K}.Infinite :=
    KLOS.Descent.neron_torsion_descent P.fg K P.setting
  refine ⟨P.par '' {u | KLOS.Descent.SpecKerTorsionK (P.j ≫ P1.toSpec P.k) P.π u K},
    hinf.image P.par_injective.injOn, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨P.par_mem u, ?_, ?_⟩
  · intro a pu hpu
    haveI hI := (hG _ (P.par_mem u)).1
    haveI hN := (hG _ (P.par_mem u)).2.1
    haveI hSm := (hG _ (P.par_mem u)).2.2.1
    haveI : IsNormal (Spec (.of K)) :=
      isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed K)
    haveI hSm' : Smooth ((pencilZ L s₀ s₁ (P.par u) gS).subschemeι ≫ gS) :=
      SmoothOfRelativeDimension.smooth 1 _
    haveI : IsNormal (pencilMember L s₀ s₁ (P.par u) gS) :=
      isNormal_of_smooth ((pencilZ L s₀ s₁ (P.par u) gS).subschemeι ≫ gS)
    set jC := memberToV L s₀ s₁ V (P.par u) (hG _ (P.par_mem u)).2.2.2 with hjC
    have hresπ : ∀ y, pullbackPicardHom (P.ψ u) (pullbackPicardHom P.π₁ y) =
        pullbackPicardHom jC y := fun y => by
      rw [← pullbackPicardHom_comp_apply, P.ψ_π₁]
    have hinj : ∀ x, pullbackPicardHom (P.ψ u) x = 0 →
        pullbackPicardHom (KLOS.Descent.fibreKι (P.j ≫ P1.toSpec P.k) P.π u.1 u.2 K) x = 0 := by
      intro x hx
      obtain ⟨e, he⟩ := P.ψ_fibre u
      rw [he] at hx
      exact pullbackPicardHom_eq_zero_of_iso e _ x hx
    have hpc := P.point_class u pu hpu
    have hMe := P.M_eq u pu hpu
    obtain ⟨φW, hφW⟩ : ∃ φW : (pencilMember L s₀ s₁ (P.par u) gS).picardGroup →+
        weilDivisorClassGroup (pencilMember L s₀ s₁ (P.par u) gS),
        φW = picardToWeilDivisorClassGroup (pencilMember L s₀ s₁ (P.par u) gS) :=
      ⟨picardToWeilDivisorClassGroup (pencilMember L s₀ s₁ (P.par u) gS), rfl⟩
    have hφinj : Function.Injective φW :=
      hφW ▸ picardToWeilDivisorClassGroup_injective (pencilMember L s₀ s₁ (P.par u) gS)
    have hpc' : ∀ i, φW (pullbackPicardHom (P.ψ u) (P.E i)) = ptClass (pu i) :=
      fun i => hφW ▸ hpc i
    constructor
    · rintro ⟨q, hq, y, hy⟩
      have hy' : φW (pullbackPicardHom jC y) = (q : ℤ) • ∑ i, a i • ptClass (pu i) := hφW ▸ hy
      have hx0 : pullbackPicardHom (P.ψ u) ((q : ℤ) • ∑ i, a i • P.E i -
          pullbackPicardHom P.π₁ y) = 0 := by
        have h0 : φW (pullbackPicardHom (P.ψ u) ((q : ℤ) • ∑ i, a i • P.E i -
              pullbackPicardHom P.π₁ y)) = 0 := by
          have hsum : φW (pullbackPicardHom (P.ψ u) (∑ i, a i • P.E i)) =
              ∑ i, a i • ptClass (pu i) := by
            rw [pb_sum, map_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [pb_zsmul, map_zsmul, hpc']
          rw [pb_sub, map_sub, pb_zsmul, map_zsmul, hsum, hresπ, hy', sub_self]
        exact hφinj (h0.trans (map_zero _).symm)
      have htor := hu _ (hinj _ hx0)
      obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 htor
      have key : pullbackPicardHom P.π₁ ((-(n : ℤ)) • y) + ∑ i, ((n : ℤ) * q * a i) • P.E i = 0 := by
        have h1 : (n : ℤ) • ((q : ℤ) • ∑ i, a i • P.E i - pullbackPicardHom P.π₁ y) = 0 := by
          rw [natCast_zsmul]; exact hnx
        have e : ∑ i, ((n : ℤ) * q * a i) • P.E i = (n : ℤ) • ((q : ℤ) • ∑ i, a i • P.E i) := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, mul_assoc]
        have e2 : (-(n : ℤ)) • pullbackPicardHom P.π₁ y + (n : ℤ) • ((q : ℤ) • ∑ i, a i • P.E i) =
            (n : ℤ) • ((q : ℤ) • ∑ i, a i • P.E i - pullbackPicardHom P.π₁ y) := by
          rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
        rw [pb_zsmul, e, e2, h1]
      obtain ⟨nn, hnn⟩ := P.rel_complete _ _ key
      refine ⟨fun j => (nn j : ℚ) / ((n : ℚ) * q), fun i => ?_⟩
      have hnq : (n : ℚ) * q ≠ 0 := by positivity
      have h2 : ((n : ℚ) * q * a i) = ∑ j, (nn j : ℚ) * (P.M i j : ℚ) := by
        exact_mod_cast hnn i
      have h3 : ∀ j, ((intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat : ℚ)
          = (P.M i j : ℚ) := fun j => by rw [hMe i j]
      simp only [h3]
      calc (a i : ℚ) = ((n : ℚ) * q * a i) / ((n : ℚ) * q) := by field_simp
        _ = (∑ j, (nn j : ℚ) * (P.M i j : ℚ)) / ((n : ℚ) * q) := by rw [h2]
        _ = _ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
    · rintro ⟨b, hb⟩
      obtain ⟨d, hd, hdb⟩ := exists_common_den b
      choose nn hnn using hdb
      obtain ⟨yj, hyj⟩ := Classical.axiomOfChoice P.rel
      refine ⟨d, hd, ∑ j, nn j • yj j, ?_⟩
      have h3 : ∀ i j, ((intersMult (pencilZ L s₀ s₁ (P.par u) gS).subschemeι (pu i).1 (B j).1).toNat : ℚ)
          = (P.M i j : ℚ) := fun i j => by rw [hMe i j]
      have hint : ∀ i, (d : ℤ) * a i = ∑ j, nn j * (P.M i j : ℤ) := fun i => by
        have : ((d : ℤ) * a i : ℚ) = ∑ j, (nn j : ℚ) * (P.M i j : ℚ) := by
          rw [hb i]
          simp only [h3, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hnn j]; push_cast; ring
        exact_mod_cast this
      have hy : pullbackPicardHom P.π₁ (∑ j, nn j • yj j) = ∑ i, ((d : ℤ) * a i) • P.E i := by
        rw [pb_sum]
        have hz : ∀ j, pullbackPicardHom P.π₁ (nn j • yj j) =
            ∑ i, ((nn j * P.M i j : ℤ)) • P.E i := fun j => by
          rw [pb_zsmul, hyj, zs_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← natCast_zsmul, smul_smul]
        rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, ← hint i]
      have hgoal : φW (pullbackPicardHom jC (∑ j, nn j • yj j)) =
          (d : ℤ) • ∑ i, a i • ptClass (pu i) := by
        rw [← hresπ, hy, pb_sum, map_sum, zs_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [pb_zsmul, map_zsmul, hpc', smul_smul]
      exact hφW ▸ hgoal
  · intro pu hpu y hy
    haveI hI := (hG _ (P.par_mem u)).1
    haveI hN := (hG _ (P.par_mem u)).2.1
    have hresπ : pullbackPicardHom (P.ψ u) (pullbackPicardHom P.π₁ y) =
        pullbackPicardHom (memberToV L s₀ s₁ V (P.par u) (hG _ (P.par_mem u)).2.2.2) y := by
      rw [← pullbackPicardHom_comp_apply, P.ψ_π₁]
    have hx0 : pullbackPicardHom (P.ψ u) (pullbackPicardHom P.π₁ y) = 0 := by
      rw [hresπ]; exact hy
    have hinj : ∀ x, pullbackPicardHom (P.ψ u) x = 0 →
        pullbackPicardHom (KLOS.Descent.fibreKι (P.j ≫ P1.toSpec P.k) P.π u.1 u.2 K) x = 0 := by
      intro x hx
      obtain ⟨e, he⟩ := P.ψ_fibre u
      rw [he] at hx
      exact pullbackPicardHom_eq_zero_of_iso e _ x hx
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hu _ (hinj _ hx0))
    obtain ⟨N, hN, m, hm, hmy⟩ := PencilModel.ker_pull hS hdim L s₀ s₁ r p hp hpc hbase V hV G hGcof hG J B
      hBsub hBcomp hBirr P (n • y) ((map_nsmul _ _ _).trans hnx)
    refine ⟨N * n, Nat.mul_pos hN hn, m, fun i => ?_, ?_⟩
    · have := hm i
      simpa [P.M_eq u pu hpu] using this
    · rw [smul_smul] at hmy
      exact ((natCast_zsmul _ (N * n)).trans
        (map_nsmul (picardToWeilDivisorClassGroup V.toScheme) (N * n) y).symm).trans hmy

end

end KLOS.Lsim

end
