module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIPoly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIPowIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDensePre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Lefschetz
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIVeryAmple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Assembly of `Lsim.ci_generic_good` (book 8.5.10, geometric part)

The inductive invariant is a predicate on the *set* `σ = Z_j = ⋂_{i<j} Z(sᵢ) ⊆ X` (the scheme
structure on `Z_j` is existentially hidden in `CICore`), so the induction is a pure fibred-density
statement (`isZDense_chain`) in which the `j`-th section is chosen densely given `Z_j`.

* `isZDense_cons`, `isZDense_chain`: pure algebra.
* `CISetGood j σ`: set-level clauses (irreducible, dimension, `D_x ∩ σ`, `Sing X ∩ σ` far in `X`);
  they hold for a *generic* next section (`ciSet_step_generic`, from `generic_inter_irreducible`).
* `CICore σ`: `σ` is the image of an `NPVar` closed subscheme with `LefschetzGoodAux`; the next one
  holds for a *dense* set of sections (`ciCore_step`, Ji's Lefschetz theorem on `Z_j`).
* `ciGood_step`: generic ∩ dense is dense.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.CIA

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-! ### Pure algebra: fibred density -/

section Algebra

variable {f : X ⟶ Spec (.of k)}

/-- **Fibred density, one step.** If `S₁` is dense in the first factor and for each `t ∈ S₁` the
fibre `{s' | (t, s') ∈ S}` is dense in the product of the remaining factors, then `S` is dense. -/
theorem isZDense_cons {c : ℕ} (M : Fin (c + 1) → X.Modules) (S : Set (∀ i, Γ(M i, ⊤)))
    (S₁ : Set Γ(M 0, ⊤)) (hS₁ : IsDenseSec f (M 0) S₁)
    (hfib : ∀ t ∈ S₁, Lsim.IsZDense f (fun i : Fin c => M i.succ)
      {s' | (Fin.cons (α := fun i => Γ(M i, ⊤)) t s' : ∀ i, Γ(M i, ⊤)) ∈ S}) :
    Lsim.IsZDense f M S := by
  intro n b P hP
  let e : (Σ i : Fin (c + 1), Fin (n i)) ≃ (Σ i : Fin c, Fin (n i.succ)) ⊕ Fin (n 0) :=
    { toFun := fun ij => Fin.cases (motive := fun i => Fin (n i) → _) (fun x => Sum.inr x)
        (fun i' x => Sum.inl ⟨i', x⟩) ij.1 ij.2
      invFun := Sum.elim (fun ij => ⟨ij.1.succ, ij.2⟩) (fun x => ⟨0, x⟩)
      left_inv := by
        rintro ⟨i, x⟩
        induction i using Fin.cases <;> rfl
      right_inv := by
        rintro (⟨i', x⟩ | x) <;> rfl }
  have hP' : MvPolynomial.rename e P ≠ 0 := by
    intro h
    exact hP (MvPolynomial.rename_injective e e.injective (by simpa using h))
  obtain ⟨R, hR, hRQ⟩ := exists_head _ hP'
  obtain ⟨t, ht, htR⟩ := hS₁ (n 0) (b 0) R hR
  obtain ⟨Q, hQ, hQe⟩ := hRQ _ htR
  obtain ⟨s', hs', hs'Q⟩ := hfib t ht (fun i => n i.succ) (fun i => b i.succ) Q hQ
  refine ⟨Fin.cons (α := fun i => Γ(M i, ⊤)) t s', hs', ?_⟩
  have hc : (fun ij : Σ i : Fin (c + 1), Fin (n i) =>
      letI := kModule f (M ij.1);
      (b ij.1).repr ((Fin.cons (α := fun i => Γ(M i, ⊤)) t s' : ∀ i, Γ(M i, ⊤)) ij.1) ij.2) =
      (Sum.elim (fun ij : Σ i : Fin c, Fin (n i.succ) =>
        letI := kModule f (M ij.1.succ); (b ij.1.succ).repr (s' ij.1) ij.2)
        (fun x : Fin (n 0) => letI := kModule f (M 0); (b 0).repr t x)) ∘ e := by
    funext ⟨i, x⟩
    induction i using Fin.cases <;> rfl
  rw [hc, ← MvPolynomial.eval_rename, ← hQe]
  exact hs'Q

/-- **Fibred density, iterated.**  `G j σ` says "the first `j` sections are good, with common zero
set `σ`".  If `G 0 σ` and for every `σ` with `G j σ` the set of `j`-th sections `t` with
`G (j+1) (σ ∩ Z(t))` is dense, then the set of tuples `s` with `G c (σ ∩ ⋂ Z(sᵢ))` is dense. -/
theorem isZDense_chain {c : ℕ} (M : Fin c → X.Modules) (G : ℕ → Set X → Prop)
    (hstep : ∀ (j : ℕ) (hj : j < c) (σ : Set X), G j σ →
      IsDenseSec f (M ⟨j, hj⟩) {t | G (j + 1) (σ ∩ zeroSetOf (M ⟨j, hj⟩) t)})
    (σ : Set X) (h0 : G 0 σ) :
    Lsim.IsZDense f M {s | G c (σ ∩ ciSet M s)} := by
  induction c generalizing G σ with
  | zero =>
    intro n b P hP
    refine ⟨fun i => i.elim0, ?_, ?_⟩
    · have : ciSet M (fun i : Fin 0 => i.elim0) = Set.univ := by
        simp [ciSet]
      simpa [this] using h0
    · haveI : IsEmpty (Σ i : Fin 0, Fin (n i)) := ⟨fun ij => ij.1.elim0⟩
      rw [MvPolynomial.eq_C_of_isEmpty P] at hP ⊢
      simpa using hP
  | succ c ih =>
    refine isZDense_cons M _ {t | G 1 (σ ∩ zeroSetOf (M 0) t)} (hstep 0 (by omega) σ h0) ?_
    intro t ht
    have := ih (fun i => M i.succ) (fun j => G (j + 1))
      (fun j hj σ' hσ' => hstep (j + 1) (by omega) σ' hσ') (σ ∩ zeroSetOf (M 0) t) ht
    refine Lsim.IsZDense.mono this ?_
    intro s hs
    show G (c + 1) (σ ∩ ciSet M (Fin.cons (α := fun i => Γ(M i, ⊤)) t s))
    have h : σ ∩ ciSet M (Fin.cons (α := fun i => Γ(M i, ⊤)) t s) =
        σ ∩ zeroSetOf (M 0) t ∩ ciSet (fun i : Fin c => M i.succ) s := by
      ext x
      simp [ciSet, Fin.forall_fin_succ, and_assoc]
    rw [h]
    exact hs

end Algebra


/-! ### The leaves (statements for review) -/

section Leaves

variable {f : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]


/-- (EXTERNAL; Hartshorne II.7.6 / Stacks) On a projective `k`-scheme an ample invertible sheaf has a
very ample positive power. -/
theorem exists_pow_veryAmple (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A) :
    ∃ a : ℕ, 0 < a ∧ IsVeryAmpleModule f (tpow X A a) :=
  exists_pow_veryAmple' hX A hA

/-- (Item 4 plumbing) Zero sets are transported by isomorphisms of modules. -/
theorem zeroSetOf_congr_iso {M N : X.Modules} (e : M ≅ N) (s : Γ(M, ⊤)) :
    zeroSetOf N (e.hom.app ⊤ s) = zeroSetOf M s := by
  unfold zeroSetOf
  rw [Stacks.Ample.nonvanishingLocus_congr e s]

/-- (Item 4) `Lefschetz.lefschetz_cl_hypersurface` for a linear system `V ⊇ Veronese` (the form needed
for the restricted system on `Z_j`; ampleness and base-point-freeness follow from `V ⊇ Veronese`). -/
theorem lefschetz_restricted_system [Infinite k] {Z : Scheme.{u}} {g : Z ⟶ Spec (.of k)}
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsProper g] (hZ : NPVar Z k g)
    (hdim : 3 ≤ topologicalKrullDim Z)
    (L₀ : Z.Modules) [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L₀]
    {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule Z L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k g (Stacks.Ample.tensorPowModule Z L₀ (d : ℤ))))
    (hV : Ji.ContainsVeronese g L₀ d V) :
    IsDenseSet (k := k) {s : V | LefschetzGood (Stacks.Divisors.zeroScheme Z
        (Stacks.Ample.tensorPowModule Z L₀ (d : ℤ)) (s.1 : Γ(Stacks.Ample.tensorPowModule Z L₀ (d : ℤ), ⊤))).subschemeι ∧
      NPVar (zeroLocus g (Stacks.Ample.tensorPowModule Z L₀ (d : ℤ)) s.1) k
        ((Stacks.Divisors.zeroScheme Z (Stacks.Ample.tensorPowModule Z L₀ (d : ℤ))
          (s.1 : Γ(Stacks.Ample.tensorPowModule Z L₀ (d : ℤ), ⊤))).subschemeι ≫ g)} :=
  KLOS.lefschetz_cl_hypersurface hZ hdim L₀ hV.veryAmple hd
    (isAmple_tpow_of_veryAmple' L₀ hV.veryAmple (by omega)) V hV (hV.isBasepointFree (by omega))

/-- The dimension of a closed subscheme is the dimension of its image. -/
theorem dim_range_eq {Z : Scheme.{u}} (ι : Z ⟶ X) [IsClosedImmersion ι] :
    topologicalKrullDim (Set.range ι) = topologicalKrullDim Z :=
  ((ι.isClosedEmbedding.isEmbedding.toHomeomorph).isHomeomorph.topologicalKrullDim_eq).symm

/-- **Restriction data.**  For a closed immersion `ι : Z ⟶ X` and `m = a d`, restriction of sections
`Γ(X, A^m) → Γ(Z, (A^a|_Z)^{⊗d})` is a `k`-linear map `r` whose image contains the degree-`d`
Veronese system of the embedding `Z ↪ X ↪ ℙᴺ` (`A^a` very ample on `X`), and the zero scheme of
`r t` is the intersection `Z ∩ Z(t)` (image in `X`). -/
theorem ci_restriction_data (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a : ℕ) (ha : 0 < a)
    (hAa : IsVeryAmpleModule f (tpow X A a)) (d : ℕ) (hd : 1 ≤ d) {Z : Scheme.{u}}
    (ι : Z ⟶ X) [IsClosedImmersion ι]
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))] :
    letI := kModule f (tpow X A (a * d))
    ∃ r : Γ(tpow X A (a * d), ⊤) →ₗ[k]
        Stacks.Bertini.globalSections k (ι ≫ f)
          (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ)),
      Ji.ContainsVeronese (ι ≫ f) ((Scheme.Modules.pullback ι).obj (tpow X A a)) d (LinearMap.range r) ∧
      ∀ t : Γ(tpow X A (a * d), ⊤),
        Set.range ((Stacks.Divisors.zeroScheme Z
          (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))
          ((r t : Stacks.Bertini.globalSections k (ι ≫ f)
            (Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ))) :
            Γ(Stacks.Ample.tensorPowModule Z ((Scheme.Modules.pullback ι).obj (tpow X A a)) (d : ℤ), ⊤))).subschemeι ≫ ι)
          = Set.range ι ∩ zeroSetOf (tpow X A (a * d)) t :=
  ci_restriction_data' A a ha hAa d hd ι

/-- Assembly of `CICore` for `σ ∩ Z(t)` from the Lefschetz output on `Z` (abstract zero scheme `W`). -/
theorem core_of_zero_data (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (xs : Finset (CodimOne X)) (j : ℕ) (hjn : j + 2 ≤ n) {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] (ι : Z ⟶ X) [IsClosedImmersion ι] (hgood : LefschetzGoodAux ι)
    (hNP : NPVar Z k (ι ≫ f)) (W : Z.IdealSheafData) (hlg : LefschetzGood W.subschemeι)
    (hnp : NPVar W.subscheme k (W.subschemeι ≫ ι ≫ f)) {τ : Set X}
    (hr : Set.range (W.subschemeι ≫ ι) = τ) (hcs : CISetGood n xs (j + 1) τ) :
    CICore f τ := by
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨hZ'i, hZ'n, hgood'⟩ := hlg
  obtain ⟨-, hirr, hdim', hsing', -⟩ := hcs
  have hdimZ' : topologicalKrullDim W.subscheme = ((n - (j + 1) : ℕ) : ℕ∞) := by
    rw [← dim_range_eq (W.subschemeι ≫ ι), hr]
    exact hdim'
  have hreg := reg_of_coheight hX n hn (W.subschemeι ≫ ι) (j + 1) (by omega) hdimZ'
    (by rw [hr]; exact hsing')
  haveI : CompactSpace Z := by
    haveI := hNP.isProper
    exact QuasiCompact.compactSpace_of_compactSpace (ι ≫ f)
  refine ⟨W.subscheme, hZ'i, hZ'n, W.subschemeι ≫ ι, inferInstance, hr, ?_,
    lefschetzGoodAux_comp ι W.subschemeι hgood hgood' hreg⟩
  rw [Category.assoc]
  exact hnp

/-- **Dense part of the step** (Ji's Lefschetz theorem applied to the `NPVar` `Z_j` with
`L₀ = A^a|_{Z_j}` very ample, `d = m / a ≥ 2`, and the linear system `V ⊆ Γ(Z_j, L₀^d)` = image of
`Γ(X, A^m)`, which contains the Veronese system of the embedding `Z_j ↪ X ↪ ℙᴺ`; then pull the dense
set of `V` back along the surjection `Γ(X, A^m) → V`; compose with `lefschetzGoodAux_comp`, using
`CISetGood (j+1)` clause (c) for the regularity hypothesis).  Needs `dim Z_j = n - j ≥ 3`. -/
theorem ciCore_step (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (a : ℕ) (ha : 0 < a)
    (hAa : IsVeryAmpleModule f (tpow X A a)) (c : ℕ) (hcn : c + 2 ≤ n)
    (xs : Finset (CodimOne X)) (j : ℕ) (hj : j < c) (σ : Set X) (hσ : CIGood f n xs j σ)
    (m : ℕ) (hm : 2 * a ≤ m ∧ a ∣ m ∧ GG A m) :
    IsDenseSec f (tpow X A m)
      {t | CISetGood n xs (j + 1) (σ ∩ zeroSetOf (tpow X A m) t) →
        CICore f (σ ∩ zeroSetOf (tpow X A m) t)} := by
  haveI := hX.charZero
  haveI := hX.isProper
  haveI : Infinite k := inferInstance
  haveI := isNormal_of_isNormalScheme hX.normal
  obtain ⟨hset, Z, hZi, hZn, ι, hι, hrange, hNP, hgood⟩ := hσ
  obtain ⟨d, rfl⟩ := hm.2.1
  have hd : 2 ≤ d := Nat.le_of_mul_le_mul_left (by linarith [hm.1]) ha
  have hdimZ : topologicalKrullDim Z = ((n - j : ℕ) : ℕ∞) := by
    rw [← dim_range_eq ι, hrange]; exact hset.2.2.1
  letI := kModule f (tpow X A (a * d))
  obtain ⟨r, hVer, hzs⟩ := ci_restriction_data (f := f) A a ha hAa d (by omega) ι
  haveI := hNP.isProper
  haveI := hNP.isIntegral
  haveI := hNP.isLocallyNoetherian
  have hden := lefschetz_restricted_system hNP
    (by rw [hdimZ]; exact wb_three_le (by omega)) _ hd (LinearMap.range r) hVer
  haveI inv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A (a * d)) :=
    inferInstance
  haveI : FiniteDimensional k Γ(tpow X A (a * d), ⊤) :=
    Serre.finiteDimensional_globalSections_invertible f _
  refine (isDenseSet_preimage_range r hden).mono ?_
  rintro t ⟨hlg, hnp⟩ hcs
  exact core_of_zero_data hX n hn xs j (by omega) ι hgood hNP _ hlg hnp
    ((hzs t).trans (by rw [hrange])) hcs

end Leaves

/-! ### Assembly -/

section Assembly

variable {f : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]

/-- One step of the induction: generic ∩ dense. -/
theorem ciGood_step (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (a : ℕ) (ha : 0 < a)
    (hAa : IsVeryAmpleModule f (tpow X A a)) (c : ℕ) (hcn : c + 2 ≤ n)
    (xs : Finset (CodimOne X)) (j : ℕ) (hj : j < c) (σ : Set X) (hσ : CIGood f n xs j σ)
    (m : ℕ) (hm : 2 * a ≤ m ∧ a ∣ m ∧ GG A m) :
    IsDenseSec f (tpow X A m)
      {t | CIGood f n xs (j + 1) (σ ∩ zeroSetOf (tpow X A m) t)} := by
  have hg := ciSet_step_generic hX n hn A hA a ha hAa c hcn xs j hj σ hσ.1 m hm
  have hd := ciCore_step hX n hn A hA a ha hAa c hcn xs j hj σ hσ m hm
  unfold IsGenericSec at hg
  unfold IsDenseSec at hd ⊢
  letI := kModule f (tpow X A m)
  exact (hg.isDenseSet_inter hd).mono fun t ht => ⟨ht.1, ht.2 ht.1⟩

/-- **The invariant holds on a dense set of tuples** (all hypotheses of `ci_generic_good`). -/
theorem ciGood_dense (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (a : ℕ) (ha : 0 < a)
    (hAa : IsVeryAmpleModule f (tpow X A a)) (c : ℕ) (hcn : c + 2 ≤ n)
    (xs : Finset (CodimOne X)) (m : Fin c → ℕ) (hm : ∀ i, 2 * a ≤ m i ∧ a ∣ m i ∧ GG A (m i)) :
    Lsim.IsZDense f (fun i : Fin c => tpow X A (m i))
      {s | CIGood f n xs c (Set.univ ∩ ciSet (fun i : Fin c => tpow X A (m i)) s)} :=
  isZDense_chain (f := f) (fun i : Fin c => tpow X A (m i)) (CIGood f n xs)
    (fun j hj σ hσ => ciGood_step hX n hn A hA a ha hAa c hcn xs j hj σ hσ (m ⟨j, hj⟩) (hm ⟨j, hj⟩))
    Set.univ (ciGood_zero hX n hn xs)

end Assembly

end KLOS.Ji.CIA

end
