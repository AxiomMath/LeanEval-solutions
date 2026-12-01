module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurface
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilFinal

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `pencil_infinite_aux`: the geometric heart of book 8.5.12

Same statement as `KLOS.Lsim.Dense.pencil_infinite` (Facts.lean), proved from the lemmas of the
`Pencil*` files:

1. `ci_good_surfaces` (PencilCi): `a₀, M`, dense `T₀` of `s'` with a good model `ι : Zs ⟶ X`;
2. `restrict_surj` (PencilRestrict): `M₁` with `Γ(X, A^{m₁}) → Γ(Zs, ι^* A^{m₁})` onto, uniformly;
3. `surface_pencil_uniform` (PencilSurface): `a₁`, `M₂`, dense `T₁ ⊆ T₀` such that `SurfacePencil`
   holds for `s' ∈ T₁` (σ' and generic τ' with `PencilData`: book step (3), G5, G6);
4. `isGeneric_preimage` (PencilGeneric): lift the generic set of `τ'` to a generic set of `τ`;
5. `good_infinite` (PencilFinal; via `pencil_detects` = 8.4.7 + 8.5.11 on `Zs`,
   `detects_transfer` = 8.5.9 type step): the set of good `u` is infinite.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

namespace Dense

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- Global sections of a power of an invertible sheaf on an `NPVar` are finite dimensional. -/
theorem finiteDimensional_Γ' (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X A m)) := by
  haveI := hX.isProper
  have : (tpow X A m).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
    (tpow X A m)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

theorem finiteDimensional_Γ (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    letI := kModule f (tpow X A m); FiniteDimensional k Γ(tpow X A m, ⊤) :=
  finiteDimensional_Γ' hX A m

/-- **Leaf A (8.5.12, geometric heart)** -- proved from the `Pencil*` lemmas; same statement as
`KLOS.Lsim.Dense.pencil_infinite`. -/
theorem pencil_infinite_aux (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X)) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m' : Fin c → ℕ, (∀ i, M ≤ m' i ∧ a ∣ m' i) →
      ∃ M₁ : ℕ, ∀ m₁ : ℕ, M₁ ≤ m₁ → a ∣ m₁ →
      ∃ T : Set (∀ j, Γ(tpow X A (m' j), ⊤)),
        IsZDense f (fun j : Fin c => tpow X A (m' j)) T ∧
        ∀ s' ∈ T, ∃ σ : Γ(tpow X A m₁, ⊤),
          ∃ G : Set (∀ _ : Fin 1, Γ(tpow X A m₁, ⊤)),
            IsGeneric f (fun _ : Fin 1 => tpow X A m₁) G ∧
            ∀ τ ∈ G, {u : k | consSec A m₁ m' (σ + algebraMapΓ f u • τ 0) s' ∈
                GoodSet f A m₁ m' xs}.Infinite := by
  haveI : Infinite k := by haveI := hX.charZero; infer_instance
  obtain ⟨a₀, ha₀, M, hci⟩ := ci_good_surfaces hX n hn hn3 A hA c hc xs
  obtain ⟨a₁, ha₁, N, hunif⟩ := surface_pencil_uniform hX n hn hn3 A hA c hc xs
  refine ⟨a₀ * a₁, Nat.mul_pos ha₀ ha₁, max M N, fun m' hm' => ?_⟩
  have hm0 : ∀ i, M ≤ m' i ∧ a₀ ∣ m' i := fun i =>
    ⟨(le_max_left _ _).trans (hm' i).1, dvd_trans (dvd_mul_right a₀ a₁) (hm' i).2⟩
  obtain ⟨M₀, hM₀⟩ := restrict_surj hX n hn A hA c hc m'
  obtain ⟨M₂, T₁, hT₁sub, hT₁, hT₁pen⟩ :=
    hunif m' (fun j => (le_max_right _ _).trans (hm' j).1) {s' | GoodCI f A xs m' s'}
      (hci m' hm0) (fun s' hs' => hs')
  refine ⟨max M₀ M₂, fun m₁ hm₁ ha => ?_⟩
  refine ⟨T₁, hT₁, fun s' hs' => ?_⟩
  obtain ⟨Zs, hZi, hZn, ι, hZc, hwit⟩ := hT₁sub hs'
  have hpen := hT₁pen s' hs' Zs ι hwit m₁ (le_trans (le_max_right _ _) hm₁)
    (dvd_trans (dvd_mul_left a₁ a₀) ha)
  have hsurj := hM₀ xs s' Zs ι hwit m₁ (le_trans (le_max_left _ _) hm₁)
  obtain ⟨σ', G', hG', hpg⟩ := hpen
  obtain ⟨σ, rfl⟩ := hsurj σ'
  refine ⟨σ, {τ | (fun _ => resSec ι (tpow X A m₁) (τ 0)) ∈ G'}, ?_, fun τ hτ => ?_⟩
  · exact isGeneric_preimage f (ι ≫ f) (tpow X A m₁) (resMod ι A m₁)
      (finiteDimensional_Γ hX A m₁)
      (AddMonoidHom.mk' (resSec ι (tpow X A m₁)) (resSec_add ι _))
      (fun u s => resSec_algebraMap_smul f ι _ u s)
      hsurj
      G' hG'
  · choose wx hwx using fun x : xs => hwit.curve x.1 x.2
    obtain ⟨d₀, P, hP⟩ := hpg (fun _ => resSec ι (tpow X A m₁) (τ 0)) hτ wx hwx
    exact good_infinite hX n hn A hc xs m' s' ι hwit m₁ σ (τ 0) wx hwx d₀ P hP

end Dense

end KLOS.Lsim

end
