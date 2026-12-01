module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.GenericAvoid

set_option maxSynthPendingDepth 3

/-!
# The generic part of the step of `ci_generic_good` (`ciSet_step_generic`)

For `σ = Z_j` satisfying the set-level clauses `CISetGood j σ`, a general section `t` of `A^m` gives
`σ ∩ Z(t)` satisfying `CISetGood (j+1)`: `generic_inter_irreducible` (for `σ` and `closure {x} ∩ σ`)
plus avoidance of the generic points of the components of `Sing X ∩ σ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.CIA

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem isGenericSet_image_equiv {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (e : V ≃ₗ[k] W) {U : Set V} (h : IsGenericSet (k := k) U) :
    IsGenericSet (k := k) (e '' U) := by
  obtain ⟨n, b, P, hP, hU⟩ := h
  refine ⟨n, b.map e, P, hP, fun w hw => ?_⟩
  refine ⟨e.symm w, hU _ ?_, e.apply_symm_apply w⟩
  simpa [Module.Basis.map_repr] using hw

/-- Genericity in the complete system `⊤ ⊆ Γ(X, L)` is genericity in `Γ(X, L)`. -/
theorem isGenericSec_of_top (L : X.Modules) (P : Γ(L, ⊤) → Prop)
    (h : IsGenericSet (k := k)
      {s : (⊤ : Submodule k (Stacks.Bertini.globalSections k f L)) | P (s.1 : Γ(L, ⊤))}) :
    IsGenericSec f L {t | P t} := by
  have := isGenericSet_image_equiv (Submodule.topEquiv (R := k)
    (M := Stacks.Bertini.globalSections k f L)) h
  have hset : (Submodule.topEquiv (R := k) (M := Stacks.Bertini.globalSections k f L) ''
      {s | P (s.1 : Γ(L, ⊤))}) = {t : Stacks.Bertini.globalSections k f L | P t} := by
    ext t
    simp only [Set.mem_image, Set.mem_setOf_eq]
    exact ⟨fun ⟨u, hu, hut⟩ => hut ▸ hu, fun ht => ⟨⟨t, trivial⟩, ht, rfl⟩⟩
  rw [hset] at this
  exact this

theorem wb_pred (a : WithBot ℕ∞) (e : ℕ)
    (h : a + ((1 : ℕ∞) : WithBot ℕ∞) = (((e + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    a = ((e : ℕ∞) : WithBot ℕ∞) := by
  induction a with
  | bot => rw [WithBot.bot_add] at h; exact absurd h WithBot.bot_ne_coe
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => norm_cast at h
    | coe a =>
      norm_cast at h ⊢
      omega

theorem coheight_succ_le {η x : X} (h : η ⤳ x) (hne : η ≠ x) {e : ℕ∞} (hη : e ≤ coheight η) :
    e + 1 ≤ coheight x := by
  have hle : x ≤ η := h
  have hlt : x < η := lt_of_le_not_ge hle
    (fun h' => hne (Specializes.antisymm h (h' : x ⤳ η)).eq)
  exact (by gcongr : e + 1 ≤ coheight η + 1).trans (Order.coheight_add_one_le hlt)

theorem isClosed_zeroSetOf (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (t : Γ(L, ⊤)) : IsClosed (zeroSetOf L t) := by
  rw [← Gen.zeroLocus_eq_zeroSetOf']
  exact (Stacks.Chow.zeroSchemeOfSection X L t).support.isClosed

theorem isClosed_nonReg [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) :
    IsClosed {p : X | ¬ IsRegPt p} := by
  have := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hJ := Scheme.isJ2_of_locallyOfFiniteType_over_field k f
  exact (hJ.isOpen_regularLocus (𝟙 X)).isClosed_compl

theorem wb_two_le {e : ℕ} (h : 2 ≤ e) : (2 : WithBot ℕ∞) ≤ (((e : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have : (2 : ℕ∞) ≤ (e : ℕ∞) := by exact_mod_cast h
  exact WithBot.coe_le_coe.2 this

theorem wb_three_le {e : ℕ} (h : 3 ≤ e) : (3 : WithBot ℕ∞) ≤ (((e : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have : (3 : ℕ∞) ≤ (e : ℕ∞) := by exact_mod_cast h
  exact WithBot.coe_le_coe.2 this

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **Generic part of the step** (see the module docstring). -/
theorem ciSet_step_generic (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (a : ℕ) (ha : 0 < a)
    (hAa : IsVeryAmpleModule f (tpow X A a)) (c : ℕ) (hcn : c + 2 ≤ n)
    (xs : Finset (CodimOne X)) (j : ℕ) (hj : j < c) (σ : Set X) (hσ : CISetGood n xs j σ)
    (m : ℕ) (hm : 2 * a ≤ m ∧ a ∣ m ∧ GG A m) :
    IsGenericSec f (tpow X A m)
      {t | CISetGood n xs (j + 1) (σ ∩ zeroSetOf (tpow X A m) t)} := by
  haveI := hX.charZero
  haveI := hX.isProper
  haveI : Infinite k := inferInstance
  obtain ⟨hcl, hirr, hdim, hsing, hxs⟩ := hσ
  have hm1 : 1 ≤ m := by omega
  haveI hinv : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A m) := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X A m) := inferInstance
  have hL : Scheme.Modules.IsAmple X (tpow X A m) := isAmple_tpow A hA hm1
  haveI hFD : FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X A m)) :=
    Serre.finiteDimensional_globalSections_invertible f _
  let V : Bertini.LinSys f (tpow X A m) := ⊤
  have hV : Bertini.IsBaseFree (L := tpow X A m) V := fun x => by
    obtain ⟨s, hs⟩ := hm.2.2 x
    refine ⟨s, trivial, ?_⟩
    rw [Gen.zeroLocus_eq_zeroSetOf']
    simpa [zeroSetOf] using hs
  have hn3 : 3 ≤ n - j := by omega
  -- (a) σ ∩ Z(t)
  have g1 := generic_inter_irreducible hX σ hcl hirr
    (by rw [hdim]; exact wb_two_le (by omega)) (tpow X A m) hL V hV
  obtain ⟨e, he⟩ : ∃ e, n - j = e + 1 + 1 := ⟨n - j - 2, by omega⟩
  have he1 : 1 ≤ e := by omega
  rw [he] at hdim
  -- dimension bookkeeping
  have hd1 : ∀ T : Set X, topologicalKrullDim ↥T + 1 = topologicalKrullDim ↥σ →
      topologicalKrullDim ↥T = (((e + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := fun T h => by
    rw [hdim] at h
    exact wb_pred _ _ (by rwa [← WithBot.coe_one] at h)
  have hd0 : ∀ T : Set X, topologicalKrullDim ↥T + 1 = (((e + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) →
      topologicalKrullDim ↥T = (((e : ℕ) : ℕ∞) : WithBot ℕ∞) := fun T h =>
    wb_pred _ _ (by rwa [← WithBot.coe_one] at h)
  -- generic set for σ
  have G1 : IsGenericSec f (tpow X A m) {t | (σ ∩ zeroSetOf (tpow X A m) t).Nonempty ∧ IsIrreducible (σ ∩ zeroSetOf (tpow X A m) t) ∧
      topologicalKrullDim ↥(σ ∩ zeroSetOf (tpow X A m) t) = (((e + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)} :=
    isGenericSec_of_top (tpow X A m) _ (KLOS.Lefschetz.IsGenericSet.mono g1 fun t ht => ⟨ht.1, ht.2.1, hd1 _ (ht.2.2.trans (by rw [hdim]))⟩)
  -- generic sets for the `closure {x} ∩ σ`
  have Gx : ∀ x ∈ xs, IsGenericSec f (tpow X A m) {t | (closure {x.1} ∩ σ ∩ zeroSetOf (tpow X A m) t).Nonempty ∧
      IsIrreducible (closure {x.1} ∩ σ ∩ zeroSetOf (tpow X A m) t) ∧
      topologicalKrullDim ↥(closure {x.1} ∩ σ ∩ zeroSetOf (tpow X A m) t) = (((e : ℕ) : ℕ∞) : WithBot ℕ∞)} := by
    intro x hx
    obtain ⟨-, hxirr, hxdim⟩ := hxs x hx
    have hxd := hd1 _ hxdim
    have g := generic_inter_irreducible hX (closure {x.1} ∩ σ) (isClosed_closure.inter hcl) hxirr
      (by rw [hxd]; exact wb_two_le (by omega)) (tpow X A m) hL V hV
    refine isGenericSec_of_top (tpow X A m) _ (KLOS.Lefschetz.IsGenericSet.mono g fun t ht => ⟨ht.1, ht.2.1, ?_⟩)
    exact hd0 _ (ht.2.2.trans hxd)
  -- avoiding the generic points of the components of `Sing X ∩ σ`
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨Tf, hTfS, hTfcov⟩ := exists_finset_generic_cover (σ ∩ {p : X | ¬ IsRegPt p})
    (hcl.inter (isClosed_nonReg hX))
  letI := kModule f (tpow X A m)
  haveI : FiniteDimensional k Γ((tpow X A m), ⊤) := hFD
  have hW : ∀ η : X, IsGenericSet (k := k) (((Lsim.zeroAt f (tpow X A m) η : Submodule k Γ((tpow X A m), ⊤)) : Set Γ((tpow X A m), ⊤))ᶜ) :=
    fun η => by
    refine isGenericSet_compl_of_ne_top _ fun htop => ?_
    obtain ⟨s, hs⟩ := hm.2.2 η
    have : s ∈ Lsim.zeroAt f (tpow X A m) η := htop ▸ Submodule.mem_top
    exact this hs
  have Gav : IsGenericSec f (tpow X A m) (⋂ η ∈ Tf, (((Lsim.zeroAt f (tpow X A m) η : Submodule k Γ((tpow X A m), ⊤)) : Set Γ((tpow X A m), ⊤))ᶜ)) :=
    isGenericSet_biInter_finset Tf _ fun η _ => hW η
  have Gxs : IsGenericSec f (tpow X A m) (⋂ x ∈ xs, {t | (closure {x.1} ∩ σ ∩ zeroSetOf (tpow X A m) t).Nonempty ∧
      IsIrreducible (closure {x.1} ∩ σ ∩ zeroSetOf (tpow X A m) t) ∧
      topologicalKrullDim ↥(closure {x.1} ∩ σ ∩ zeroSetOf (tpow X A m) t) = (((e : ℕ) : ℕ∞) : WithBot ℕ∞)}) :=
    isGenericSet_biInter_finset xs _ fun x hx => Gx x hx
  refine KLOS.Lefschetz.IsGenericSet.mono (KLOS.Lefschetz.IsGenericSet.inter
    (KLOS.Lefschetz.IsGenericSet.inter G1 Gxs) Gav) ?_
  rintro t ⟨⟨⟨hne, hirr', hdim'⟩, hxt⟩, hav⟩
  have hset : ∀ T : Set X, T ∩ (σ ∩ zeroSetOf (tpow X A m) t) = T ∩ σ ∩ zeroSetOf (tpow X A m) t :=
    fun T => (Set.inter_assoc _ _ _).symm
  refine ⟨hcl.inter (isClosed_zeroSetOf _ t), hirr', ?_, ?_, ?_⟩
  · have : n - (j + 1) = e + 1 := by omega
    rw [this]; exact hdim'
  · intro p hp hnr
    obtain ⟨η, hη, hηp⟩ := hTfcov p ⟨hp.1, hnr⟩
    have hηS := hTfS η hη
    have hcη := hsing η hηS.1 hηS.2
    have hηZ : η ∉ zeroSetOf (tpow X A m) t := Set.mem_iInter₂.1 hav η hη
    have hne : η ≠ p := fun h => hηZ (h ▸ hp.2)
    have := coheight_succ_le hηp hne hcη
    convert this using 1
    push_cast
    ring
  · intro x hx
    obtain ⟨hn', hi', hd'⟩ := Set.mem_iInter₂.1 hxt x hx
    rw [hset]
    refine ⟨hn', hi', ?_⟩
    rw [hd', hdim']
    exact_mod_cast rfl

end KLOS.Ji.CIA

end
