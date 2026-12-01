module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ZeroSchemeEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Dvr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.SigmaFinite

set_option maxSynthPendingDepth 3

/-!
# Layer A: local coefficients of sections of an invertible module

Choose a local trivialization `LocTriv` of an invertible module `M` at each point `b`; the
coefficient `coef M b s` of a global section is its image in the stalk of `𝒪_Y` at `b`. Local
divisibility `LocDvd` is equivalent to divisibility of coefficients, coefficients are
nonzero for sections whose zero set avoids `Σ(Y)`, and at regular codimension-one points the coefficients
carry a valuation (`exists_ord`).

## Main results
* `KLOS.Lsim.LocTriv`, `KLOS.Lsim.locTriv` : chosen local trivialization at `b`.
* `KLOS.Lsim.coef` : coefficient of a section at `b`.
* `KLOS.Lsim.locDvd_of_dvd_coef` : divisibility of coefficients gives `LocDvd`.
* `KLOS.Lsim.coef_ne_zero` : `coef M b s ≠ 0` when the zero set of `s` avoids `Σ(Y)`.
* `KLOS.Lsim.exists_ord` : a valuation on coefficients at a regular codimension-one point.
* `KLOS.Lsim.good_of_not_mem_zeroSet` : off the zero set of `s₁`, `s₂` is locally a multiple of `s₁`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}} (M : Y.Modules)
  [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]

/-- A local trivialization of `M` around `b`. -/
structure LocTriv (b : Y) where
  V : Y.Opens
  hb : b ∈ V
  aff : IsAffineOpen V
  e : Γ(M, V) ≃ₗ[Γ(Y, V)] Γ(Y, V)

/-- A chosen local trivialization at `b`. -/
def locTriv (b : Y) : LocTriv M b := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M := ‹_›
  have := exists_affineOpens_linearEquiv_le Y M b ⊤ trivial
  exact ⟨(Classical.choose this).1, (Classical.choose_spec this).1,
    (Classical.choose this).2, (Classical.choose_spec this).2.2.some⟩

/-- The coefficient of a global section at `b` with respect to the chosen trivialization, as an
element of the stalk of `𝒪_Y` at `b`. -/
def coef (b : Y) (s : Γ(M, ⊤)) : Y.presheaf.stalk b :=
  Y.presheaf.germ (locTriv M b).V b (locTriv M b).hb
    ((locTriv M b).e (M.presheaf.map (homOfLE le_top).op s))

theorem ring_res_eq {A B C : Y.Opens} (i : A ⟶ B) (j : B ⟶ C) (k : A ⟶ C) (x : Γ(Y, C)) :
    Y.presheaf.map i.op (Y.presheaf.map j.op x) = Y.presheaf.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (i ≫ j) k]

theorem mod_res_eq {A B C : Y.Opens} (i : A ⟶ B) (j : B ⟶ C) (k : A ⟶ C) (x : Γ(M, C)) :
    M.presheaf.map i.op (M.presheaf.map j.op x) = M.presheaf.map k.op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Subsingleton.elim (i ≫ j) k]

theorem res_eq_coef_smul (b : Y) (s : Γ(M, ⊤)) :
    M.presheaf.map (homOfLE (le_top : (locTriv M b).V ≤ ⊤)).op s =
      ((locTriv M b).e (M.presheaf.map (homOfLE le_top).op s)) • (locTriv M b).e.symm 1 := by
  rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

theorem res_eq_smul_gen (b : Y) (s : Γ(M, ⊤)) {W : Y.Opens} (hWV : W ≤ (locTriv M b).V) :
    M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
      (Y.presheaf.map (homOfLE hWV).op
        ((locTriv M b).e (M.presheaf.map (homOfLE (le_top : (locTriv M b).V ≤ ⊤)).op s))) •
        M.presheaf.map (homOfLE hWV).op ((locTriv M b).e.symm 1) := by
  rw [← map_smul_res M hWV, ← res_eq_coef_smul M b s,
    mod_res_eq M (homOfLE hWV) (homOfLE le_top) (homOfLE le_top)]

theorem locDvd_of_dvd_coef {b : Y} {s₁ s₂ : Γ(M, ⊤)} (h : coef M b s₁ ∣ coef M b s₂) :
    LocDvd M s₁ s₂ b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨W₀, hbW₀, ct, hct⟩ := TopCat.Presheaf.germ_exist Y.presheaf c
  set T := locTriv M b
  set a₁ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op s₁)
  set a₂ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op s₂)
  have hbU : b ∈ T.V ⊓ W₀ := ⟨T.hb, hbW₀⟩
  have key : Y.presheaf.germ (T.V ⊓ W₀) b hbU
      (Y.presheaf.map (homOfLE inf_le_left).op a₂) =
      Y.presheaf.germ (T.V ⊓ W₀) b hbU
      (Y.presheaf.map (homOfLE inf_le_left).op a₁ * Y.presheaf.map (homOfLE inf_le_right).op ct) := by
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply, hct]
    exact hc
  obtain ⟨W, hbW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq Y.presheaf b _ _ _ _ key
  have hWV : W ≤ T.V := iU.le.trans inf_le_left
  have hWW : W ≤ W₀ := iV.le.trans inf_le_right
  refine ⟨W, hbW, Y.presheaf.map (homOfLE hWW).op ct, ?_⟩
  rw [ring_res_eq iU _ (homOfLE hWV), map_mul, ring_res_eq iV _ (homOfLE hWV),
    ring_res_eq iV _ (homOfLE hWW)] at hW
  have key2 := fun s => res_eq_smul_gen M b s hWV
  rw [key2 s₁, key2 s₂, smul_smul]
  show _ = (Y.presheaf.map (homOfLE hWV).op a₂) • _
  rw [hW, mul_comm]

theorem coef_ne_zero [IsLocallyNoetherian Y] (b : Y) (s : Γ(M, ⊤))
    (hs : Disjoint (zeroSetOf M s) (Sigma Y)) : coef M b s ≠ 0 := by
  intro h0
  obtain ⟨η, hη, hηb⟩ := exists_isMinPt_specializes b
  set T := locTriv M b
  set a := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op s)
  have h0' : Y.presheaf.germ T.V b T.hb a = Y.presheaf.germ T.V b T.hb 0 := by
    rw [map_zero]; exact h0
  obtain ⟨W, hbW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq Y.presheaf b _ _ _ _ h0'
  rw [map_zero] at hW
  have hWV : W ≤ T.V := iU.le
  have hηW : η ∈ W := hηb.mem_open W.isOpen hbW
  have hres : M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s = 0 := by
    rw [res_eq_smul_gen M b s hWV]
    have : Y.presheaf.map (homOfLE hWV).op a = 0 := by
      have e : iU = homOfLE hWV := Subsingleton.elim _ _
      rw [← e]; exact hW
    rw [this, zero_smul]
  have hηnv : η ∈ Stacks.Ample.nonvanishingLocus M s := by
    by_contra hcon
    exact Set.disjoint_left.1 hs hcon (Or.inl ((ringKrullDim_stalk_eq_zero_iff η).2 hη))
  rw [Stacks.Ample.mem_nonvanishingLocus_iff] at hηnv
  have hg : (M.presheaf.Γgerm η).hom s = 0 := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : W ≤ ⊤)) M.presheaf η hηW s, hres,
      map_zero]
  exact hηnv (by rw [hg]; exact Submodule.zero_mem _)

theorem exists_ord [IsLocallyNoetherian Y] (b : Y) (hdim : ringKrullDim (Y.presheaf.stalk b) = 1)
    (hreg : IsRegularLocalRing (Y.presheaf.stalk b)) :
    ∃ ν : Y.presheaf.stalk b → ℕ, ∀ s₁ s₂ : Γ(M, ⊤), coef M b s₁ ≠ 0 → coef M b s₂ ≠ 0 →
      ν (coef M b s₁) ≤ ν (coef M b s₂) → LocDvd M s₁ s₂ b := by
  haveI : IsDomain (Y.presheaf.stalk b) := IsRegularLocalRing.isDomain _
  obtain ⟨ν, hν⟩ := exists_nat_val (Y.presheaf.stalk b) hdim hreg
  exact ⟨ν, fun s₁ s₂ h1 h2 h => locDvd_of_dvd_coef M (hν _ _ h1 h2 h)⟩

theorem good_of_not_mem_zeroSet (s₁ s₂ : Γ(M, ⊤)) {x : Y} (hx : x ∉ zeroSetOf M s₁) :
    ∃ V : Y.Opens, x ∈ V ∧ ∃ c : Γ(Y, V),
      c • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₁ =
        M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₂ := by
  set T := locTriv M x
  set a₁ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op s₁)
  set a₂ := T.e (M.presheaf.map (homOfLE (le_top : T.V ≤ ⊤)).op s₂)
  have hxb : x ∈ Y.basicOpen a₁ :=
    mem_basicOpen_of_not_mem_zeroSet M s₁ ⟨T.V, T.aff⟩ T.e a₁ rfl T.hb hx
  have hWV : Y.basicOpen a₁ ≤ T.V := Y.basicOpen_le a₁
  have hu : IsUnit (Y.presheaf.map (homOfLE hWV).op a₁) := Y.toRingedSpace.isUnit_res_basicOpen a₁
  obtain ⟨u, hu'⟩ := hu
  refine ⟨Y.basicOpen a₁, hxb, ↑u⁻¹ * Y.presheaf.map (homOfLE hWV).op a₂, ?_⟩
  rw [res_eq_smul_gen M x s₁ hWV, res_eq_smul_gen M x s₂ hWV, smul_smul, ← hu']
  congr 1
  rw [mul_right_comm, Units.inv_mul, one_mul]

end KLOS.Lsim

end
