module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Orth

/-!
# Forms families: the case 1 scheme (non-semisimple `V|Ĺ`)

`BLUEPRINT-MSForms.md` §2.  Case 1 of the natural schemes: if `V = K^ι` is not semisimple over `Ĺ = liftS Ŝ L`, then `Y Ĺ = Stab(soc ∩ soc^⊥)`, the stabiliser of a nonzero totally isotropic subspace (`radSoc`).  Proves `Ĺ ≤ Y Ĺ`, scalars `≤ Y Ĺ`, properness and naturality under semilinear conjugation (`hasScheme_D1`).

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4 (class C1); the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
variable [Fintype K] {Ŝ G : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
  {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-! ### Linear algebra of `radSoc` -/

section Aux

variable {σ : K →+* K} {ε : K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- Right inverse law: `g (g⁻¹ u) = u` for `g : GL ι K`. -/
theorem mul_inv_mulVec' (g : GL ι K) (u : ι → K) :
    (g : Matrix ι ι K) *ᵥ ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u = u := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

/-- Left inverse law: `g⁻¹ (g u) = u` for `g : GL ι K`. -/
theorem inv_mul_mulVec' (g : GL ι K) (u : ι → K) :
    ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (g : Matrix ι ι K) *ᵥ u = u := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- Membership in the image `gmap g W` of a subspace: `u ∈ g W ↔ g⁻¹ u ∈ W`. -/
theorem mem_gmap_iff (g : GL ι K) (W : Submodule K (ι → K)) (u : ι → K) :
    u ∈ gmap g W ↔ ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u ∈ W := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [Matrix.toLin'_apply, inv_mul_mulVec'] using hv
  · intro h
    exact ⟨_, h, by simp [Matrix.toLin'_apply, mul_inv_mulVec']⟩

/-- `g` stabilises `W` (as a set, in both directions) iff `g v ∈ W ↔ v ∈ W` for all `v`. -/
theorem mem_stabSub_iff (W : Submodule K (ι → K)) (g : GL ι K) :
    g ∈ stabSub W ↔ ∀ v, (g : Matrix ι ι K) *ᵥ v ∈ W ↔ v ∈ W := by
  change gmap g W = W ↔ _
  constructor
  · intro h v
    have := (mem_gmap_iff g W ((g : Matrix ι ι K) *ᵥ v)).symm
    rw [h, inv_mul_mulVec'] at this
    exact this.symm
  · intro h
    ext u
    rw [mem_gmap_iff]
    have := h (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u)
    rw [mul_inv_mulVec'] at this
    exact this.symm

/-- An element of `H` preserves an `H`-invariant subspace `W` in both directions. -/
theorem IsInvSub.mem_iff {H : Subgroup (GL ι K)} {W : Submodule K (ι → K)} (hW : IsInvSub H W)
    {h : GL ι K} (hh : h ∈ H) (v : ι → K) : (h : Matrix ι ι K) *ᵥ v ∈ W ↔ v ∈ W :=
  ⟨fun hv => by simpa [inv_mul_mulVec'] using hW _ (H.inv_mem hh) _ hv, hW h hh v⟩

/-- A subgroup `H` is contained in the stabiliser of every `H`-invariant subspace. -/
theorem IsInvSub.le_stab {H : Subgroup (GL ι K)} {W : Submodule K (ι → K)} (hW : IsInvSub H W) :
    H ≤ stabSub W := fun _ hh => (mem_stabSub_iff W _).2 (hW.mem_iff hh)

/-- If `H` stabilises `W`, then `W` is `H`-invariant. -/
theorem IsInvSub.of_le_stab {H : Subgroup (GL ι K)} {W : Submodule K (ι → K)}
    (h : H ≤ stabSub W) : IsInvSub H W :=
  fun _ hg v hv => ((mem_stabSub_iff W _).1 (h hg) v).2 hv

/-- The supremum of any family of `H`-invariant subspaces is `H`-invariant. -/
theorem isInvSub_sSup (H : Subgroup (GL ι K)) (S : Set (Submodule K (ι → K)))
    (hS : ∀ W ∈ S, IsInvSub H W) : IsInvSub H (sSup S) := by
  intro h hh v hv
  have : sSup S ≤ (sSup S).comap (Matrix.toLin' (h : Matrix ι ι K)) :=
    sSup_le fun W hW w hw => by
      rw [Submodule.mem_comap, Matrix.toLin'_apply]
      exact le_sSup hW (hS W hW h hh w hw)
  simpa [Matrix.toLin'_apply] using this hv

/-- The intersection of two `H`-invariant subspaces is `H`-invariant. -/
theorem isInvSub_inf {H : Subgroup (GL ι K)} {W₁ W₂ : Submodule K (ι → K)}
    (h₁ : IsInvSub H W₁) (h₂ : IsInvSub H W₂) : IsInvSub H (W₁ ⊓ W₂) :=
  fun h hh v hv => ⟨h₁ h hh v hv.1, h₂ h hh v hv.2⟩

/-- The sum of two `H`-invariant subspaces is `H`-invariant. -/
theorem isInvSub_sup {H : Subgroup (GL ι K)} {W₁ W₂ : Submodule K (ι → K)}
    (h₁ : IsInvSub H W₁) (h₂ : IsInvSub H W₂) : IsInvSub H (W₁ ⊔ W₂) := by
  intro h hh v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem_sup (h₁ h hh a ha) (h₂ h hh b hb)

/-- The socle `soc H` (the sum of the irreducible `H`-subspaces) is `H`-invariant. -/
theorem isInvSub_soc (H : Subgroup (GL ι K)) : IsInvSub H (soc H) :=
  isInvSub_sSup H _ fun _ hW => hW.2.1

/-- If `H` preserves the form `B`, the orthogonal `perp B W` of an `H`-invariant subspace is `H`-invariant. -/
theorem isInvSub_perp {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) {W : Submodule K (ι → K)}
    (hW : IsInvSub H W) : IsInvSub H (perp B W) := by
  intro h hh v hv w hw
  have h1 : B ((h : Matrix ι ι K) *ᵥ ((h⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) ((h : Matrix ι ι K) *ᵥ v)
      = B (((h⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) v := hH hh _ _
  rw [mul_inv_mulVec'] at h1
  rw [h1]
  exact hv _ (hW _ (H.inv_mem hh) w hw)

/-- If `H` preserves `B`, the totally isotropic part `radSoc B H = soc H ⊓ (soc H)^⊥` of the socle is `H`-invariant. -/
theorem isInvSub_radSoc {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) :
    IsInvSub H (radSoc B H) :=
  isInvSub_inf (isInvSub_soc H) (isInvSub_perp hH (isInvSub_soc H))

/-- A subgroup `H` preserving `B` lies in the stabiliser of `radSoc B H`. -/
theorem radSoc_le_stab {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) :
    H ≤ stabSub (radSoc B H) := (isInvSub_radSoc hH).le_stab

/-- Scalar matrices stabilise every subspace. -/
theorem scalars_le_stab (W : Submodule K (ι → K)) : StatedScalars ι K ≤ stabSub W := by
  rintro g ⟨u, rfl⟩
  rw [mem_stabSub_iff]
  intro v
  have : ((Matrix.GeneralLinearGroup.scalar ι u : GL ι K) : Matrix ι ι K) *ᵥ v = (u : K) • v := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [this]
  exact ⟨fun h => by simpa [smul_smul] using W.smul_mem (↑u⁻¹ : K) h,
    fun h => W.smul_mem _ h⟩

/-- A nonzero `H`-invariant subspace contains an irreducible `H`-subspace (finite dimension). -/
theorem exists_irred_le {H : Subgroup (GL ι K)} {U : Submodule K (ι → K)} (hU : IsInvSub H U)
    (h0 : U ≠ ⊥) : ∃ I, IsIrredSub H I ∧ I ≤ U := by
  obtain ⟨I, ⟨hIU, hIinv, hI0⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule K (ι → K)))
    {W : Submodule K (ι → K) | W ≤ U ∧ IsInvSub H W ∧ W ≠ ⊥} ⟨U, le_rfl, hU, h0⟩
  refine ⟨I, ⟨hI0, hIinv, fun W' hW' hinv => ?_⟩, hIU⟩
  by_contra hne
  push Not at hne
  exact hmin W' ⟨hW'.trans hIU, hinv, hne.1⟩ (lt_of_le_of_ne hW' hne.2)

/-- An irreducible `H`-subspace lies in the socle. -/
theorem le_soc_of_irred {H : Subgroup (GL ι K)} {I : Submodule K (ι → K)} (hI : IsIrredSub H I) :
    I ≤ soc H := le_sSup hI

/-- If the socle is the whole space, the representation of `H` on `K^ι` is semisimple. -/
theorem isSemisimpleRep_of_soc_eq_top {H : Subgroup (GL ι K)} (hs : soc H = ⊤) :
    IsSemisimpleRep H := by
  intro W hW
  obtain ⟨W', ⟨hW'inv, hdis⟩, hmax⟩ := WellFounded.has_min
    (wellFounded_gt (α := Submodule K (ι → K)))
    {W' : Submodule K (ι → K) | IsInvSub H W' ∧ Disjoint W W'}
    ⟨⊥, fun _ _ _ hv => by simp at hv ⊢; simp [hv], disjoint_bot_right⟩
  refine ⟨W', hW'inv, ?_⟩
  rw [isCompl_iff]
  refine ⟨hdis, ?_⟩
  rw [codisjoint_iff]
  by_contra hne
  have hex : ∃ I, IsIrredSub H I ∧ ¬ I ≤ W ⊔ W' := by
    by_contra hall
    push Not at hall
    exact hne (top_le_iff.1 (hs ▸ sSup_le hall))
  obtain ⟨I, hI, hnle⟩ := hex
  have hinv : IsInvSub H (W ⊔ W') := isInvSub_sup hW hW'inv
  have hbot : I ⊓ (W ⊔ W') = ⊥ := by
    rcases hI.2.2 (I ⊓ (W ⊔ W')) inf_le_left (isInvSub_inf hI.2.1 hinv) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hnle
  refine hmax (W' ⊔ I) ⟨isInvSub_sup hW'inv hI.2.1, ?_⟩ ?_
  · rw [Submodule.disjoint_def]
    intro x hxW hx
    obtain ⟨a, ha, i, hi, rfl⟩ := Submodule.mem_sup.1 hx
    have hi' : i ∈ I ⊓ (W ⊔ W') := ⟨hi, Submodule.mem_sup.2 ⟨a + i, hxW, -a,
      W'.neg_mem ha, by abel⟩⟩
    rw [hbot, Submodule.mem_bot] at hi'
    subst hi'
    rw [add_zero] at hxW ⊢
    exact (Submodule.disjoint_def.1 hdis) a hxW ha
  · refine lt_of_le_of_ne le_sup_left fun h => hnle ?_
    exact (le_sup_right.trans h.symm.le).trans le_sup_right

/-- If `radSoc B H = ⊥` then `(soc H)^⊥ = ⊥`: the orthogonal of the socle contains no irreducible subspace. -/
theorem eq_bot_of_perp_soc {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B)
    (hr : radSoc B H = ⊥) : perp B (soc H) = ⊥ := by
  by_contra hne
  obtain ⟨I, hI, hIle⟩ := exists_irred_le (isInvSub_perp hH (isInvSub_soc H)) hne
  have : I ≤ radSoc B H := le_inf (le_soc_of_irred hI) hIle
  rw [hr] at this
  exact hI.1 (le_bot_iff.1 this)

/-- Case 1 of `BLUEPRINT-MSForms.md` §2: for a nondegenerate `ε`-hermitian form preserved by `H`, `radSoc B H = ⊥` forces `K^ι` to be a semisimple `H`-module (`V = soc ⊕ soc^⊥`, and `soc^⊥ = 0`). -/
theorem isSemisimpleRep_of_radSoc_eq_bot (herm : IsEpsHermitian σ ε B) (nd : NondegOn B ⊤)
    {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) (hr : radSoc B H = ⊥) : IsSemisimpleRep H := by
  have hp := eq_bot_of_perp_soc hH hr
  have hnd : NondegOn B (soc H) := by
    intro u hu h0
    have : u ∈ radSoc B H := ⟨hu, fun w hw => herm.eq_zero_iff.1 (h0 w hw)⟩
    rw [hr] at this
    simpa using this
  obtain ⟨-, hsup, -, -⟩ := isCompl_orthIn herm (U := soc H) (W := ⊤) le_top nd hnd
  have : orthIn B (soc H) ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ perp B (soc H) := hx.2
    rw [hp] at this
    exact this
  rw [this, sup_bot_eq] at hsup
  exact isSemisimpleRep_of_soc_eq_top hsup

/-- `radSoc B H` is totally isotropic for `B`. -/
theorem radSoc_isTotIso (H : Subgroup (GL ι K)) : IsTotIso B (radSoc B H) :=
  fun _ hu _ hv => hv.2 _ hu.1

/-- For a nondegenerate form, a nonzero totally isotropic `radSoc B H` is a proper subspace. -/
theorem radSoc_ne_top (nd : NondegOn B ⊤) (H : Subgroup (GL ι K)) (h0 : radSoc B H ≠ ⊥) :
    radSoc B H ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  exact hx0 (nd x trivial fun w _ => radSoc_isTotIso H x hx w (htop ▸ trivial))

end Aux

/-! ### Naturality: semilinear conjugations preserve `radSoc` -/

section Nat

variable {σ : K →+* K} {ε : K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-- `e` conjugates `H` into itself. -/
def ConjFwd {τ τ' : K →+* K} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (e : (ι → K) ≃ₛₗ[τ] (ι → K)) (H : Subgroup (GL ι K)) : Prop :=
  ∀ h ∈ H, ∃ h' ∈ H, ∀ v, (h' : Matrix ι ι K) *ᵥ e v = e ((h : Matrix ι ι K) *ᵥ v)

/-- `e` conjugates `H` onto itself. -/
def ConjBwd {τ τ' : K →+* K} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (e : (ι → K) ≃ₛₗ[τ] (ι → K)) (H : Subgroup (GL ι K)) : Prop :=
  ∀ h' ∈ H, ∃ h ∈ H, ∀ v, (h' : Matrix ι ι K) *ᵥ e v = e ((h : Matrix ι ι K) *ᵥ v)

section Generic

variable {τ τ' : K →+* K} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  {e : (ι → K) ≃ₛₗ[τ] (ι → K)} {H : Subgroup (GL ι K)}

/-- If `e` conjugates `H` backwards (`ConjBwd`), then `e⁻¹` conjugates it forwards. -/
theorem ConjBwd.symm (hb : ConjBwd e H) : ConjFwd e.symm H := by
  intro h hh
  obtain ⟨h0, hh0, hx⟩ := hb h hh
  refine ⟨h0, hh0, fun v => ?_⟩
  have := hx (e.symm v)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, LinearEquiv.symm_apply_apply]

/-- If `e` conjugates `H` forwards (`ConjFwd`), then `e⁻¹` conjugates it backwards. -/
theorem ConjFwd.symm (hf : ConjFwd e H) : ConjBwd e.symm H := by
  intro h' hh'
  obtain ⟨h'', hh'', hx⟩ := hf h' hh'
  refine ⟨h'', hh'', fun v => ?_⟩
  have := hx (e.symm v)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, LinearEquiv.symm_apply_apply]

/-- The preimage of an `H`-invariant subspace under a forward-conjugating `e` is `H`-invariant. -/
theorem comap_inv (hf : ConjFwd e H) {W : Submodule K (ι → K)} (hW : IsInvSub H W) :
    IsInvSub H (W.comap e.toLinearMap) := by
  intro h hh v hv
  obtain ⟨h', hh', hx⟩ := hf h hh
  show e ((h : Matrix ι ι K) *ᵥ v) ∈ W
  rw [← hx]
  exact hW h' hh' _ hv

/-- The image of an `H`-invariant subspace under a backward-conjugating `e` is `H`-invariant. -/
theorem map_inv (hb : ConjBwd e H) {W : Submodule K (ι → K)} (hW : IsInvSub H W) :
    IsInvSub H (W.map e.toLinearMap) := by
  intro h' hh' x hx
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨h, hh, hx⟩ := hb h' hh'
  exact ⟨_, hW h hh v hv, (hx v).symm⟩

/-- A map conjugating `H` forwards and backwards sends irreducible `H`-subspaces to irreducible `H`-subspaces. -/
theorem isIrredSub_map (hf : ConjFwd e H) (hb : ConjBwd e H) {I : Submodule K (ι → K)}
    (hI : IsIrredSub H I) : IsIrredSub H (I.map e.toLinearMap) := by
  refine ⟨?_, map_inv hb hI.2.1, fun W' hW' hinv => ?_⟩
  · intro h0
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
    have : e x ∈ I.map e.toLinearMap := ⟨x, hx, rfl⟩
    rw [h0] at this
    exact hx0 ((map_eq_zero_iff e e.injective).1 (by simpa using this))
  · have hle : W'.comap e.toLinearMap ≤ I := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hW' hx
      rwa [← e.injective hyx]
    rcases hI.2.2 _ hle (comap_inv hf hinv) with h | h
    · left
      rw [eq_bot_iff]
      intro z hz
      obtain ⟨y, hy, rfl⟩ := hW' hz
      have : y ∈ W'.comap e.toLinearMap := hz
      rw [h] at this
      simp only [Submodule.mem_bot] at this ⊢
      simp [this]
    · right
      refine le_antisymm hW' ?_
      rintro _ ⟨y, hy, rfl⟩
      have : y ∈ W'.comap e.toLinearMap := by rw [h]; exact hy
      exact this

/-- A map conjugating `H` forwards and backwards sends the socle into the socle. -/
theorem soc_map_le (hf : ConjFwd e H) (hb : ConjBwd e H) : (soc H).map e.toLinearMap ≤ soc H := by
  rw [Submodule.map_le_iff_le_comap]
  refine sSup_le fun I hI => ?_
  rw [← Submodule.map_le_iff_le_comap]
  exact le_soc_of_irred (isIrredSub_map hf hb hI)

/-- The socle of `H` is stable under a map conjugating `H` forwards and backwards: `e v ∈ soc H ↔ v ∈ soc H`. -/
theorem soc_stable (hf : ConjFwd e H) (hb : ConjBwd e H) (v : ι → K) :
    e v ∈ soc H ↔ v ∈ soc H := by
  constructor
  · intro hv
    have h2 := soc_map_le hb.symm hf.symm ⟨e v, hv, rfl⟩
    simpa using h2
  · intro hv
    exact soc_map_le hf hb ⟨v, hv, rfl⟩

/-- A similitude `e` (with `B (e u) (e v) = c · τ (B u v)`) that stabilises `W` stabilises its orthogonal `perp B W`. -/
theorem perp_stable (hτ : Function.Injective τ) {c : K} (hc : c ≠ 0)
    (hsim : ∀ u v, B (e u) (e v) = c * τ (B u v)) {W : Submodule K (ι → K)}
    (hW : ∀ u, e u ∈ W ↔ u ∈ W) (v : ι → K) : e v ∈ perp B W ↔ v ∈ perp B W := by
  constructor
  · intro hv u hu
    have := hv (e u) ((hW u).2 hu)
    rw [hsim] at this
    have h2 : τ (B u v) = 0 := (mul_eq_zero.1 this).resolve_left hc
    exact hτ (by simpa using h2)
  · intro hv w hw
    obtain ⟨u, rfl⟩ := e.surjective w
    rw [hsim, hv u ((hW u).1 hw), map_zero, mul_zero]

end Generic

/-- The pair `(φ, φ⁻¹)` of a ring automorphism and its inverse is a `RingHomInvPair`. -/
instance ringHomInvPair_ringEquiv (φ : K ≃+* K) :
    RingHomInvPair (φ : K →+* K) (φ.symm : K →+* K) := RingHomInvPair.of_ringEquiv φ

/-- The pair `(φ⁻¹, φ)` of the inverse of a ring automorphism and the automorphism is a `RingHomInvPair`. -/
instance ringHomInvPair_ringEquiv_symm (φ : K ≃+* K) :
    RingHomInvPair (φ.symm : K →+* K) (φ : K →+* K) := RingHomInvPair.of_ringEquiv_symm φ

/-- The semilinear bijection `v ↦ A · φ(v)`. -/
noncomputable def semiMap (A : GL ι K) (φ : K ≃+* K) :
    (ι → K) ≃ₛₗ[(φ : K →+* K)] (ι → K) :=
  { toFun := fun v => (A : Matrix ι ι K) *ᵥ fun i => φ (v i)
    map_add' := fun v w => by
      have : (fun i => φ ((v + w) i)) = (fun i => φ (v i)) + fun i => φ (w i) := by
        ext i; simp
      rw [this, Matrix.mulVec_add]
    map_smul' := fun c v => by
      have : (fun i => φ ((c • v) i)) = (φ c) • fun i => φ (v i) := by
        ext i; simp
      rw [this, Matrix.mulVec_smul]
      rfl
    invFun := fun w i => φ.symm ((((A⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) i)
    left_inv := fun v => by
      ext i
      have : (((A⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (A : Matrix ι ι K) *ᵥ fun i => φ (v i)) =
        fun i => φ (v i) := inv_mul_mulVec' A _
      simp only [this]
      simp
    right_inv := fun w => by
      ext i
      have : ((A : Matrix ι ι K) *ᵥ fun i => φ (φ.symm ((((A⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ w) i)))
          = w := by
        simp only [RingEquiv.apply_symm_apply]
        exact mul_inv_mulVec' A w
      exact congrFun this i }

/-- Unfolding `semiMap A φ v = A · φ(v)`. -/
theorem semiMap_apply (A : GL ι K) (φ : K ≃+* K) (v : ι → K) :
    semiMap A φ v = (A : Matrix ι ι K) *ᵥ fun i => φ (v i) := rfl

/-- The matrix of the semilinear conjugate `semiConj A φ h` is `A · φ(h) · A⁻¹`. -/
theorem coe_semiConj (A : GL ι K) (φ : K ≃+* K) (h : GL ι K) :
    ((semiConj A φ h : GL ι K) : Matrix ι ι K) =
      (A : Matrix ι ι K) * (h : Matrix ι ι K).map φ * ((A⁻¹ : GL ι K) : Matrix ι ι K) := by
  simp [semiConj, fieldAutGL, MulAut.conj_apply]

/-- Intertwining: `semiConj A φ h` acts on `semiMap A φ v` as `semiMap A φ (h v)`. -/
theorem semiConj_mulVec_semiMap (A : GL ι K) (φ : K ≃+* K) (h : GL ι K) (v : ι → K) :
    ((semiConj A φ h : GL ι K) : Matrix ι ι K) *ᵥ semiMap A φ v =
      semiMap A φ ((h : Matrix ι ι K) *ᵥ v) := by
  rw [semiMap_apply, semiMap_apply, coe_semiConj, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, inv_mul_mulVec' A]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum]

/-- Semilinear conjugation with `φ = id` is ordinary conjugation by `g`. -/
theorem semiConj_refl (g : GL ι K) : semiConj g (RingEquiv.refl K) = MulAut.conj g := by
  ext x : 2
  rw [coe_semiConj]
  simp [MulAut.conj_apply]

/-- If `H` is stable under `semiConj A φ`, the semilinear map `semiMap A φ` conjugates `H` forwards. -/
theorem conjFwd_semiMap {A : GL ι K} {φ : K ≃+* K} {H : Subgroup (GL ι K)}
    (hc : H.map (semiConj A φ).toMonoidHom = H) : ConjFwd (semiMap A φ) H := by
  intro h hh
  refine ⟨semiConj A φ h, ?_, fun v => semiConj_mulVec_semiMap A φ h v⟩
  rw [← hc]
  exact Subgroup.mem_map_of_mem _ hh

/-- If `H` is stable under `semiConj A φ`, the semilinear map `semiMap A φ` conjugates `H` backwards. -/
theorem conjBwd_semiMap {A : GL ι K} {φ : K ≃+* K} {H : Subgroup (GL ι K)}
    (hc : H.map (semiConj A φ).toMonoidHom = H) : ConjBwd (semiMap A φ) H := by
  intro h' hh'
  rw [← hc] at hh'
  obtain ⟨h, hh, rfl⟩ := hh'
  exact ⟨h, hh, fun v => semiConj_mulVec_semiMap A φ h v⟩

/-- Under a semilinear conjugation fixing `H` (and a similitude), `radSoc` is stable. -/
theorem radSoc_stable (hF : FormFamilyData Ŝ G σ ε B) {A : GL ι K} {φ : K ≃+* K}
    (hA : SemiNormalizes Ŝ A φ) {H : Subgroup (GL ι K)}
    (hc : H.map (semiConj A φ).toMonoidHom = H) (v : ι → K) :
    semiMap A φ v ∈ radSoc B H ↔ v ∈ radSoc B H := by
  obtain ⟨c, hc0, hsim⟩ := hF.semiSim A φ hA
  have hs := soc_stable (conjFwd_semiMap hc) (conjBwd_semiMap hc)
  have hp := perp_stable (e := semiMap A φ) (B := B) (W := soc H) φ.injective hc0
    (fun u v => hsim u v) hs
  constructor
  · intro h
    exact ⟨(hs v).1 h.1, (hp v).1 h.2⟩
  · intro h
    exact ⟨(hs v).2 h.1, (hp v).2 h.2⟩

/-- Case 1 naturality: for a semilinear normaliser `(A, φ)` of `Ŝ` and `H` stable under `semiConj A φ`, the stabiliser of `radSoc B H` is stable under `semiConj A φ`. -/
theorem stab_radSoc_map (hF : FormFamilyData Ŝ G σ ε B) {A : GL ι K} {φ : K ≃+* K}
    (hA : SemiNormalizes Ŝ A φ) {H : Subgroup (GL ι K)}
    (hc : H.map (semiConj A φ).toMonoidHom = H) :
    (stabSub (radSoc B H)).map (semiConj A φ).toMonoidHom = stabSub (radSoc B H) := by
  have key : ∀ g, semiConj A φ g ∈ stabSub (radSoc B H) ↔ g ∈ stabSub (radSoc B H) := by
    intro g
    rw [mem_stabSub_iff, mem_stabSub_iff]
    constructor
    · intro h u
      have := h (semiMap A φ u)
      rw [semiConj_mulVec_semiMap] at this
      exact (radSoc_stable hF hA hc _).symm.trans (this.trans (radSoc_stable hF hA hc u))
    · intro h v
      obtain ⟨u, rfl⟩ := (semiMap A φ).surjective v
      rw [semiConj_mulVec_semiMap]
      exact (radSoc_stable hF hA hc _).trans ((h u).trans (radSoc_stable hF hA hc u).symm)
  ext x
  rw [Subgroup.mem_map_equiv]
  rw [← key, MulEquiv.apply_symm_apply]

end Nat

/-- Conjugating the stabiliser of `r` by `g` gives the stabiliser of `g r`. -/
theorem map_conj_stabSub (g : GL ι K) (r : Submodule K (ι → K)) :
    (stabSub r).map (MulAut.conj g).toMonoidHom = stabSub (gmap g r) := by
  ext x
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_stabSub_iff, mem_stabSub_iff]
  have e1 : ∀ v, ((g⁻¹ * x * g : GL ι K) : Matrix ι ι K) *ᵥ v =
      ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ (x : Matrix ι ι K) *ᵥ (g : Matrix ι ι K) *ᵥ v := by
    intro v
    simp only [Units.val_mul, Matrix.mulVec_mulVec, mul_assoc]
  constructor
  · intro h v
    have := h (((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v)
    rw [e1, mul_inv_mulVec'] at this
    rw [mem_gmap_iff, mem_gmap_iff]
    exact this
  · intro h v
    have := h ((g : Matrix ι ι K) *ᵥ v)
    rw [mem_gmap_iff, mem_gmap_iff, inv_mul_mulVec'] at this
    rw [e1]
    exact this

/-- The lift `liftS Ŝ L` of a subgroup of `StatedProj Ŝ` preserves the form `B` (since `Ŝ ≤ isomGL B`). -/
theorem le_isom_of_liftS (hF : FormFamilyData Ŝ G σ ε B) (L : Subgroup (StatedProj Ŝ)) :
    liftS Ŝ L ≤ isomGL B := by
  rintro g ⟨x, -, rfl⟩
  exact hF.le_isom x.2

/-- There are only finitely many subspaces of `K^ι` over a finite field. -/
instance : Finite (Submodule K (ι → K)) :=
  Finite.of_injective (fun W : Submodule K (ι → K) => (W : Set (ι → K)))
    SetLike.coe_injective

/-- **Scheme 1** (non-semisimple; `Y = Stab(soc ∩ soc^⊥)`). -/
theorem hasScheme_D1 (hF : FormFamilyData Ŝ G σ ε B) {b : ℕ}
    (hO : SubspaceOrbitBound G (totIsoSubs B) b) : HasScheme (D1 Ŝ) b := by
  have hrad0 : ∀ L ∈ D1 Ŝ, radSoc B (liftS Ŝ L) ≠ ⊥ := fun L hL h0 =>
    hL (isSemisimpleRep_of_radSoc_eq_bot hF.herm hF.nondeg (le_isom_of_liftS hF L) h0)
  refine hasScheme_of_linear hF.autSemilinear (fun H => stabSub (radSoc B H)) ?_ ?_ ?_ ?_ ?_
  · exact fun L _ => radSoc_le_stab (le_isom_of_liftS hF L)
  · exact fun L _ => scalars_le_stab _
  · intro L hL hle
    have hinv : IsInvSub Ŝ (radSoc B (liftS Ŝ L)) := IsInvSub.of_le_stab hle
    rcases hF.irred _ hinv with h | h
    · exact hrad0 L hL h
    · exact radSoc_ne_top hF.nondeg _ (hrad0 L hL) h
  · intro A φ hA L _ hc
    exact stab_radSoc_map hF hA hc
  · obtain ⟨R0, hR0, hR⟩ := hO
    refine ⟨stabSub '' R0, ?_, fun L hL => ?_⟩
    · exact (Nat.card_image_le (Set.toFinite R0)).trans hR0
    · obtain ⟨r, hr, g, hg, hgr⟩ := hR _ ⟨hrad0 L hL, radSoc_isTotIso _⟩
      refine ⟨stabSub r, ⟨r, hr, rfl⟩, g, RingEquiv.refl K, hF.normalizes g hg, ?_⟩
      rw [semiConj_refl, map_conj_stabSub, hgr]

end NikolovSegal.MS.Forms
