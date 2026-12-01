module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1open

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# G3-glue-B4, leaf P3c: spreading a Čech cocycle of units to a finitely generated stage

Part 1: restriction maps between stages and to `K` for sections over opens, via `Scheme.Hom.appLE`
(no casts of opens).  Part 2: the spreading.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g) {U : Y.Opens}
    {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst hfg; rfl

theorem PicCocycle.ext' {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens} {c c' : PicCocycle V}
    (h : c.u = c'.u) : c = c' := by
  cases c; cases c'; cases h; rfl

section Stage

variable {k₁ : Type u} [Field k₁] (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
  (K : Type u) [Field K] [Algebra k₁ K]

/-- restriction of sections from a stage `m` to a larger stage `m'`. -/
def stRes {m m' : IntermediateField k₁ K} (h : m ≤ m') (V : (bc X₀ f₀ m).Opens)
    (V' : (bc X₀ f₀ m').Opens) (e : V' ≤ bcMap X₀ f₀ (IntermediateField.inclusion h) ⁻¹ᵁ V) :
    Γ(bc X₀ f₀ m, V) →+* Γ(bc X₀ f₀ m', V') :=
  ((bcMap X₀ f₀ (IntermediateField.inclusion h)).appLE V V' e).hom

/-- restriction of sections from a stage `m` to `K`. -/
def stResK (m : IntermediateField k₁ K) (V : (bc X₀ f₀ m).Opens) (W : (bc X₀ f₀ K).Opens)
    (e : W ≤ bcTower X₀ f₀ m K ⁻¹ᵁ V) : Γ(bc X₀ f₀ m, V) →+* Γ(bc X₀ f₀ K, W) :=
  ((bcTower X₀ f₀ m K).appLE V W e).hom

variable {X₀ f₀ K}

theorem stRes_comp {m m' m'' : IntermediateField k₁ K} (h₁ : m ≤ m') (h₂ : m' ≤ m'')
    (V : (bc X₀ f₀ m).Opens) (V' : (bc X₀ f₀ m').Opens) (V'' : (bc X₀ f₀ m'').Opens)
    (e₁ : V' ≤ bcMap X₀ f₀ (IntermediateField.inclusion h₁) ⁻¹ᵁ V)
    (e₂ : V'' ≤ bcMap X₀ f₀ (IntermediateField.inclusion h₂) ⁻¹ᵁ V')
    (e₃ : V'' ≤ bcMap X₀ f₀ (IntermediateField.inclusion (h₁.trans h₂)) ⁻¹ᵁ V) (x) :
    stRes X₀ f₀ K h₂ V' V'' e₂ (stRes X₀ f₀ K h₁ V V' e₁ x) =
      stRes X₀ f₀ K (h₁.trans h₂) V V'' e₃ x := by
  have hc : bcMap X₀ f₀ (IntermediateField.inclusion h₂) ≫
      bcMap X₀ f₀ (IntermediateField.inclusion h₁) =
      bcMap X₀ f₀ (IntermediateField.inclusion (h₁.trans h₂)) := by
    rw [← bcMap_comp]; rfl
  have := Scheme.Hom.appLE_comp_appLE (bcMap X₀ f₀ (IntermediateField.inclusion h₂))
    (bcMap X₀ f₀ (IntermediateField.inclusion h₁)) V V' V'' e₁ e₂
  rw [appLE_congr_hom hc _ e₃] at this
  have h2 := congrArg (fun φ => φ.hom x) this
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  simp only [stRes]
  exact h2

theorem stResK_comp {m m' : IntermediateField k₁ K} (h : m ≤ m')
    (V : (bc X₀ f₀ m).Opens) (V' : (bc X₀ f₀ m').Opens) (W : (bc X₀ f₀ K).Opens)
    (e₁ : V' ≤ bcMap X₀ f₀ (IntermediateField.inclusion h) ⁻¹ᵁ V)
    (e₂ : W ≤ bcTower X₀ f₀ m' K ⁻¹ᵁ V') (e₃ : W ≤ bcTower X₀ f₀ m K ⁻¹ᵁ V) (x) :
    stResK X₀ f₀ K m' V' W e₂ (stRes X₀ f₀ K h V V' e₁ x) = stResK X₀ f₀ K m V W e₃ x := by
  have hc : bcTower X₀ f₀ m' K ≫ bcMap X₀ f₀ (IntermediateField.inclusion h) =
      bcTower X₀ f₀ m K :=
    bcMap_bcTower X₀ f₀ _ _ K _ rfl
  have := Scheme.Hom.appLE_comp_appLE (bcTower X₀ f₀ m' K)
    (bcMap X₀ f₀ (IntermediateField.inclusion h)) V V' W e₁ e₂
  rw [appLE_congr_hom hc _ e₃] at this
  have h2 := congrArg (fun φ => φ.hom x) this
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  simp only [stRes, stResK]
  exact h2

end Stage

section Spread

variable {k₁ : Type u} [Field k₁] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)}
  {K : Type u} [Field K] [Algebra k₁ K]

theorem stResK_eq_app_restrict {m : IntermediateField k₁ K} (V : (bc X₀ f₀ m).Opens)
    (W : (bc X₀ f₀ K).Opens) (e : W ≤ bcTower X₀ f₀ m K ⁻¹ᵁ V) (x) :
    stResK X₀ f₀ K m V W e x =
      (bc X₀ f₀ K).presheaf.map (homOfLE e).op ((bcTower X₀ f₀ m K).app V x) := rfl

/-- **P1′, `appLE` form (existence).** -/
theorem spread_sec [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (U : (bc X₀ f₀ k₂).Opens)
    (hU : IsCompact (U : Set (bc X₀ f₀ k₂))) (W : (bc X₀ f₀ K).Opens)
    (hW : W = bcTower X₀ f₀ k₂ K ⁻¹ᵁ U) (s : Γ(bc X₀ f₀ K, W)) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG)
      (s₀ : Γ(bc X₀ f₀ k₃, bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ U))
      (e : W ≤ bcTower X₀ f₀ k₃ K ⁻¹ᵁ (bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ U)),
      stResK X₀ f₀ K k₃ _ W e s₀ = s := by
  subst hW
  obtain ⟨k₃, hk, hk₃, s₀, hW', h⟩ :=
    exists_stage_section_open_P1 X₀ f₀ K k₂ hk₂ U hU s
  refine ⟨k₃, hk, hk₃, s₀, hW'.symm.le, ?_⟩
  rw [stResK_eq_app_restrict, h]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  have : (eqToHom hW').op ≫ (homOfLE hW'.symm.le).op = 𝟙 _ := Subsingleton.elim _ _
  rw [this]
  simp

/-- **P1′, `appLE` form (uniqueness).** -/
theorem spread_sec_eq [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    (m : IntermediateField k₁ K) (hm : m.FG) (V : (bc X₀ f₀ m).Opens)
    (hV : IsCompact (V : Set (bc X₀ f₀ m))) (W : (bc X₀ f₀ K).Opens)
    (hW : W = bcTower X₀ f₀ m K ⁻¹ᵁ V) (x y : Γ(bc X₀ f₀ m, V))
    (e : W ≤ bcTower X₀ f₀ m K ⁻¹ᵁ V)
    (h : stResK X₀ f₀ K m V W e x = stResK X₀ f₀ K m V W e y) :
    ∃ (m' : IntermediateField k₁ K) (hmm : m ≤ m') (_ : m'.FG)
      (e' : bcMap X₀ f₀ (IntermediateField.inclusion hmm) ⁻¹ᵁ V ≤
        bcMap X₀ f₀ (IntermediateField.inclusion hmm) ⁻¹ᵁ V),
      stRes X₀ f₀ K hmm V _ e' x = stRes X₀ f₀ K hmm V _ e' y := by
  subst hW
  have h' : (bcTower X₀ f₀ m K).app V x = (bcTower X₀ f₀ m K).app V y := by
    rw [stResK_eq_app_restrict, stResK_eq_app_restrict] at h
    simpa using h
  obtain ⟨m', hmm, hm', h2⟩ := exists_stage_section_open_eq_P1 X₀ f₀ K m hm V hV x y h'
  refine ⟨m', hmm, hm', le_rfl, ?_⟩
  simpa [stRes, Scheme.Hom.appLE] using h2

end Spread

section Aux

variable {k₁ : Type u} [Field k₁] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)}
  {K : Type u} [Field K] [Algebra k₁ K]

/-- finite upper bound of finitely generated intermediate fields. -/
theorem exists_fg_upper_bound {A : Type*} [Finite A] (k : A → IntermediateField k₁ K)
    (hk : ∀ a, (k a).FG) (m₀ : IntermediateField k₁ K) (hm₀ : m₀.FG) :
    ∃ m : IntermediateField k₁ K, m₀ ≤ m ∧ m.FG ∧ ∀ a, k a ≤ m := by
  classical
  haveI : Fintype A := Fintype.ofFinite A
  have key : ∀ s : Finset A, (s.sup k).FG := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using IntermediateField.fg_bot
    | insert a s _ ih => rw [Finset.sup_insert]; exact IntermediateField.fg_sup (hk a) ih
  refine ⟨m₀ ⊔ Finset.univ.sup k, le_sup_left, IntermediateField.fg_sup hm₀ (key _), fun a => ?_⟩
  exact le_sup_of_le_right (Finset.le_sup (Finset.mem_univ a))

instance bc_qs [QuasiSeparatedSpace X₀] (m : IntermediateField k₁ K) :
    QuasiSeparatedSpace (bc X₀ f₀ m) := by
  haveI : QuasiSeparated f₀ := (quasiSeparated_iff_quasiSeparatedSpace f₀).2 inferInstance
  haveI : QuasiSeparated (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ m)))) :=
    inferInstance
  exact (quasiSeparated_iff_quasiSeparatedSpace
    (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₁ m))))).1 inferInstance

/-- the preimage of an open of a stage `m` in a larger stage `m'`. -/
abbrev copen {m m' : IntermediateField k₁ K} (h : m ≤ m') (V : (bc X₀ f₀ m).Opens) :
    (bc X₀ f₀ m').Opens := bcMap X₀ f₀ (IntermediateField.inclusion h) ⁻¹ᵁ V

theorem copen_trans_le {m m' m'' : IntermediateField k₁ K} (h₁ : m ≤ m') (h₂ : m' ≤ m'')
    (V : (bc X₀ f₀ m).Opens) : copen (f₀ := f₀) (h₁.trans h₂) V ≤ copen h₂ (copen h₁ V) := by
  have hc : bcMap X₀ f₀ (IntermediateField.inclusion h₂) ≫
      bcMap X₀ f₀ (IntermediateField.inclusion h₁) =
      bcMap X₀ f₀ (IntermediateField.inclusion (h₁.trans h₂)) := by
    rw [← bcMap_comp]; rfl
  intro x hx
  show (bcMap X₀ f₀ (IntermediateField.inclusion h₁)).base
    ((bcMap X₀ f₀ (IntermediateField.inclusion h₂)).base x) ∈ V
  rw [← Scheme.Hom.comp_apply, hc]
  exact hx

theorem copen_bcTower_eq {k₂ m : IntermediateField k₁ K} (h : k₂ ≤ m) (V : (bc X₀ f₀ k₂).Opens) :
    bcTower X₀ f₀ k₂ K ⁻¹ᵁ V = bcTower X₀ f₀ m K ⁻¹ᵁ copen h V := by
  have hc : bcTower X₀ f₀ m K ≫ bcMap X₀ f₀ (IntermediateField.inclusion h) =
      bcTower X₀ f₀ k₂ K := bcMap_bcTower X₀ f₀ _ _ K _ rfl
  ext x
  show (bcTower X₀ f₀ k₂ K).base x ∈ V ↔
    (bcMap X₀ f₀ (IntermediateField.inclusion h)).base ((bcTower X₀ f₀ m K).base x) ∈ V
  rw [← Scheme.Hom.comp_apply, hc]

theorem copen_bcTower_le {k₂ m : IntermediateField k₁ K} (h : k₂ ≤ m) (V : (bc X₀ f₀ k₂).Opens) :
    bcTower X₀ f₀ k₂ K ⁻¹ᵁ V ≤ bcTower X₀ f₀ m K ⁻¹ᵁ copen h V :=
  (copen_bcTower_eq h V).le

end Aux

section Rel

variable {k₁ : Type u} [Field k₁] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)}
  {K : Type u} [Field K] [Algebra k₁ K]

theorem stRes_restrict {m m' : IntermediateField k₁ K} (h : m ≤ m') (V : (bc X₀ f₀ m).Opens)
    (V' V'' : (bc X₀ f₀ m').Opens) (e' : V' ≤ copen h V) (hle : V'' ≤ V') (x) :
    stRes X₀ f₀ K h V V'' (hle.trans e') x =
      (bc X₀ f₀ m').presheaf.map (homOfLE hle).op (stRes X₀ f₀ K h V V' e' x) := by
  have := Scheme.Hom.appLE_map (bcMap X₀ f₀ (IntermediateField.inclusion h)) e'
    (homOfLE hle).op
  exact (congrArg (fun φ => φ.hom x) this).symm

theorem stResK_restrict {m : IntermediateField k₁ K} (V : (bc X₀ f₀ m).Opens)
    (W W' : (bc X₀ f₀ K).Opens) (e' : W ≤ bcTower X₀ f₀ m K ⁻¹ᵁ V) (hle : W' ≤ W) (x) :
    stResK X₀ f₀ K m V W' (hle.trans e') x =
      (bc X₀ f₀ K).presheaf.map (homOfLE hle).op (stResK X₀ f₀ K m V W e' x) := by
  have := Scheme.Hom.appLE_map (bcTower X₀ f₀ m K) e' (homOfLE hle).op
  exact (congrArg (fun φ => φ.hom x) this).symm

/-- Finitely many equalities over `K` between sections over (stage-)opens hold at a larger stage. -/
theorem spread_rel_family [CompactSpace X₀] [QuasiSeparatedSpace X₀] {B : Type*} [Finite B]
    (m : IntermediateField k₁ K) (hm : m.FG) (Vr : B → (bc X₀ f₀ m).Opens)
    (hVr : ∀ b, IsCompact (Vr b : Set (bc X₀ f₀ m))) (Wr : B → (bc X₀ f₀ K).Opens)
    (hWr : ∀ b, Wr b = bcTower X₀ f₀ m K ⁻¹ᵁ Vr b) (x y : ∀ b, Γ(bc X₀ f₀ m, Vr b))
    (h : ∀ b, stResK X₀ f₀ K m (Vr b) (Wr b) (hWr b).le (x b) =
      stResK X₀ f₀ K m (Vr b) (Wr b) (hWr b).le (y b)) :
    ∃ (m' : IntermediateField k₁ K) (hmm : m ≤ m') (_ : m'.FG), ∀ b,
      stRes X₀ f₀ K hmm (Vr b) (copen hmm (Vr b)) le_rfl (x b) =
        stRes X₀ f₀ K hmm (Vr b) (copen hmm (Vr b)) le_rfl (y b) := by
  classical
  have hb : ∀ b, ∃ (mb : IntermediateField k₁ K) (hmb : m ≤ mb) (_ : mb.FG),
      stRes X₀ f₀ K hmb (Vr b) (copen hmb (Vr b)) le_rfl (x b) =
        stRes X₀ f₀ K hmb (Vr b) (copen hmb (Vr b)) le_rfl (y b) := by
    intro b
    obtain ⟨mb, hmb, hfg, e', he⟩ := spread_sec_eq m hm (Vr b) (hVr b) (Wr b) (hWr b) (x b) (y b)
      (hWr b).le (h b)
    exact ⟨mb, hmb, hfg, he⟩
  choose mb hmb hfg hbeq using hb
  obtain ⟨m', hm'm, hm'fg, hm'b⟩ := exists_fg_upper_bound mb hfg m hm
  refine ⟨m', hm'm, hm'fg, fun b => ?_⟩
  have e1 := stRes_comp (hmb b) (hm'b b) (Vr b) (copen (hmb b) (Vr b))
    (copen ((hmb b).trans (hm'b b)) (Vr b)) le_rfl (copen_trans_le (hmb b) (hm'b b) (Vr b)) le_rfl
  rw [← e1 (x b), ← e1 (y b), hbeq b]

/-- naturality of `stRes` with respect to restriction to a smaller open of the source. -/
theorem stRes_res {m m' : IntermediateField k₁ K} (h : m ≤ m') {A A₃ : (bc X₀ f₀ m).Opens}
    (hle : A₃ ≤ A) (V' : (bc X₀ f₀ m').Opens) (e : V' ≤ copen h A₃) (x : Γ(bc X₀ f₀ m, A)) :
    stRes X₀ f₀ K h A₃ V' e ((bc X₀ f₀ m).presheaf.map (homOfLE hle).op x) =
      stRes X₀ f₀ K h A V' (e.trans (fun z hz => hle hz)) x := by
  have := Scheme.Hom.map_appLE (bcMap X₀ f₀ (IntermediateField.inclusion h)) e (homOfLE hle).op
  exact (congrArg (fun φ => φ.hom x) this)

theorem stResK_res {m : IntermediateField k₁ K} {A A₃ : (bc X₀ f₀ m).Opens} (hle : A₃ ≤ A)
    (W : (bc X₀ f₀ K).Opens) (e : W ≤ bcTower X₀ f₀ m K ⁻¹ᵁ A₃) (x : Γ(bc X₀ f₀ m, A)) :
    stResK X₀ f₀ K m A₃ W e ((bc X₀ f₀ m).presheaf.map (homOfLE hle).op x) =
      stResK X₀ f₀ K m A W (e.trans (fun z hz => hle hz)) x := by
  have := Scheme.Hom.map_appLE (bcTower X₀ f₀ m K) e (homOfLE hle).op
  exact (congrArg (fun φ => φ.hom x) this)

end Rel

theorem stResK_res_restrict {k₁ : Type u} [Field k₁] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)} {K : Type u} [Field K] [Algebra k₁ K]
    {m : IntermediateField k₁ K} {A A₃ : (bc X₀ f₀ m).Opens} (hle : A₃ ≤ A)
    (W₂ W₃ : (bc X₀ f₀ K).Opens) (hW : W₃ ≤ W₂) (e₂ : W₂ ≤ bcTower X₀ f₀ m K ⁻¹ᵁ A)
    (e₃ : W₃ ≤ bcTower X₀ f₀ m K ⁻¹ᵁ A₃) (x : Γ(bc X₀ f₀ m, A)) :
    stResK X₀ f₀ K m A₃ W₃ e₃ ((bc X₀ f₀ m).presheaf.map (homOfLE hle).op x) =
      (bc X₀ f₀ K).presheaf.map (homOfLE hW).op (stResK X₀ f₀ K m A W₂ e₂ x) := by
  rw [stResK_res hle W₃ e₃ x]
  exact stResK_restrict A W₂ W₃ e₂ hW x

theorem stRes_eq_of_restrict {k₁ : Type u} [Field k₁] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)} {K : Type u} [Field K] [Algebra k₁ K]
    {m m' : IntermediateField k₁ K} (h : m ≤ m') {V : (bc X₀ f₀ m).Opens}
    {O O' : (bc X₀ f₀ m').Opens} (e : O ≤ copen h V) (hle : O' ≤ O) {x y : Γ(bc X₀ f₀ m, V)}
    (hxy : stRes X₀ f₀ K h V O e x = stRes X₀ f₀ K h V O e y) :
    stRes X₀ f₀ K h V O' (hle.trans e) x = stRes X₀ f₀ K h V O' (hle.trans e) y := by
  rw [stRes_restrict h V O O' e hle, stRes_restrict h V O O' e hle, hxy]

section Unit

variable {k₁ : Type u} [Field k₁] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k₁)}
  {K : Type u} [Field K] [Algebra k₁ K]

/-- Spreading a unit over `bcTower⁻¹ U` together with its inverse to one larger stage. -/
theorem spread_unit [CompactSpace X₀] [QuasiSeparatedSpace X₀]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (U : (bc X₀ f₀ k₂).Opens)
    (hU : IsCompact (U : Set (bc X₀ f₀ k₂))) (u : (Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U))ˣ) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG)
      (a b : Γ(bc X₀ f₀ k₃, copen hk U)) (e : bcTower X₀ f₀ k₂ K ⁻¹ᵁ U ≤
        bcTower X₀ f₀ k₃ K ⁻¹ᵁ copen hk U),
      stResK X₀ f₀ K k₃ _ _ e a = (u : Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U)) ∧
      stResK X₀ f₀ K k₃ _ _ e b = ((u⁻¹ : (Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U))ˣ) :
        Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U)) := by
  obtain ⟨ka, hka, hfa, a₀, ea, ha⟩ := spread_sec k₂ hk₂ U hU _ rfl
    (u : Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U))
  obtain ⟨kb, hkb, hfb, b₀, eb, hb⟩ := spread_sec k₂ hk₂ U hU _ rfl
    ((u⁻¹ : (Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U))ˣ) :
      Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U))
  obtain ⟨m, hm⟩ : ∃ m : IntermediateField k₁ K, m = ka ⊔ kb := ⟨_, rfl⟩
  have hma : ka ≤ m := hm ▸ le_sup_left
  have hmb : kb ≤ m := hm ▸ le_sup_right
  have hmfg : m.FG := hm ▸ IntermediateField.fg_sup hfa hfb
  have hk : k₂ ≤ m := hka.trans hma
  have e : bcTower X₀ f₀ k₂ K ⁻¹ᵁ U ≤ bcTower X₀ f₀ m K ⁻¹ᵁ copen hk U :=
    copen_bcTower_le hk U
  refine ⟨m, hk, hmfg, stRes X₀ f₀ K hma _ (copen hk U) (copen_trans_le hka hma U) a₀,
    stRes X₀ f₀ K hmb _ (copen hk U) (copen_trans_le hkb hmb U) b₀, e, ?_, ?_⟩
  · rw [stResK_comp hma _ _ _ (copen_trans_le hka hma U) e ea]; exact ha
  · rw [stResK_comp hmb _ _ _ (copen_trans_le hkb hmb U) e eb]; exact hb

end Unit

section Main

variable {k₁ : Type u} [Field k₁]

/-- **P3c (spreading the cocycle).** -/
theorem exists_spread_cocycle (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) {ι : Type u} [Finite ι]
    (V : ι → (bc X₀ f₀ k₂).Opens) (hV : ∀ i, IsAffineOpen (V i))
    (cK : PicCocycle (fun i => bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i)) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG)
      (c₀ : PicCocycle (fun i => bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ V i))
      (hW : ∀ i, bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i =
        bcTower X₀ f₀ k₃ K ⁻¹ᵁ (bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ V i)),
      c₀.pullbackTo (bcTower X₀ f₀ k₃ K) _ hW = cK := by
  classical
  haveI : Fintype ι := Fintype.ofFinite ι
  -- compactness of the intersections
  have hV2 : ∀ p : ι × ι, IsCompact ((V p.1 ⊓ V p.2 : (bc X₀ f₀ k₂).Opens) : Set (bc X₀ f₀ k₂)) := by
    intro p
    exact QuasiSeparatedSpace.inter_isCompact _ _ (V p.1).isOpen (hV p.1).isCompact
      (V p.2).isOpen (hV p.2).isCompact
  have hV3 : ∀ t : ι × ι × ι, IsCompact
      ((V t.1 ⊓ V t.2.1 ⊓ V t.2.2 : (bc X₀ f₀ k₂).Opens) : Set (bc X₀ f₀ k₂)) := by
    intro t
    exact QuasiSeparatedSpace.inter_isCompact _ _ (V t.1 ⊓ V t.2.1).isOpen (hV2 (t.1, t.2.1))
      (V t.2.2).isOpen (hV t.2.2).isCompact
  -- spread the units and their inverses
  let uK : ∀ p : ι × ι,
      (Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ (V p.1 ⊓ V p.2)))ˣ := fun p => cK.u p.1 p.2
  have hu : ∀ p : ι × ι, ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG)
      (a b : Γ(bc X₀ f₀ k₃, copen hk (V p.1 ⊓ V p.2)))
      (e : bcTower X₀ f₀ k₂ K ⁻¹ᵁ (V p.1 ⊓ V p.2) ≤
        bcTower X₀ f₀ k₃ K ⁻¹ᵁ copen hk (V p.1 ⊓ V p.2)),
      stResK X₀ f₀ K k₃ _ _ e a = (↑(uK p) : Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ (V p.1 ⊓ V p.2))) ∧
      stResK X₀ f₀ K k₃ _ _ e b = (↑((uK p)⁻¹) : Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ (V p.1 ⊓ V p.2))) := fun p =>
    spread_unit k₂ hk₂ (V p.1 ⊓ V p.2) (hV2 p) (uK p)
  choose kp hkp hfp ap bp ep hap hbp using hu
  obtain ⟨m, hk2m, hmfg, hpm⟩ := exists_fg_upper_bound kp hfp k₂ hk₂
  have hAff : IsAffineHom (bcMap X₀ f₀ (IntermediateField.inclusion hk2m)) :=
    stageDiag_map_isAffineHom K X₀ f₀ (L := Opposite.op ⟨m, hmfg⟩) (M := Opposite.op ⟨k₂, hk₂⟩)
      (homOfLE hk2m).op
  have hcomp : ∀ U : (bc X₀ f₀ k₂).Opens, IsCompact (U : Set (bc X₀ f₀ k₂)) →
      IsCompact (copen hk2m U : Set (bc X₀ f₀ m)) := fun U hU =>
    Scheme.Hom.isCompact_preimage _ hU
  -- lift the units to the stage `m`
  let U2 : ι × ι → (bc X₀ f₀ k₂).Opens := fun p => V p.1 ⊓ V p.2
  let U3 : ι × ι × ι → (bc X₀ f₀ k₂).Opens := fun t => V t.1 ⊓ V t.2.1 ⊓ V t.2.2
  let at' : ∀ p : ι × ι, Γ(bc X₀ f₀ m, copen hk2m (U2 p)) := fun p =>
    stRes X₀ f₀ K (hpm p) _ (copen hk2m (U2 p)) (copen_trans_le (hkp p) (hpm p) (U2 p)) (ap p)
  let bt' : ∀ p : ι × ι, Γ(bc X₀ f₀ m, copen hk2m (U2 p)) := fun p =>
    stRes X₀ f₀ K (hpm p) _ (copen hk2m (U2 p)) (copen_trans_le (hkp p) (hpm p) (U2 p)) (bp p)
  have hat : ∀ p, stResK X₀ f₀ K m _ (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 p)
      (copen_bcTower_le hk2m (U2 p)) (at' p) = (↑(uK p) : Γ(bc X₀ f₀ K, _)) := by
    intro p
    show stResK X₀ f₀ K m _ _ _ (stRes X₀ f₀ K (hpm p) _ _ _ (ap p)) = _
    rw [stResK_comp (hpm p) _ _ _ _ _ (ep p)]
    exact (hap p)
  have hbt : ∀ p, stResK X₀ f₀ K m _ (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 p)
      (copen_bcTower_le hk2m (U2 p)) (bt' p) = (↑((uK p)⁻¹) : Γ(bc X₀ f₀ K, _)) := by
    intro p
    show stResK X₀ f₀ K m _ _ _ (stRes X₀ f₀ K (hpm p) _ _ _ (bp p)) = _
    rw [stResK_comp (hpm p) _ _ _ _ _ (ep p)]
    exact (hbp p)
  -- the relations at the stage `m`
  let rIJ : ∀ t : ι × ι × ι, Γ(bc X₀ f₀ m, copen hk2m (U2 (t.1, t.2.1))) →
      Γ(bc X₀ f₀ m, copen hk2m (U3 t)) := fun t x =>
    (bc X₀ f₀ m).presheaf.map (homOfLE (by
      intro z hz; exact hz.1 : copen hk2m (U3 t) ≤ copen hk2m (U2 (t.1, t.2.1)))).op x
  let rJL : ∀ t : ι × ι × ι, Γ(bc X₀ f₀ m, copen hk2m (U2 (t.2.1, t.2.2))) →
      Γ(bc X₀ f₀ m, copen hk2m (U3 t)) := fun t x =>
    (bc X₀ f₀ m).presheaf.map (homOfLE (by
      intro z hz; exact ⟨hz.1.2, hz.2⟩ : copen hk2m (U3 t) ≤ copen hk2m (U2 (t.2.1, t.2.2)))).op x
  let rIL : ∀ t : ι × ι × ι, Γ(bc X₀ f₀ m, copen hk2m (U2 (t.1, t.2.2))) →
      Γ(bc X₀ f₀ m, copen hk2m (U3 t)) := fun t x =>
    (bc X₀ f₀ m).presheaf.map (homOfLE (by
      intro z hz; exact ⟨hz.1.1, hz.2⟩ : copen hk2m (U3 t) ≤ copen hk2m (U2 (t.1, t.2.2)))).op x
  let B := (ι × ι) ⊕ (ι × ι × ι)
  let Vr : B → (bc X₀ f₀ m).Opens :=
    Sum.elim (fun p => copen hk2m (U2 p)) (fun t => copen hk2m (U3 t))
  let Wr : B → (bc X₀ f₀ K).Opens :=
    Sum.elim (fun p => bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 p) (fun t => bcTower X₀ f₀ k₂ K ⁻¹ᵁ U3 t)
  have hWr : ∀ b, Wr b = bcTower X₀ f₀ m K ⁻¹ᵁ Vr b := by
    rintro (p | t)
    · exact copen_bcTower_eq hk2m (U2 p)
    · exact copen_bcTower_eq hk2m (U3 t)
  have hVr : ∀ b, IsCompact (Vr b : Set (bc X₀ f₀ m)) := by
    rintro (p | t)
    · exact hcomp _ (hV2 p)
    · exact hcomp _ (hV3 t)
  let x : ∀ b, Γ(bc X₀ f₀ m, Vr b) := fun b =>
    Sum.rec (motive := fun b => Γ(bc X₀ f₀ m, Vr b)) (fun p => at' p * bt' p)
      (fun t => rIJ t (at' (t.1, t.2.1)) * rJL t (at' (t.2.1, t.2.2))) b
  let y : ∀ b, Γ(bc X₀ f₀ m, Vr b) := fun b =>
    Sum.rec (motive := fun b => Γ(bc X₀ f₀ m, Vr b)) (fun _ => 1)
      (fun t => rIL t (at' (t.1, t.2.2))) b
  have hxy : ∀ b, stResK X₀ f₀ K m (Vr b) (Wr b) (hWr b).le (x b) =
      stResK X₀ f₀ K m (Vr b) (Wr b) (hWr b).le (y b) := by
    rintro (p | t)
    · show stResK X₀ f₀ K m (copen hk2m (U2 p)) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 p) _ (at' p * bt' p) =
        stResK X₀ f₀ K m (copen hk2m (U2 p)) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 p) _ 1
      rw [map_mul, map_one, hat p, hbt p]
      exact Units.mul_inv _
    · show stResK X₀ f₀ K m (copen hk2m (U3 t)) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U3 t) _
          (rIJ t (at' (t.1, t.2.1)) * rJL t (at' (t.2.1, t.2.2))) =
        stResK X₀ f₀ K m (copen hk2m (U3 t)) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U3 t) _
          (rIL t (at' (t.1, t.2.2)))
      rw [map_mul]
      have e1 := stResK_res_restrict (m := m) (X₀ := X₀) (f₀ := f₀) (K := K)
        (A := copen hk2m (U2 (t.1, t.2.1))) (A₃ := copen hk2m (U3 t))
        (by intro z hz; exact hz.1) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 (t.1, t.2.1))
        (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U3 t) (by intro z hz; exact hz.1)
        (copen_bcTower_le hk2m _) (copen_bcTower_le hk2m _) (at' (t.1, t.2.1))
      have e2 := stResK_res_restrict (m := m) (X₀ := X₀) (f₀ := f₀) (K := K)
        (A := copen hk2m (U2 (t.2.1, t.2.2))) (A₃ := copen hk2m (U3 t))
        (by intro z hz; exact ⟨hz.1.2, hz.2⟩) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 (t.2.1, t.2.2))
        (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U3 t) (by intro z hz; exact ⟨hz.1.2, hz.2⟩)
        (copen_bcTower_le hk2m _) (copen_bcTower_le hk2m _) (at' (t.2.1, t.2.2))
      have e3 := stResK_res_restrict (m := m) (X₀ := X₀) (f₀ := f₀) (K := K)
        (A := copen hk2m (U2 (t.1, t.2.2))) (A₃ := copen hk2m (U3 t))
        (by intro z hz; exact ⟨hz.1.1, hz.2⟩) (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 (t.1, t.2.2))
        (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U3 t) (by intro z hz; exact ⟨hz.1.1, hz.2⟩)
        (copen_bcTower_le hk2m _) (copen_bcTower_le hk2m _) (at' (t.1, t.2.2))
      show stResK X₀ f₀ K m _ _ _ ((bc X₀ f₀ m).presheaf.map _ (at' (t.1, t.2.1))) *
        stResK X₀ f₀ K m _ _ _ ((bc X₀ f₀ m).presheaf.map _ (at' (t.2.1, t.2.2))) =
        stResK X₀ f₀ K m _ _ _ ((bc X₀ f₀ m).presheaf.map _ (at' (t.1, t.2.2)))
      rw [e1, e2, e3, hat, hat, hat]
      exact cK.cocycle t.1 t.2.1 t.2.2
  obtain ⟨mf, hmf, hmffg, hrel⟩ := spread_rel_family m hmfg Vr hVr Wr hWr x y hxy
  have hk : k₂ ≤ mf := hk2m.trans hmf
  -- the lifted units
  let ut : ∀ p : ι × ι, Γ(bc X₀ f₀ mf, copen hk (U2 p)) := fun p =>
    stRes X₀ f₀ K hmf _ (copen hk (U2 p)) (copen_trans_le hk2m hmf (U2 p)) (at' p)
  let vt : ∀ p : ι × ι, Γ(bc X₀ f₀ mf, copen hk (U2 p)) := fun p =>
    stRes X₀ f₀ K hmf _ (copen hk (U2 p)) (copen_trans_le hk2m hmf (U2 p)) (bt' p)
  have hunit : ∀ p, ut p * vt p = 1 := by
    intro p
    have h := stRes_eq_of_restrict hmf (le_rfl : copen hmf (copen hk2m (U2 p)) ≤ _)
      (copen_trans_le hk2m hmf (U2 p)) (hrel (Sum.inl p))
    show stRes X₀ f₀ K hmf _ (copen hk (U2 p)) _ (at' p) * stRes X₀ f₀ K hmf _ (copen hk (U2 p)) _
      (bt' p) = 1
    rw [← map_mul]
    refine Eq.trans ?_ (map_one (stRes X₀ f₀ K hmf (copen hk2m (U2 p)) (copen hk (U2 p))
      (copen_trans_le hk2m hmf (U2 p))))
    exact h
  have hcoc : ∀ i j l : ι, (bc X₀ f₀ mf).presheaf.map (homOfLE (inf_le_left :
        copen hk (V i) ⊓ copen hk (V j) ⊓ copen hk (V l) ≤ copen hk (V i) ⊓ copen hk (V j))).op
        (ut (i, j)) *
      (bc X₀ f₀ mf).presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        copen hk (V i) ⊓ copen hk (V j) ⊓ copen hk (V l) ≤ copen hk (V j) ⊓ copen hk (V l))).op
        (ut (j, l)) =
      (bc X₀ f₀ mf).presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        copen hk (V i) ⊓ copen hk (V j) ⊓ copen hk (V l) ≤ copen hk (V i) ⊓ copen hk (V l))).op
        (ut (i, l)) := by
    intro i j l
    have h := stRes_eq_of_restrict hmf (le_rfl : copen hmf (copen hk2m (U3 (i, j, l))) ≤ _)
      (copen_trans_le hk2m hmf (U3 (i, j, l))) (hrel (Sum.inr (i, j, l)))
    have hle1 : copen hk2m (U3 (i, j, l)) ≤ copen hk2m (U2 (i, j)) := fun z hz => hz.1
    have hle2 : copen hk2m (U3 (i, j, l)) ≤ copen hk2m (U2 (j, l)) := fun z hz => ⟨hz.1.2, hz.2⟩
    have hle3 : copen hk2m (U3 (i, j, l)) ≤ copen hk2m (U2 (i, l)) := fun z hz => ⟨hz.1.1, hz.2⟩
    have g1 := stRes_restrict hmf (copen hk2m (U2 (i, j))) (copen hk (U2 (i, j)))
      (copen hk (U3 (i, j, l))) (copen_trans_le hk2m hmf (U2 (i, j)))
      (fun z hz => hz.1) (at' (i, j))
    have g2 := stRes_restrict hmf (copen hk2m (U2 (j, l))) (copen hk (U2 (j, l)))
      (copen hk (U3 (i, j, l))) (copen_trans_le hk2m hmf (U2 (j, l)))
      (fun z hz => ⟨hz.1.2, hz.2⟩) (at' (j, l))
    have g3 := stRes_restrict hmf (copen hk2m (U2 (i, l))) (copen hk (U2 (i, l)))
      (copen hk (U3 (i, j, l))) (copen_trans_le hk2m hmf (U2 (i, l)))
      (fun z hz => ⟨hz.1.1, hz.2⟩) (at' (i, l))
    have r1 := stRes_res (K := K) hmf (A := copen hk2m (U2 (i, j)))
      (A₃ := copen hk2m (U3 (i, j, l))) hle1 (copen hk (U3 (i, j, l)))
      (copen_trans_le hk2m hmf (U3 (i, j, l))) (at' (i, j))
    have r2 := stRes_res (K := K) hmf (A := copen hk2m (U2 (j, l)))
      (A₃ := copen hk2m (U3 (i, j, l))) hle2 (copen hk (U3 (i, j, l)))
      (copen_trans_le hk2m hmf (U3 (i, j, l))) (at' (j, l))
    have r3 := stRes_res (K := K) hmf (A := copen hk2m (U2 (i, l)))
      (A₃ := copen hk2m (U3 (i, j, l))) hle3 (copen hk (U3 (i, j, l)))
      (copen_trans_le hk2m hmf (U3 (i, j, l))) (at' (i, l))
    have ee1 : copen hk (U3 (i, j, l)) ≤ copen hmf (copen hk2m (U2 (i, j))) := fun z hz =>
      hle1 (copen_trans_le hk2m hmf (U3 (i, j, l)) hz)
    have ee2 : copen hk (U3 (i, j, l)) ≤ copen hmf (copen hk2m (U2 (j, l))) := fun z hz =>
      hle2 (copen_trans_le hk2m hmf (U3 (i, j, l)) hz)
    have ee3 : copen hk (U3 (i, j, l)) ≤ copen hmf (copen hk2m (U2 (i, l))) := fun z hz =>
      hle3 (copen_trans_le hk2m hmf (U3 (i, j, l)) hz)
    have key : stRes X₀ f₀ K hmf (copen hk2m (U2 (i, j))) (copen hk (U3 (i, j, l))) ee1 (at' (i, j)) *
        stRes X₀ f₀ K hmf (copen hk2m (U2 (j, l))) (copen hk (U3 (i, j, l))) ee2 (at' (j, l)) =
        stRes X₀ f₀ K hmf (copen hk2m (U2 (i, l))) (copen hk (U3 (i, j, l))) ee3 (at' (i, l)) := by
      rw [← r1, ← r2, ← r3, ← map_mul]
      exact h
    exact Eq.trans (congrArg₂ (· * ·) g1.symm g2.symm) (Eq.trans key g3)
  let c₀ : PicCocycle (fun i => bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ V i) :=
    { u := fun i j => ⟨ut (i, j), vt (i, j), hunit (i, j), (mul_comm _ _).trans (hunit (i, j))⟩
      cocycle := fun i j l => hcoc i j l }
  have hW : ∀ i, bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i =
      bcTower X₀ f₀ mf K ⁻¹ᵁ (bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ V i) :=
    fun i => copen_bcTower_eq hk (V i)
  refine ⟨mf, hk, hmffg, c₀, hW, ?_⟩
  have hu : ∀ i j, ((c₀.pullbackTo (bcTower X₀ f₀ mf K) _ hW).u i j :
      Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i ⊓ bcTower X₀ f₀ k₂ K ⁻¹ᵁ V j)) =
      (cK.u i j : Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ V i ⊓ bcTower X₀ f₀ k₂ K ⁻¹ᵁ V j)) := by
    intro i j
    have h1 := stResK_comp hmf (copen hk2m (U2 (i, j))) (copen hk (U2 (i, j)))
      (bcTower X₀ f₀ k₂ K ⁻¹ᵁ U2 (i, j)) (copen_trans_le hk2m hmf (U2 (i, j)))
      (copen_bcTower_le hk (U2 (i, j))) (copen_bcTower_le hk2m (U2 (i, j))) (at' (i, j))
    exact h1.trans (hat (i, j))
  exact PicCocycle.ext' (funext fun i => funext fun j => Units.ext (hu i j))

end Main

end KLOS.Descent.Glue

end
