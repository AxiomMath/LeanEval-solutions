module

public import LeanEval.Ore.Sporadic.Fi24Big.Label
public import LeanEval.Ore.Sporadic.CertKitBig.Assembly
public import LeanEval.Ore.Sporadic.CertKitBig.Forced
public import LeanEval.Ore.Sporadic.CertKitBig.NonConj

/-!
# Fi24' × CertKitBig: centraliser bounds, orders and non-conjugacy for elements of `J`

From an `Fi24Tables` bundle with `Checks`, the search `Setup` for any pair of path codes is
automatic; `fi24_cent_of_data` bounds `|C_J(g)|`, `fi24_order_of_data` certifies `orderOf g`, and
`fi24_nonconj_*` certify `¬ IsConj g h` (search / label counts), for `g, h : J` given by their
action on the 6 base points.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem length_filter_range (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range N).filter fun q => decide (p q)).length = ((Finset.range N).filter p).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext q
  simp [List.mem_filter]

namespace Fi24Tables

/-- the relabelled image of `g : J` -/
@[expose] noncomputable def img (T : Fi24Tables) (g : J) : Perm (Fin 306936) := T.π * ρ g * T.π⁻¹

theorem img_mem (T : Fi24Tables) (g : J) : T.img g ∈ GpR T.π := (mem_GpR_iff T.π _).2 ⟨g, rfl⟩

theorem img_injective (T : Fi24Tables) : Function.Injective T.img := by
  intro g h hgh
  have : ρ g = ρ h := by
    have := congrArg (fun z => T.π⁻¹ * z * T.π) hgh
    simpa [img, mul_assoc] using this
  exact ρ_injective this

theorem img_mul (T : Fi24Tables) (g h : J) : T.img (g * h) = T.img g * T.img h := by
  simp only [img, map_mul]; group

theorem app_img (T : Fi24Tables) (g : J) {x : ℕ} (hx : x < 306936) :
    app (T.img g) x = app T.π (idx 306936 g (app T.π⁻¹ x)) := by
  unfold img
  rw [app_mul, app_mul, app_ρ g (app_lt _ hx)]

variable {T : Fi24Tables} (C : T.Checks)

/-- the path data of the tables -/
@[expose] def pathR : PathData 306936 6 (GpR T.π) := pathDataOfTrees T.tree (treeFacts C)

theorem labC_inv (C : T.Checks) : ∀ σ ∈ GpR T.π, ∀ p q : ℕ, p < 306936 → q < 306936 →
    T.labC (app σ p) (app σ q) = T.labC p q := by
  intro σ hσ p q hp hq
  rw [labC_eq C (app_lt σ hp) (app_lt σ hq), labC_eq C hp hq]
  exact labR_inv T.π σ hσ p q hp hq

/-- the search configuration (forced levels via `frc`) -/
@[expose] def cfgF (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    (cg cg2 : List PA) : Cfg 306936 6 (List PA) where
  E := pathEnc (pathR C)
  lab := T.labC
  Ts := forcedTs (pathR C) cg2 frc T.pos
  ord := ord
  cg := cg
  cg2 := cg2
  FX := FX
  FXs := FXs

theorem setupF (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ))
    {cg cg2 : List PA} (hg : (pathR C).Valid cg) (hg2 : (pathR C).Valid cg2)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧ app ((pathR C).perm cg ^ e) j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 306936) ∧
      (∀ y ∈ fp.2, y < 306936) ∧ (∀ y < 306936, (y ∈ fp.1 ↔ app ((pathR C).perm cg ^ e) y = y)) ∧
      (∀ y < 306936, (y ∈ fp.2 ↔ app ((pathR C).perm cg2 ^ e) y = y))) :
    Setup (GpR T.π) ((pathR C).perm cg) ((pathR C).perm cg2) (cfgF C ord FXs FX frc cg cg2) where
  hmn := by norm_num
  FX_spec := hFX
  cg_pr := ⟨hg, rfl⟩
  cg2_pr := ⟨hg2, rfl⟩
  lab_inv := labC_inv C
  Ts_mem := fun i hi x t ht => forcedTs_mem (pathR C) cg2 frc T.pos hi x ht
  cover := forced_cover (pathR C) (by norm_num) ⟨hg, rfl⟩ ⟨hg2, rfl⟩ frc T.pos hfrc
    (fun i hi k hk => C.posC i hi k hk) (chain C).1
  base := (chain C).2.1

/-- a path code of the relabelled image of `g`, checked on the 6 base points -/
theorem perm_eq_img (g : J) {cs : List PA} (hv : (pathR C).Valid cs)
    (hbase : ∀ j < 6, (pathR C).ev cs j = app T.π (idx 306936 g (app T.π⁻¹ j))) :
    (pathR C).perm cs = T.img g := by
  have h1 := (pathR C).perm_mem cs hv
  have h2 := T.img_mem g
  have : ((pathR C).perm cs)⁻¹ * T.img g = 1 := by
    apply (chain C).2.1 _ ((GpR T.π).mul_mem ((GpR T.π).inv_mem h1) h2)
    intro j hj
    rw [app_mul, app_img T g (by omega), ← hbase j hj, (pathR C).ev_eq cs hv j (by omega),
      app_inv_app]
  exact inv_mul_eq_one.1 this

theorem fwd_frc (g : J) {cs : List PA} (hv : (pathR C).Valid cs) (frc : ℕ → Option (ℕ × ℕ))
    (hbase : ∀ j < 6, (pathR C).ev cs j = app T.π (idx 306936 g (app T.π⁻¹ j)))
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR C).ev cs z)^[e] j = i) :
    ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧ app ((pathR C).perm cs ^ e) j = i := by
  intro i hi e j hf
  obtain ⟨hji, he⟩ := hfrc i hi e j hf
  refine ⟨hji, ?_⟩
  rw [← iter_ev ⟨hv, rfl⟩ e j (by omega)]
  exact he

/-- **Centraliser bound** `|C_J(g)| ≤ ∏ |A_i|` from the data of one class. -/
theorem fi24_cent_of_data (g : J) {cs : List PA} (hv : (pathR C).Valid cs)
    (hbase : ∀ j < 6, (pathR C).ev cs j = app T.π (idx 306936 g (app T.π⁻¹ j)))
    (ord FXs : ℕ) (FX : List (List ℕ × List ℕ)) (frc : ℕ → Option (ℕ × ℕ)) (A : ℕ → List ℕ)
    (hfrc : ∀ i < 6, ∀ e j, frc i = some (e, j) → j < i ∧
      (fun z => (pathR C).ev cs z)^[e] j = i)
    (hFX : ∀ fp ∈ FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < 306936) ∧
      (∀ y ∈ fp.2, y < 306936) ∧ (∀ y < 306936, (y ∈ fp.1 ↔ app ((pathR C).perm cs ^ e) y = y)) ∧
      (∀ y < 306936, (y ∈ fp.2 ↔ app ((pathR C).perm cs ^ e) y = y)))
    (hcls : ∀ i < 6, ∀ t ∈ forcedTs (pathR C) cs frc T.pos i [],
      (pathR C).ev t i ∈ A i ∨ (cfgF C ord FXs FX frc cs cs).condK i [] t = false ∨
      (cfgF C ord FXs FX frc cs cs).sub (6 - 1 - i) (i + 1) t = 0) :
    Nat.card (Subgroup.centralizer ({g} : Set J)) ≤ Nprod A 0 6 := by
  classical
  have hτ := perm_eq_img C g hv hbase
  have hτG : (pathR C).perm cs ∈ GpR T.π := (pathR C).perm_mem cs hv
  have S := setupF C ord FXs FX frc hv hv (fwd_frc C g hv frc hbase hfrc) hFX
  have hb := cent_card_le hτG S A hcls
  refine le_trans ?_ hb
  let f : Subgroup.centralizer ({g} : Set J) →
      Subgroup.centralizer ({(⟨(pathR C).perm cs, hτG⟩ : GpR T.π)} : Set (GpR T.π)) :=
    fun c => ⟨⟨T.img c.1, T.img_mem c.1⟩, by
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      apply Subtype.ext
      show (pathR C).perm cs * T.img c.1 = T.img c.1 * (pathR C).perm cs
      rw [hτ, ← T.img_mul, ← T.img_mul]
      have := Subgroup.mem_centralizer_iff.1 c.2 g (Set.mem_singleton _)
      rw [this]⟩
  refine Nat.card_le_card_of_injective f fun a b hab => ?_
  have h1 : T.img a.1 = T.img b.1 := congrArg (fun z => (z.1 : GpR T.π).1) hab
  exact Subtype.ext (T.img_injective h1)

/-- **Order certificate.** -/
theorem fi24_order_of_data (g : J) {cs : List PA} (hv : (pathR C).Valid cs)
    (hbase : ∀ j < 6, (pathR C).ev cs j = app T.π (idx 306936 g (app T.π⁻¹ j)))
    {o : ℕ} (ho : 0 < o) (h1 : ∀ j < 6, (fun z => (pathR C).ev cs z)^[o] j = j)
    (h2 : ∀ p ∈ Nat.primeFactorsList o, ∃ j < 6, (fun z => (pathR C).ev cs z)^[o / p] j ≠ j) :
    orderOf g = o := by
  have hτ := perm_eq_img C g hv hbase
  have hτG : (pathR C).perm cs ∈ GpR T.π := (pathR C).perm_mem cs hv
  have h3 : orderOf ((pathR C).perm cs) = o := by
    refine orderOf_eq_of_base (m := 6) (chain C).2.1 hτG ho (fun j hj => ?_) (fun p hp hpo => ?_)
    · rw [← iter_ev ⟨hv, rfl⟩ o j (by omega)]; exact h1 j hj
    · obtain ⟨j, hj, hne⟩ := h2 p ((Nat.mem_primeFactorsList ho.ne').2 ⟨hp, hpo⟩)
      refine ⟨j, hj, ?_⟩
      rw [← iter_ev ⟨hv, rfl⟩ (o / p) j (by omega)]; exact hne
  rw [hτ] at h3
  have h4 : orderOf (T.img g) = orderOf g := by
    unfold img
    have e1 := orderOf_injective (MulAut.conj T.π).toMonoidHom (MulAut.conj T.π).injective (ρ g)
    have e2 := orderOf_injective ρ ρ_injective g
    simpa [e2] using e1
  rw [← h4]; exact h3

/-- computable label count of the permutation coded by `cs` -/
def cntF (cs : List PA) (e c : ℕ) : ℕ :=
  ((List.range 306936).filter fun q => T.labC q ((fun z => (pathR C).ev cs z)^[e] q) = c).length

theorem cntF_eq {cs : List PA} (hv : (pathR C).Valid cs) (e c : ℕ) :
    cntF C cs e c = labCount T.labC 306936 ((pathR C).perm cs) e c := by
  classical
  unfold cntF labCount
  have : ((List.range 306936).filter fun q =>
      T.labC q ((fun z => (pathR C).ev cs z)^[e] q) = c) =
      ((List.range 306936).filter fun q => T.labC q (app ((pathR C).perm cs ^ e) q) = c) := by
    apply List.filter_congr
    intro q hq
    rw [List.mem_range] at hq
    rw [iter_ev ⟨hv, rfl⟩ e q hq]
  rw [this]
  exact length_filter_range 306936 (fun q => T.labC q (app ((pathR C).perm cs ^ e) q) = c)

/-- no `y` of `J` conjugates `g` to `h` if the label counts of their images differ -/
theorem not_isConj_of_count_ne (C : T.Checks) (g h : J) (e c : ℕ)
    (hne : labCount T.labC 306936 (T.img g) e c ≠ labCount T.labC 306936 (T.img h) e c) :
    ¬ IsConj g h := by
  intro hc
  obtain ⟨u, hu⟩ := isConj_iff.1 hc
  refine no_transporter_of_count_ne (Gp := GpR T.π) (labC_inv C) (g := T.img g) (g2 := T.img h)
    e c hne ⟨T.img u, T.img_mem u, ?_⟩
  rw [← T.img_mul, ← T.img_mul, ← hu]
  simp only [img, map_mul, map_inv]; group

/-- **Non-conjugacy certificate**: path codes for `g`, `h` whose label counts differ. -/
theorem fi24_nonconj_of_data (g h : J) {cs ds : List PA} (hv : (pathR C).Valid cs)
    (hw : (pathR C).Valid ds)
    (hbase : ∀ j < 6, (pathR C).ev cs j = app T.π (idx 306936 g (app T.π⁻¹ j)))
    (hbase' : ∀ j < 6, (pathR C).ev ds j = app T.π (idx 306936 h (app T.π⁻¹ j)))
    (e c : ℕ) (hne : cntF C cs e c ≠ cntF C ds e c) : ¬ IsConj g h := by
  refine not_isConj_of_count_ne C g h e c ?_
  rw [← perm_eq_img C g hv hbase, ← perm_eq_img C h hw hbase', ← cntF_eq C hv, ← cntF_eq C hw]
  exact hne

/-- orders of images agree with orders in `J` -/
theorem orderOf_img (g : J) : orderOf (T.img g) = orderOf g := by
  unfold img
  have e1 := orderOf_injective (MulAut.conj T.π).toMonoidHom (MulAut.conj T.π).injective (ρ g)
  have e2 := orderOf_injective ρ ρ_injective g
  simpa [e2] using e1

end Fi24Tables

end CFSG.LeanEval.Ore.Fi24S
