module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.TwistedElimData

/-! # The bijection `Ψ` (NS12, Lemma "Ψ bijective") -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

variable {S : Type u} [Group S] {I : Type u} [Fintype I] [DecidableEq I]

/-- Triangular maps are bijective: if `rk` is injective, the `e`-th coordinate of `F` depends only
on the coordinates `u` with `rk e ≤ rk u`, and is a bijective function of the `e`-th coordinate when
the coordinates `u` with `rk e < rk u` are fixed, then `F` is bijective.  (Injectivity of `rk` is
needed: with ties the statement is false.) -/
theorem triangular_bijective {J : Type*} [Finite J] [DecidableEq J] {S : Type*} (rk : J → ℕ)
    (hrk : Function.Injective rk)
    (F : (J → S) → (J → S))
    (hdep : ∀ η η' e, (∀ u, rk e ≤ rk u → η u = η' u) → F η e = F η' e)
    (hbij : ∀ η e, Function.Bijective fun s : S => F (Function.update η e s) e) :
    Function.Bijective F := by
  have hlt : ∀ {e u : J}, rk e ≤ rk u → u ≠ e → rk e < rk u := fun h hne =>
    lt_of_le_of_ne h fun h' => hne (hrk h'.symm)
  constructor
  · intro η η' hF
    have hwf : WellFounded fun a b : J => rk b < rk a :=
      Finite.wellFounded_of_trans_of_irrefl _
    have key : ∀ e, η e = η' e := by
      intro e
      induction e using hwf.induction with
      | _ e ih =>
        have h1 : F (Function.update η e (η' e)) e = F η' e := by
          apply hdep
          intro u hu
          by_cases hue : u = e
          · subst hue; simp
          · rw [Function.update_of_ne hue]; exact ih u (hlt hu hue)
        refine (hbij η e).1 ?_
        simp only [Function.update_eq_self]
        rw [h1, ← hF]
    exact funext key
  · intro z
    haveI := Fintype.ofFinite J
    set M := Finset.univ.sup rk with hM
    have hQ : ∀ m k, M + 1 ≤ k + m → ∃ η : J → S, ∀ e, k ≤ rk e → F η e = z e := by
      intro m
      induction m with
      | zero =>
        intro k hk
        refine ⟨z, fun e he => ?_⟩
        have : rk e ≤ M := Finset.le_sup (f := rk) (Finset.mem_univ e)
        omega
      | succ m ih =>
        intro k hk
        obtain ⟨η, hη⟩ := ih (k + 1) (by omega)
        by_cases h : ∃ e, rk e = k
        · obtain ⟨e, he⟩ := h
          obtain ⟨x, hx⟩ := (hbij η e).2 (z e)
          refine ⟨Function.update η e x, fun u hu => ?_⟩
          by_cases hue : u = e
          · subst hue; exact hx
          · have hku : k + 1 ≤ rk u := by
              rcases hu.lt_or_eq with h' | h'
              · omega
              · exact absurd (hrk (h'.symm.trans he.symm)) hue
            rw [← hη u hku]
            apply hdep
            intro v hv
            have hve : v ≠ e := fun hve => by subst hve; omega
            rw [Function.update_of_ne hve]
        · refine ⟨η, fun u hu => hη u ?_⟩
          rcases hu.lt_or_eq with h' | h'
          · omega
          · exact absurd ⟨u, h'.symm⟩ h
    obtain ⟨η, hη⟩ := hQ (M + 1) 0 (by omega)
    exact ⟨η, funext fun e => hη e (Nat.zero_le _)⟩

/-- Replacing one factor of a `prodFin` multiplies it on both sides by constants. -/
theorem prodFin_update_affine {G : Type*} [Group G] : ∀ {n : ℕ} (g : Fin n → G) (i : Fin n),
    ∃ A B : G, ∀ x, prodFin (Function.update g i x) = A * x * B
  | 0, _, i => i.elim0
  | n + 1, g, i => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨1, prodFin fun k : Fin n => g k.succ, fun x => ?_⟩
      rw [prodFin_succ]
      simp [Function.update_of_ne (Fin.succ_ne_zero _)]
    | succ i' =>
      obtain ⟨A, B, h⟩ := prodFin_update_affine (fun k : Fin n => g k.succ) i'
      refine ⟨g 0 * A, B, fun x => ?_⟩
      rw [prodFin_succ, Function.update_of_ne (Fin.succ_ne_zero i').symm]
      have : (fun k : Fin n => Function.update g i'.succ x k.succ) =
          Function.update (fun k => g k.succ) i' x := by
        funext k
        by_cases hk : k = i'
        · subst hk; simp
        · rw [Function.update_of_ne hk, Function.update_of_ne ((Fin.succ_injective _).ne hk)]
      rw [this, h]; group

theorem prodFin_apply {G : Type*} [Group G] {n : ℕ} {ι : Type*} (f : Fin n → ι → G) (s : ι) :
    prodFin f s = prodFin fun j => f j s := by
  simp [prodFin, Pi.list_prod_apply, List.map_ofFn, Function.comp_def]

namespace ElimData

open scoped Classical

variable {L : ℕ} {σ : Fin L → Equiv.Perm I} {a : Fin L → I → MulAut S} {r : I → ℕ} {t : I}
  (E : ElimData σ a r t)

/-- Representative slots. -/
abbrev Rep (E : ElimData σ a r t) : Type u := {p : Fin L × I // E.δ p.1 p.2 = p.2}
/-- Non-representative slots. -/
abbrev NRep (E : ElimData σ a r t) : Type u := {p : Fin L × I // E.δ p.1 p.2 ≠ p.2}

theorem Sp_nonrep {q : Fin L × I} (h : E.Sp q) : E.δ q.1 q.2 ≠ q.2 := by
  have := E.hι q.2 h.1
  rwa [← h.2] at this

/-- The map `Θ`. -/
noncomputable def thetaMap (y : Fin L → I → S) : (E.Rep → S) × (E.NRep → S) :=
  ((fun c : E.Rep => y c.1.1 c.1.2),
   (fun k : E.NRep => ((y k.1.1)⁻¹ * twAct (σ k.1.1) (a k.1.1) (y k.1.1)) k.1.2))

theorem thetaMap_bijective : Function.Bijective (thetaMap E : (Fin L → I → S) → _) :=
  theta_bijective σ a E.δ E.hδ1 E.hδ2

/-- The non-representative data extended by `1` at representatives. -/
noncomputable def dd (d : E.NRep → S) (q : Fin L × I) : S :=
  if h : E.δ q.1 q.2 = q.2 then 1 else d ⟨q, h⟩

/-- The derivative at every slot, recovered from the `Θ`-data. -/
noncomputable def Dfull (c : E.Rep → S) (d : E.NRep → S) (q : Fin L × I) : S :=
  if h : E.δ q.1 q.2 = q.2 then
    (c ⟨q, h⟩)⁻¹ * E.θ q.1 q.2 (c ⟨q, h⟩) *
      ((E.ks q.1 q.2).map fun p => (p.2 (E.dd d (q.1, p.1)))⁻¹).prod
  else d ⟨q, h⟩

/-- The derivative product at `s` from the `Θ`-data. -/
noncomputable def Tfull (c : E.Rep → S) (d : E.NRep → S) (s : I) : S :=
  prodFin fun j => E.Dfull c d (j, s)

theorem Dfull_thetaMap (y : Fin L → I → S) (q : Fin L × I) :
    E.Dfull (E.thetaMap y).1 (E.thetaMap y).2 q =
      (y q.1 q.2)⁻¹ * a q.1 q.2 (y q.1 (σ q.1 q.2)) := by
  unfold Dfull
  split_ifs with h
  · rw [E.hks_val q.1 q.2 h (y q.1)]
    congr 1
    congr 1
    apply List.map_congr_left
    intro p hp
    have hk := (E.hks_mem q.1 q.2 p.1 h).1 (List.mem_map_of_mem hp)
    have hne : E.δ q.1 p.1 ≠ p.1 := by rw [hk.1]; exact fun h' => hk.2 h'.symm
    simp [dd, hne, thetaMap, twAct]
  · simp [thetaMap, twAct]

theorem twDeriv_eq (y : Fin L → I → S) (s : I) :
    twDeriv σ a y s = E.Tfull (E.thetaMap y).1 (E.thetaMap y).2 s := by
  unfold twDeriv Tfull
  rw [prodFin_apply]
  congr 1
  funext j
  rw [Dfull_thetaMap]
  rfl

end ElimData

namespace ElimData

open scoped Classical

variable {L : ℕ} {σ : Fin L → Equiv.Perm I} {a : Fin L → I → MulAut S} {r : I → ℕ} {t : I}
  (E : ElimData σ a r t)

/-- Reassemble `Θ`-data from the free coordinates `V` and the special derivatives `η`. -/
noncomputable def assemble (V : E.Var → S) (η : {s : I // s ≠ t} → S) :
    (E.Rep → S) × (E.NRep → S) :=
  (fun c => V ⟨c.1, fun h => E.Sp_nonrep h c.2⟩,
   fun k => if h : E.Sp k.1 then η ⟨k.1.2, h.1⟩ else V ⟨k.1, h⟩)

/-- The map from `Θ`-data to (free coordinates, derivative products). -/
noncomputable def lam (x : (E.Rep → S) × (E.NRep → S)) :
    (E.Var → S) × ({s : I // s ≠ t} → S) :=
  (fun v => if h : E.δ v.1.1 v.1.2 = v.1.2 then x.1 ⟨v.1, h⟩ else x.2 ⟨v.1, h⟩,
   fun s => E.Tfull x.1 x.2 s.1)

theorem psi_eq (y : Fin L → I → S) :
    (((fun v : E.Var => E.val y (Sum.inl v.1)), fun s : {s : I // s ≠ t} => twDeriv σ a y s.1)) =
      E.lam (E.thetaMap y) := by
  refine Prod.ext (funext fun v => ?_) (funext fun s => E.twDeriv_eq y s.1)
  by_cases h : E.δ v.1.1 v.1.2 = v.1.2
  · simp [val, lam, thetaMap, h]
  · simp [val, lam, thetaMap, h, twAct]

theorem lam_assemble_fst (V : E.Var → S) (η : {s : I // s ≠ t} → S) :
    (E.lam (E.assemble V η)).1 = V := by
  funext v
  by_cases h : E.δ v.1.1 v.1.2 = v.1.2
  · simp [lam, assemble, h]
  · simp [lam, assemble, h, v.2]

theorem assemble_lam (x : (E.Rep → S) × (E.NRep → S)) :
    x = E.assemble (E.lam x).1 (fun s => x.2 ⟨(E.ι s.1, s.1), E.hι s.1 s.2⟩) := by
  refine Prod.ext (funext fun c => ?_) (funext fun k => ?_)
  · simp [assemble, lam, c.2]
  · simp only [assemble]
    split_ifs with h
    · exact congrArg x.2 (Subtype.ext (Prod.ext h.2 rfl))
    · simp [lam, k.2]

/-- The triangular map in the special derivatives. -/
noncomputable def Fmap (V : E.Var → S) (η : {s : I // s ≠ t} → S) :
    {s : I // s ≠ t} → S :=
  (E.lam (E.assemble V η)).2

theorem Dfull_asm_sp (V : E.Var → S) (η : {s : I // s ≠ t} → S) {j : Fin L} {s : I} (hs : s ≠ t)
    (h : j = E.ι s) :
    E.Dfull (E.assemble V η).1 (E.assemble V η).2 (j, s) = η ⟨s, hs⟩ := by
  have hsp : E.Sp (j, s) := ⟨hs, h⟩
  have hnr := E.Sp_nonrep hsp
  simp [Dfull, assemble, hnr, hsp]

theorem Dfull_asm_congr (V : E.Var → S) (η η' : {s : I // s ≠ t} → S) {j : Fin L} {s : I}
    (hs : s ≠ t) (hj : j ≠ E.ι s) (h : ∀ u : {s : I // s ≠ t}, r s < r u.1 → η u = η' u) :
    E.Dfull (E.assemble V η).1 (E.assemble V η).2 (j, s) =
      E.Dfull (E.assemble V η').1 (E.assemble V η').2 (j, s) := by
  by_cases hr : E.δ j s = s
  · simp only [Dfull, dif_pos hr]
    refine congrArg (fun z => _ * z) (congrArg List.prod (List.map_congr_left ?_))
    intro p hp
    have hk := (E.hks_mem j s p.1 hr).1 (List.mem_map_of_mem hp)
    have hne : E.δ j p.1 ≠ p.1 := by rw [hk.1]; exact fun h' => hk.2 h'.symm
    simp only [dd, dif_neg hne]
    by_cases hsp : E.Sp (j, p.1)
    · simp only [assemble, dif_pos hsp]
      congr 2
      apply h
      have h1 := E.hδmin j p.1
      rw [hk.1] at h1
      refine lt_of_le_of_ne h1 fun h2 => hk.2 (E.hr h2).symm
    · simp [assemble, hsp]
  · have hsp : ¬ E.Sp (j, s) := fun hh => hj hh.2
    simp [Dfull, assemble, hr, hsp]

theorem Fmap_dep (hrr : True) (V : E.Var → S) (η η' : {s : I // s ≠ t} → S) (e : {s : I // s ≠ t})
    (h : ∀ u : {s : I // s ≠ t}, r e.1 ≤ r u.1 → η u = η' u) :
    E.Fmap V η e = E.Fmap V η' e := by
  unfold Fmap lam Tfull
  show prodFin _ = prodFin _
  congr 1
  funext j
  by_cases hj : j = E.ι e.1
  · rw [E.Dfull_asm_sp V η e.2 hj, E.Dfull_asm_sp V η' e.2 hj]
    exact h e le_rfl
  · exact E.Dfull_asm_congr V η η' e.2 hj fun u hu => h u hu.le

theorem Fmap_bij (V : E.Var → S) (η : {s : I // s ≠ t} → S) (e : {s : I // s ≠ t}) :
    Function.Bijective fun x : S => E.Fmap V (Function.update η e x) e := by
  classical
  have hfun : ∀ x : S, (fun j => E.Dfull (E.assemble V (Function.update η e x)).1
      (E.assemble V (Function.update η e x)).2 (j, e.1)) =
      Function.update (fun j => E.Dfull (E.assemble V η).1 (E.assemble V η).2 (j, e.1))
        (E.ι e.1) x := by
    intro x
    funext j
    by_cases hj : j = E.ι e.1
    · subst hj
      rw [Function.update_self, E.Dfull_asm_sp V _ e.2 rfl]
      simp
    · rw [Function.update_of_ne hj]
      apply E.Dfull_asm_congr V _ _ e.2 hj
      intro u hu
      have hue : u ≠ e := fun h' => by subst h'; omega
      rw [Function.update_of_ne hue]
  obtain ⟨A, B, h⟩ := prodFin_update_affine
    (fun j => E.Dfull (E.assemble V η).1 (E.assemble V η).2 (j, e.1)) (E.ι e.1)
  have key : (fun x : S => E.Fmap V (Function.update η e x) e) = fun x => A * x * B := by
    funext x
    unfold Fmap lam Tfull
    show prodFin _ = _
    rw [hfun x, h x]
  rw [key]
  exact (Equiv.mulRight B).bijective.comp (Equiv.mulLeft A).bijective

theorem lam_bijective : Function.Bijective (E.lam : (E.Rep → S) × (E.NRep → S) → _) := by
  have hF : ∀ V : E.Var → S, Function.Bijective (E.Fmap V) := fun V =>
    triangular_bijective (fun s : {s : I // s ≠ t} => r s.1)
      (fun x y h => Subtype.ext (E.hr h)) (E.Fmap V)
      (fun η η' e h => E.Fmap_dep trivial V η η' e h) (fun η e => E.Fmap_bij V η e)
  have hlam : ∀ V η, E.lam (E.assemble V η) = (V, E.Fmap V η) := fun V η =>
    Prod.ext (E.lam_assemble_fst V η) rfl
  constructor
  · intro x x' hx
    set V := (E.lam x).1 with hV
    set η := fun s : {s : I // s ≠ t} => x.2 ⟨(E.ι s.1, s.1), E.hι s.1 s.2⟩ with hη
    set η' := fun s : {s : I // s ≠ t} => x'.2 ⟨(E.ι s.1, s.1), E.hι s.1 s.2⟩ with hη'
    have hV' : (E.lam x').1 = V := by rw [← hx]
    have e1 := E.assemble_lam x
    have e2 := E.assemble_lam x'
    have l1 : E.lam x = (V, E.Fmap V η) := by
      rw [← hlam]; exact congrArg E.lam e1
    have l2 : E.lam x' = (V, E.Fmap V η') := by
      have := congrArg E.lam e2
      rw [hV', hlam] at this
      exact this
    have h2 : E.Fmap V η = E.Fmap V η' := (Prod.mk.inj (l1.symm.trans (hx.trans l2))).2
    have h3 : η = η' := (hF V).1 h2
    calc x = E.assemble V η := e1
      _ = E.assemble V η' := by rw [h3]
      _ = x' := by rw [← hV'] at *; exact e2.symm
  · rintro ⟨V, z⟩
    obtain ⟨η, hη⟩ := (hF V).2 z
    exact ⟨E.assemble V η, by rw [hlam, hη]⟩

end ElimData

open ElimData in
/-- **Lemma "Ψ bijective"** (NS12): the map `y ↦ (y|_C, D|_{K'}, (D-product at s)_{s ≠ t})`, i.e. the
values of `val` at the non-special slots together with the parameters, is a bijection. -/
theorem psi0_bijective {L : ℕ} {σ : Fin L → Equiv.Perm I} {a : Fin L → I → MulAut S} {r : I → ℕ}
    {t : I} (E : ElimData σ a r t) :
    Function.Bijective fun y : Fin L → I → S =>
      ((fun v : E.Var => E.val y (Sum.inl v.1)), fun s : {s : I // s ≠ t} => twDeriv σ a y s.1) := by
  have : (fun y : Fin L → I → S =>
      ((fun v : E.Var => E.val y (Sum.inl v.1)),
        fun s : {s : I // s ≠ t} => twDeriv σ a y s.1)) = E.lam ∘ E.thetaMap :=
    funext fun y => E.psi_eq y
  rw [this]
  exact E.lam_bijective.comp E.thetaMap_bijective

end NikolovSegal.RelComm
