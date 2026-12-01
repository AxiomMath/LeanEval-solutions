module

public import LeanEval.Ore.Sporadic.E6Two.SSRho

/-!
# The permutation action of `G` on the 119 points `T₀ e • e₇`
-/

public section

namespace CFSG.LeanEval.Ore.E6Two

open CFSG.LeanEval.Ore.SS

variable {k : Type*} [Field k] {Gam : Type*} [Group Gam] [Finite Gam]
  {mat : Gam →* Module.End k (Fin 27 →₀ k)} {ω : k} {G : Subgroup Gam} {D : SSData}

/-- Everything needed to define the action. -/
structure ActCtx (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k) (G : Subgroup Gam)
    (D : SSData) (gens : Fin 24 → Gam) : Prop where
  H : SSHyp mat ω G D
  hfix : D.fixOK = true
  hdist : D.distOK = true
  hm : D.m = 7
  hlen0 : D.lenT 0 = 119
  hG : G = Subgroup.closure (Set.range gens)
  hgen : ∀ i : Fin 24, PRG mat ω (D.Xg i) (gens i)
  hX24 : 24 ≤ D.X.length

variable {gens : Fin 24 → Gam}

/-- The point `T₀ e • e₇`. -/
@[expose] noncomputable def Pt (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k) (G : Subgroup Gam)
    (D : SSData) (e : ℕ) : Fin 27 →₀ k := mat (dec mat ω G (D.Tg 0 e)) (b0 k)

theorem Pt_colBits (C : ActCtx mat ω G D gens) {e e' : ℕ} (he : e < D.lenT 0) (he' : e' < D.lenT 0)
    (h : Pt mat ω G D e = Pt mat ω G D e') : SSData.colBits (D.Tg 0 e) = SSData.colBits (D.Tg 0 e') := by
  obtain ⟨⟨g, hg, hgc⟩, -⟩ := C.H.T_mem 0 (by have := C.hm; omega) _ e he rfl
  obtain ⟨⟨g', hg', hgc'⟩, -⟩ := C.H.T_mem 0 (by have := C.hm; omega) _ e' he' rfl
  unfold Pt at h
  rw [dec_eq mat ω G C.H.inj hg hgc, dec_eq mat ω G C.H.inj hg' hgc'] at h
  unfold SSData.colBits
  apply List.map_congr_left
  intro a ha
  have ha' : a < 27 := List.mem_range.1 ha
  have := DFunLike.congr_fun h ⟨a, ha'⟩
  have h1 : mat g (b0 k) ⟨a, ha'⟩ = entry (mat g) ⟨a, ha'⟩ 7 := rfl
  have h2 : mat g' (b0 k) ⟨a, ha'⟩ = entry (mat g') ⟨a, ha'⟩ 7 := rfl
  rw [h1, h2, hgc ⟨a, ha'⟩ 7, hgc' ⟨a, ha'⟩ 7] at this
  unfold val at this
  obtain ⟨e1, e2⟩ := bk_pair_inj C.H.h2 C.H.hω this
  exact Prod.ext e1 e2

theorem Pt_inj (C : ActCtx mat ω G D gens) {e e' : ℕ} (he : e < D.lenT 0) (he' : e' < D.lenT 0)
    (h : Pt mat ω G D e = Pt mat ω G D e') : e = e' := by
  have hd := C.hdist
  unfold SSData.distOK at hd
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hd
  rcases lt_trichotomy e e' with hlt | heq | hgt
  · exact absurd (Pt_colBits C he he' h).symm (hd e' he' e hlt)
  · exact heq
  · exact absurd (Pt_colBits C he he' h) (hd e he e' hgt)

theorem lt0 (C : ActCtx mat ω G D gens) (e : Fin 119) : e.1 < D.lenT 0 := by
  rw [C.hlen0]; exact e.2

theorem Pt_closed (C : ActCtx mat ω G D gens) {g : Gam} (hg : g ∈ G) {e : ℕ} (he : e < D.lenT 0) :
    ∃ e' < D.lenT 0, mat g (Pt mat ω G D e) = Pt mat ω G D e' := by
  have hm0 : 0 < D.m := by have := C.hm; omega
  obtain ⟨⟨t, ht, htc⟩, -⟩ := C.H.T_mem 0 hm0 _ e he rfl
  have hGsub := C.H.G_sub gens C.hG C.hgen C.hX24
  have hmem := hGsub (G.mul_mem hg ht)
  rw [C.hm] at hmem
  obtain ⟨t', ht', s, hs, hts⟩ := hmem
  obtain ⟨e', he', rfl⟩ := (mem_Tl D).1 ht'
  refine ⟨e', he', ?_⟩
  have hsfix := sift_fix C.H C.hfix 6 1 le_rfl (by rw [C.hm]) s hs
  unfold Pt
  rw [dec_eq mat ω G C.H.inj ht htc]
  have := congrArg (fun x => mat x (b0 k)) hts
  simp only [map_mul, Module.End.mul_apply, hsfix] at this
  exact this

section Action

open Classical in
/-- The action of `G` on the 119 points. -/
@[expose] noncomputable def act (mat : Gam →* Module.End k (Fin 27 →₀ k)) (ω : k) (G : Subgroup Gam)
    (D : SSData) (g : G) (e : Fin 119) : Fin 119 :=
  if h : ∃ e' : Fin 119, mat g (Pt mat ω G D e.1) = Pt mat ω G D e'.1 then h.choose else e

variable (C : ActCtx mat ω G D gens)
include C

theorem act_spec (g : G) (e : Fin 119) :
    mat g (Pt mat ω G D e.1) = Pt mat ω G D (act mat ω G D g e).1 := by
  have h : ∃ e' : Fin 119, mat g (Pt mat ω G D e.1) = Pt mat ω G D e'.1 := by
    obtain ⟨e', he', h⟩ := Pt_closed C g.2 (lt0 C e)
    exact ⟨⟨e', by rw [C.hlen0] at he'; exact he'⟩, h⟩
  unfold act
  rw [dif_pos h]
  exact h.choose_spec

theorem act_unique (g : G) (e e' : Fin 119)
    (h : mat g (Pt mat ω G D e.1) = Pt mat ω G D e'.1) : act mat ω G D g e = e' :=
  Fin.ext (Pt_inj C (lt0 C _) (lt0 C _) ((act_spec C g e).symm.trans h))

theorem act_mul (g h : G) (e : Fin 119) : act mat ω G D (g * h) e = act mat ω G D g (act mat ω G D h e) := by
  refine act_unique C _ _ _ ?_
  rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, act_spec C h e, act_spec C g]

theorem act_one (e : Fin 119) : act mat ω G D 1 e = e := by
  refine act_unique C _ _ _ ?_
  simp

/-- The permutation of an element. -/
@[expose] noncomputable def rhoFun (g : G) : Equiv.Perm (Fin 119) where
  toFun := act mat ω G D g
  invFun := act mat ω G D g⁻¹
  left_inv := fun e => by rw [← act_mul C, inv_mul_cancel, act_one C]
  right_inv := fun e => by rw [← act_mul C, mul_inv_cancel, act_one C]

theorem rhoFun_apply (g : G) (e : Fin 119) : rhoFun C g e = act mat ω G D g e := by
  simp only [rhoFun, Equiv.coe_fn_mk]

/-- The permutation representation of `G` on the 119 points. -/
@[expose] noncomputable def rho : G →* Equiv.Perm (Fin 119) :=
  MonoidHom.mk' (rhoFun C) fun g h => Equiv.ext fun e => by
    rw [Equiv.Perm.mul_apply, rhoFun_apply, rhoFun_apply, rhoFun_apply, act_mul C]

theorem rho_apply (g : G) (e : Fin 119) : rho C g e = act mat ω G D g e := by
  unfold rho
  rw [MonoidHom.mk'_apply]
  exact rhoFun_apply C g e

theorem rho_eq_of (g : G) (e e' : Fin 119) (h : mat g (Pt mat ω G D e.1) = Pt mat ω G D e'.1) :
    rho C g e = e' := by rw [rho_apply]; exact act_unique C g e e' h

theorem gens_mem (i : Fin 24) : gens i ∈ G := by
  rw [C.hG]; exact Subgroup.subset_closure ⟨i, rfl⟩

/-- The action of a generator is read off the level-`0` Schreier data. -/
theorem rho_gen (i : Fin 24) (e : Fin 119) :
    (rho C ⟨gens i, gens_mem C i⟩ e).1 = (((D.sch.getD 0 []).getD i.1 []).getD e.1 (0, [])).1 := by
  have hm0 : 0 < D.m := by have := C.hm; omega
  have hX : i.1 < D.X.length := by have := C.hX24; omega
  obtain ⟨he', s, hs, heq⟩ := C.H.sch_eq 0 hm0 i.1 hX (Nat.zero_le _) e.1 (lt0 C e)
  have hdx : dec mat ω G (D.Xg i.1) = gens i :=
    dec_eq mat ω G C.H.inj (gens_mem C i) (C.hgen i)
  rw [hdx] at heq
  have hsfix := sift_fix C.H C.hfix (D.m - 1) 1 le_rfl (by omega) s (by
    have : D.m - (0 + 1) = D.m - 1 := rfl
    rw [zero_add] at hs; exact hs)
  have hr : rho C ⟨gens i, gens_mem C i⟩ e =
      ⟨(((D.sch.getD 0 []).getD i.1 []).getD e.1 (0, [])).1, by have := C.hlen0; omega⟩ := by
    apply rho_eq_of
    show mat (gens i) (Pt mat ω G D e.1) = Pt mat ω G D _
    unfold Pt
    have := congrArg (fun x => mat x (b0 k)) heq
    simp only [map_mul, Module.End.mul_apply, hsfix] at this
    exact this
  rw [hr]

end Action

end CFSG.LeanEval.Ore.E6Two
