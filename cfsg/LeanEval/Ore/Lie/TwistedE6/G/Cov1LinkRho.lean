module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfLel
public import LeanEval.Ore.Lie.TwistedE6.G.DirtMat
public import LeanEval.Ore.Lie.TwistedE6.G.RGNode1

/-!
# ²E₆(3), node 1: the `SL₂` factor of `Node1Pi` as a word of letters (link for the pure-`A₁` core sources)

`TwistedE6Core.rho hθ j3 (uSL a) = lel E hFr (1, c)` and `rho hθ j3 (vSL a) = lel E hFr (8, c)` for `a = E.phi c`,
`c ∈ F₃ ⊂ F₉`; hence `rho` of a word of elementary matrices is the word `gw`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LeanEval.Ore.TwistedE6Core CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal CFSG.LieType.CurtisTits CFSG.LieType.Chevalley
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

/-- the element of `Apar θ j3` given by `E.phi c`, `c ∈ F₃` -/
@[expose] def parE (c : F9) (hc : c.b = 0) : Apar θ j3 :=
  ⟨E.phi c, by
    show θ (E.phi c) = E.phi c
    rw [Emb.theta E hFr, F9.cube_of_b c hc]⟩

theorem e6Root_one : e6Root 1 = Pi.single (nd 1) 1 := by decide +kernel
theorem e6Root_eight : e6Root 8 = -Pi.single (nd 1) 1 := by decide +kernel


theorem good_one (c : F9) (hc : c.b = 0) : Good (1, c) := ⟨by norm_num, fun _ => hc⟩
theorem good_eight (c : F9) (hc : c.b = 0) : Good (8, c) := ⟨by norm_num, fun _ => hc⟩
theorem rhoIdx_one : rhoIdx 1 = 1 := by decide +kernel
theorem rhoIdx_eight : rhoIdx 8 = 8 := by decide +kernel

theorem mat_ext [Finite k] {g h : fixedGroup k θ} (H : mat g = mat h) : g = h :=
  Subtype.ext (Subtype.ext (Units.ext H))

variable (hθ : ∀ c, θ (θ c) = c) [Finite k]

theorem cov1_rho_u (c : F9) (hc : c.b = 0) :
    TwistedE6Core.rho hθ j3 (uSL (parE E hFr c hc)) = lel E hFr (1, c) := by
  apply mat_ext
  have h1 := mat_xx hθ j3 (parE E hFr c hc)
  change mat (xx hθ j3 (parE E hFr c hc)) = emap (lel E hFr (1, c))
  have hr := rootOp_eq (k := k) E (j := 1) (by norm_num)
  have e : Tag.E6.rootCertificate.root 1 = Pi.single (nd 1) 1 := e6Root_one
  rw [e] at hr
  rw [h1, endo_lel E hFr (good_one c hc), lmat, if_pos rhoIdx_one, map_add, map_one, Psi_smul,
    ← hr]
  simp [par, par', Eo, Eo', nodeR, parE, j3]


theorem cov1_rho_v (c : F9) (hc : c.b = 0) :
    TwistedE6Core.rho hθ j3 (vSL (parE E hFr c hc)) = lel E hFr (8, c) := by
  apply mat_ext
  have h1 := mat_yy hθ j3 (parE E hFr c hc)
  change mat (yy hθ j3 (parE E hFr c hc)) = emap (lel E hFr (8, c))
  have hr := rootOp_eq (k := k) E (j := 8) (by norm_num)
  have e : Tag.E6.rootCertificate.root 8 = -Pi.single (nd 1) 1 := e6Root_eight
  rw [e] at hr
  rw [h1, endo_lel E hFr (good_eight c hc), lmat, if_pos rhoIdx_eight, map_add, map_one, Psi_smul,
    ← hr]
  simp [par, par', Fo, Fo', nodeR, parE, j3]

/-- the elementary `SL₂`-element of a letter (index `1`: upper, otherwise lower) -/
@[expose] def cov1_elem2 (l : ℕ × F9) : SL(2, Apar θ j3) :=
  if h : l.2.b = 0 then
    (if l.1 = 1 then uSL (parE E hFr l.2 h) else vSL (parE E hFr l.2 h))
  else 1

theorem rho_word : ∀ (ws : List (ℕ × F9)), (∀ l ∈ ws, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0) →
    TwistedE6Core.rho hθ j3 ((ws.map (cov1_elem2 E hFr)).prod) = gw E hFr ws
  | [], _ => by simp [gw]
  | l :: ws, hw => by
    obtain ⟨h1, hb⟩ := hw l (by simp)
    have ih := rho_word ws (fun l' hl' => hw l' (by simp [hl']))
    simp only [List.map_cons, List.prod_cons, map_mul, ih, gw_cons]
    congr 1
    unfold cov1_elem2
    rw [dif_pos hb]
    rcases h1 with h | h
    · rw [if_pos h, cov1_rho_u E hFr hθ l.2 hb]
      have : l = (1, l.2) := Prod.ext h rfl
      rw [this]
    · rw [if_neg (by omega), cov1_rho_v E hFr hθ l.2 hb]
      have : l = (8, l.2) := Prod.ext h rfl
      rw [this]


/-- the elementary `SL₂(𝔽₃)`-element of a letter -/
@[expose] def elem2Z (l : ℕ × F9) : SL(2, ZMod 3) :=
  if l.1 = 1 then uSL l.2.a else vSL l.2.a

theorem map_uSL' {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) :
    Matrix.SpecialLinearGroup.map f (uSL a) = uSL (f a) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [uSL, RingHom.mapMatrix_apply]

theorem map_vSL' {K L : Type*} [Field K] [Field L] (f : K →+* L) (a : K) :
    Matrix.SpecialLinearGroup.map f (vSL a) = vSL (f a) := by
  apply Subtype.ext
  ext x y
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases x <;> fin_cases y <;> simp [vSL, RingHom.mapMatrix_apply]

theorem f_val (f : ZMod 3 →+* Apar θ j3) (l : ℕ × F9) (hb : l.2.b = 0) :
    f l.2.a = parE E hFr l.2 hb := by
  apply Subtype.ext
  have h : l.2 = ⟨l.2.a, 0⟩ := F9.ext rfl hb
  have hg : ∀ a : ZMod 3, Subtype.val (f a) = ((a.val : ℕ) : k) := by
    intro a
    have := map_natCast (RingHom.comp (Subfield.subtype (fixedFieldE6 θ)) f) a.val
    rw [ZMod.natCast_zmod_val] at this
    exact this
  have hE : ∀ a : ZMod 3, E.phi ⟨a, 0⟩ = ((a.val : ℕ) : k) := by
    intro a
    have : (⟨a, 0⟩ : F9) = ((a.val : ℕ) : F9) := by fin_cases a <;> decide
    rw [this, map_natCast]
  show Subtype.val (f l.2.a) = E.phi l.2
  rw [hg, h, hE]

theorem map_elem2Z (f : ZMod 3 →+* Apar θ j3) (l : ℕ × F9) (hb : l.2.b = 0) :
    Matrix.SpecialLinearGroup.map f (elem2Z l) = cov1_elem2 E hFr l := by
  unfold elem2Z cov1_elem2
  rw [dif_pos hb]
  split_ifs
  · rw [map_uSL', f_val E hFr f l hb]
  · rw [map_vSL', f_val E hFr f l hb]

theorem node1Pi_link (f : ZMod 3 →+* Apar θ j3) (c1 : SL(2, ZMod 3)) (c3 : SL(3, k))
    (w2 w3 : List (ℕ × F9)) (hw2 : ∀ l ∈ w2, (l.1 = 1 ∨ l.1 = 8) ∧ l.2.b = 0)
    (h2 : c1 = (w2.map elem2Z).prod) (h3 : psiLevi θ hθ c3 = gw E hFr w3) :
    Node1Pi hθ (Matrix.SpecialLinearGroup.map f c1, c3) = gw E hFr (w2 ++ w3) := by
  rw [Node1Pi_apply]
  have hm : Matrix.SpecialLinearGroup.map f c1 = (w2.map (cov1_elem2 E hFr)).prod := by
    rw [h2, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact map_elem2Z E hFr f l (hw2 l hl).2
  show TwistedE6Core.rho hθ j3 (Matrix.SpecialLinearGroup.map f c1) * psiLevi θ hθ c3 = _
  rw [hm, rho_word E hFr hθ w2 hw2, h3, gw_append]

end CFSG.LeanEval.Ore.ThreeFpf
