module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfBridge

/-!
# Letters and words as elements of `fixedGroup k θ` (T3-F, `q = 3`, `k = F₉`, `θ = Frob₃`)

`lel E hFr (j, c)`: the twisted root element of the `E₆` root number `j` with parameter `φ c`:
`x_j(φ c)` if `ρ j = j` (then `c ∈ F₃`), else `x_j(φ c) · x_{ρ j}(ε_j θ φ c)`.  Its matrix is `lmat`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LeanEval.Ore.ThreeFpf.F9

variable {k : Type} [Field k] {θ : k →+* k}

theorem Emb.theta (E : Emb k) (hFr : ∀ c, θ c = c ^ 3) (x : F9) : θ (E.phi x) = E.phi (cube x) := by
  rw [hFr, pow_three, cube, map_mul, map_mul, mul_assoc]

theorem Emb.invol (E : Emb k) (hFr : ∀ c, θ c = c ^ 3) : ∀ c, θ (θ c) = c := fun c => by
  obtain ⟨x, rfl⟩ := E.surj c
  rw [Emb.theta E hFr, Emb.theta E hFr]
  exact congrArg E.phi (F9.cube_cube x)

theorem F9.cube_of_b (x : F9) (h : x.b = 0) : cube x = x := by
  revert h; revert x; decide

/-- admissible letters: a root number below `72`, parameter in `F₃` for fixed roots -/
@[expose] def Good (l : ℕ × F9) : Prop := l.1 < 72 ∧ (rhoIdx l.1 = l.1 → l.2.b = 0)

instance (l : ℕ × F9) : Decidable (Good l) := inferInstanceAs (Decidable (_ ∧ _))

theorem isRoot_idx {j : ℕ} (hj : j < 72) : IsRoot .E6 (e6Root j) :=
  RootCertificate.isRoot_root (Tag.rootCertificate_check .E6) j (by rw [e6_len]; exact hj)

theorem rho_idx {j : ℕ} (hj : j < 72) : rho (e6Root j) = e6Root (rhoIdx j) :=
  ((rhoIdx_spec (j := j) (by rw [e6_len]; exact hj)).2).symm

theorem rhoIdx_lt {j : ℕ} (hj : j < 72) : rhoIdx j < 72 := by
  have := (rhoIdx_spec (j := j) (by rw [e6_len]; exact hj)).1
  rwa [e6_len] at this

theorem rho_fix_iff {j : ℕ} (hj : j < 72) : rho (e6Root j) = e6Root j ↔ rhoIdx j = j :=
  rho_eq_self_iff (by rw [e6_len]; exact hj)

variable (E : Emb k) (hFr : ∀ c, θ c = c ^ 3)

open Classical in
/-- the twisted root element for a letter -/
@[expose] def lel (l : ℕ × F9) : fixedGroup k θ :=
  if h : Good l then
    if hf : rhoIdx l.1 = l.1 then
      xFixed θ (isRoot_idx h.1) ((rho_fix_iff h.1).2 hf) (E.phi l.2) (by
        rw [Emb.theta E hFr, F9.cube_of_b _ (h.2 hf)])
    else xPair θ (Emb.invol E hFr) (isRoot_idx h.1) (fun hh => hf ((rho_fix_iff h.1).1 hh)) (E.phi l.2)
  else 1

/-- the matrix of a group element on `V₂₇` -/
abbrev emap (g : fixedGroup k θ) : Module.End k (Fin e6Data.d →₀ k) :=
  e6Data_valid.endo k (g : e6Data_valid.minGroup k)

theorem Psi_smul (c : F9) (M : Mat) : Psi E (c • M) = E.phi c • Psi E M := by
  refine ext_single fun a => ?_
  rw [Psi_single, LinearMap.smul_apply, Psi_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul]
  simp [map_mul]

theorem twistSign_cast' (E : Emb k) {j : ℕ} (hj : j < 72) :
    ((twistSign (e6Root j) : ℤ) : k) = E.phi (epsF j) := by
  rw [twistSign_root (by rw [e6_len]; exact hj)]
  unfold epsF
  split_ifs <;> simp

theorem endo_lel {l : ℕ × F9} (h : Good l) : emap (lel E hFr l) = Psi E (lmat l) := by
  unfold lel
  rw [dif_pos h]
  by_cases hf : rhoIdx l.1 = l.1
  · rw [dif_pos hf]
    show e6Data_valid.endo k (e6Data_valid.xm k (e6Root l.1) (E.phi l.2)) = _
    rw [e6Data_valid.endo_xm, rootOp_eq E h.1, lmat, if_pos hf, map_add, map_one, Psi_smul]
  · rw [dif_neg hf]
    show e6Data_valid.endo k (e6Data_valid.xm k (e6Root l.1) (E.phi l.2) *
      e6Data_valid.xm k (rho (e6Root l.1)) ((twistSign (e6Root l.1) : k) * θ (E.phi l.2))) = _
    rw [e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm, rho_idx h.1,
      twistSign_cast' E h.1, Emb.theta E hFr, ← map_mul, rootOp_eq E h.1,
      rootOp_eq E (rhoIdx_lt h.1), lmat, if_neg hf]
    simp only [map_mul, map_add, map_one, Psi_smul]

/-- words as group elements -/
@[expose] def gw (w : List (ℕ × F9)) : fixedGroup k θ := (w.map (lel E hFr)).prod

theorem endo_gw : ∀ {w : List (ℕ × F9)}, (∀ l ∈ w, Good l) → emap (gw E hFr w) = Psi E (wmat w)
  | [], _ => by simp [gw, wmat]
  | l :: w, hw => by
    have h1 := endo_lel E hFr (hw l (by simp))
    have h2 := endo_gw (w := w) (fun l' hl' => hw l' (by simp [hl']))
    simp only [gw, wmat, List.map_cons, List.prod_cons] at h2 ⊢
    rw [map_mul, ← h1, ← h2]
    rfl

theorem gw_eq_of_wmat {w w' : List (ℕ × F9)} (hw : ∀ l ∈ w, Good l) (hw' : ∀ l ∈ w', Good l)
    (h : wmat w = wmat w') : gw E hFr w = gw E hFr w' := by
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  have := (endo_gw E hFr hw).trans ((congrArg (Psi E) h).trans (endo_gw E hFr hw').symm)
  exact this

theorem good_neg {l : ℕ × F9} (h : Good l) : Good (l.1, -l.2) :=
  ⟨h.1, fun hf => by
    have hf' : rhoIdx l.1 = l.1 := hf
    show -(l.2.b) = 0
    rw [h.2 hf']
    exact neg_zero⟩

theorem xPair_mul_neg (hθ : ∀ c, θ (θ c) = c) {γ : Fin (Tag.rank .E6) → ℤ}
    (hγ : IsRoot .E6 γ) (hne : rho γ ≠ γ) (c : k) :
    xPair θ hθ hγ hne c * xPair θ hθ hγ hne (-c) = 1 := by
  apply Subtype.ext
  show (xPair θ hθ hγ hne c : e6Data_valid.minGroup k) * (xPair θ hθ hγ hne (-c) : _) = 1
  rw [xPair_val, xPair_val, map_neg, mul_neg]
  have hc := (commute_xm_rho (k := k) hγ hne (-c) ((twistSign γ : k) * θ c)).eq
  calc e6Data_valid.xm k γ c * e6Data_valid.xm k (rho γ) ((twistSign γ : k) * θ c) *
        (e6Data_valid.xm k γ (-c) * e6Data_valid.xm k (rho γ) (-((twistSign γ : k) * θ c)))
      = e6Data_valid.xm k γ c * (e6Data_valid.xm k (rho γ) ((twistSign γ : k) * θ c) *
          e6Data_valid.xm k γ (-c)) * e6Data_valid.xm k (rho γ) (-((twistSign γ : k) * θ c)) := by
        group
    _ = e6Data_valid.xm k γ c * (e6Data_valid.xm k γ (-c) *
          e6Data_valid.xm k (rho γ) ((twistSign γ : k) * θ c)) *
          e6Data_valid.xm k (rho γ) (-((twistSign γ : k) * θ c)) := by rw [← hc]
    _ = (e6Data_valid.xm k γ c * e6Data_valid.xm k γ (-c)) *
          (e6Data_valid.xm k (rho γ) ((twistSign γ : k) * θ c) *
          e6Data_valid.xm k (rho γ) (-((twistSign γ : k) * θ c))) := by group
    _ = 1 := by
      rw [← e6Data_valid.xm_add, ← e6Data_valid.xm_add, add_neg_cancel, add_neg_cancel,
        e6Data_valid.xm_zero, e6Data_valid.xm_zero, one_mul]

theorem lel_mul_neg {l : ℕ × F9} (h : Good l) : lel E hFr l * lel E hFr (l.1, -l.2) = 1 := by
  have h' := good_neg h
  unfold lel
  rw [dif_pos h, dif_pos h']
  by_cases hf : rhoIdx l.1 = l.1
  · rw [dif_pos hf, dif_pos hf]
    apply Subtype.ext
    show (xFixed θ _ _ _ _ : e6Data_valid.minGroup k) * (xFixed θ _ _ _ _ : _) = 1
    rw [xFixed_val, xFixed_val, ← e6Data_valid.xm_add, map_neg, add_neg_cancel,
      e6Data_valid.xm_zero]
  · rw [dif_neg hf, dif_neg hf]
    have := xPair_mul_neg (θ := θ) (Emb.invol E hFr) (isRoot_idx h.1)
      (fun hh => hf ((rho_fix_iff h.1).1 hh)) (E.phi l.2)
    simpa [map_neg] using this

theorem lel_inv {l : ℕ × F9} (h : Good l) : (lel E hFr l)⁻¹ = lel E hFr (l.1, -l.2) :=
  inv_eq_of_mul_eq_one_right (lel_mul_neg E hFr h)

theorem gw_nil : gw E hFr [] = 1 := rfl

theorem gw_cons (l : ℕ × F9) (w : List (ℕ × F9)) : gw E hFr (l :: w) = lel E hFr l * gw E hFr w :=
  rfl

theorem gw_append (w w' : List (ℕ × F9)) : gw E hFr (w ++ w') = gw E hFr w * gw E hFr w' := by
  simp [gw, List.prod_append]

theorem gw_inv : ∀ {w : List (ℕ × F9)}, (∀ l ∈ w, Good l) → (gw E hFr w)⁻¹ = gw E hFr (wneg w)
  | [], _ => by simp [gw, wneg]
  | l :: w, hw => by
    have e : wneg (l :: w) = wneg w ++ [(l.1, -l.2)] := by simp [wneg]
    rw [gw_cons, mul_inv_rev, gw_inv (fun l' hl' => hw l' (by simp [hl'])),
      lel_inv E hFr (hw l (by simp)), e, gw_append, gw_cons, gw_nil, mul_one]

end CFSG.LeanEval.Ore.ThreeFpf
