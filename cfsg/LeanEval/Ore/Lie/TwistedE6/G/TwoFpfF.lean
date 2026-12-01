module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfLel
public import LeanEval.Ore.Lie.TwistedE6.G.Z2Tor
public import LeanEval.Ore.Lie.TwistedE6.G.TwoGen2

/-!
# ²E₆(2): the element `f` of order 17 and the inverting element `R` (T2-F)

`fE = gw fWord`, `RE = gw [(10, w), (1, o)]`: both lie in `G1two`, `fE ^ 17 = 1`, `fE ≠ 1`,
`RE fE⁻¹ RE⁻¹ = fE`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwoFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg CFSG.LeanEval.Ore.TwistedE6Core

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 2)

/-- the letter lies over relative level `0` of node `3` -/
@[expose] def Wt0 (l : ℕ × F4) : Prop := e6Root l.1 (nd 0) + e6Root l.1 (nd 5) = 0

instance (l : ℕ × F4) : Decidable (Wt0 l) := inferInstanceAs (Decidable (_ = _))

theorem lel_mem_twistedRootGroup {l : ℕ × F4} (h : Good l) :
    lel E hFr l ∈ twistedRootGroup k θ (proj (e6Root l.1)) := by
  unfold lel
  rw [dif_pos h]
  by_cases hf : rhoIdx l.1 = l.1
  · rw [dif_pos hf]; exact xFixed_mem θ _ _ _ _
  · rw [dif_neg hf]; exact xPair_mem θ _ _ _ _

theorem lel_mem_G1N {l : ℕ × F4} (h : Good l) (h0 : Wt0 l) : lel E hFr l ∈ G1N k θ (nf 3) := by
  refine rootGroup_le_G1N (nf 3) (isRoot_proj (isRoot_idx h.1)) ?_ (lel_mem_twistedRootGroup E hFr h)
  rw [proj_nf3]; first | done | exact h0

theorem gw_mem_G1two : ∀ {w : List (ℕ × F4)}, (∀ l ∈ w, Good l ∧ Wt0 l) → gw E hFr w ∈ G1two k θ
  | [], _ => by rw [gw_nil]; exact Subgroup.one_mem _
  | l :: w, hw => by
    rw [gw_cons]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (lel_mem_G1N E hFr (hw l (by simp)).1
      (hw l (by simp)).2)) (gw_mem_G1two fun l' hl' => hw l' (by simp [hl']))

@[expose] def RWord : List (ℕ × F4) := [(10, .w), (1, .o)]

theorem fR_good : ∀ l ∈ fWord ++ RWord, Good l ∧ Wt0 l := by
  unfold fWord RWord Good Wt0; decide +kernel

theorem fWord_good : ∀ l ∈ fWord, Good l ∧ Wt0 l := fun l hl => fR_good l (by simp [hl])
theorem RWord_good : ∀ l ∈ RWord, Good l ∧ Wt0 l := fun l hl => fR_good l (by simp [hl])

theorem phi_injective : Function.Injective E.phi := by
  intro x y h
  have hinv : ∀ x : F4, x ≠ 0 → ∃ u, x * u = 1 := by decide
  by_contra hxy
  have hs : x - y ≠ 0 := fun h' => hxy (sub_eq_zero.1 h')
  obtain ⟨u, hu⟩ := hinv _ hs
  have h0 : E.phi (x - y) = 0 := by rw [map_sub, h, sub_self]
  have := congrArg E.phi hu
  rw [map_mul, h0, zero_mul, map_one] at this
  exact zero_ne_one this

theorem Psi_injective : Function.Injective (Psi E) := by
  intro M N h
  have h1 := (Matrix.toLinAlgEquiv (Finsupp.basisSingleOne : Module.Basis (Fin e6Data.d) k _)).injective h
  ext a b
  exact phi_injective E (congrFun (congrFun h1 a) b)

theorem wmat_flatten_replicate (n : ℕ) (w : List (ℕ × F4)) :
    wmat (List.replicate n w).flatten = wmat w ^ n := by
  induction n with
  | zero => simp [wmat]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, wmat, List.map_append, List.prod_append,
      ← wmat, ← wmat, ih, pow_succ']

theorem gw_flatten_replicate (n : ℕ) (w : List (ℕ × F4)) :
    gw E hFr (List.replicate n w).flatten = gw E hFr w ^ n := by
  induction n with
  | zero => simp [gw_nil]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, gw_append, ih, pow_succ']

theorem good_flatten {n : ℕ} {w : List (ℕ × F4)} (h : ∀ l ∈ w, Good l) :
    ∀ l ∈ (List.replicate n w).flatten, Good l := fun l hl => by
  obtain ⟨w', hw', hl'⟩ := List.mem_flatten.1 hl
  rw [(List.eq_of_mem_replicate hw')] at hl'
  exact h l hl'

@[expose] def fE : fixedGroup k θ := gw E hFr fWord
@[expose] def RE : fixedGroup k θ := gw E hFr RWord

theorem fE_mem : fE E hFr ∈ G1two k θ := gw_mem_G1two E hFr fWord_good
theorem RE_mem : RE E hFr ∈ G1two k θ := gw_mem_G1two E hFr RWord_good

theorem fE_pow : fE E hFr ^ 17 = 1 := by
  have hg : ∀ l ∈ fWord, Good l := fun l hl => (fWord_good l hl).1
  have h := gw_eq_of_wmat E hFr (good_flatten (n := 17) hg) (w' := []) (by simp)
    (by rw [wmat_flatten_replicate]; simpa [wmat] using f17)
  rw [gw_flatten_replicate, gw_nil] at h
  exact h

theorem fE_ne_one : fE E hFr ≠ 1 := by
  intro h
  have hg : ∀ l ∈ fWord, Good l := fun l hl => (fWord_good l hl).1
  have h1 : emap (fE E hFr) = emap (1 : fixedGroup k θ) := by rw [h]
  have h2 : emap (fE E hFr) = Psi E (wmat fWord) := endo_gw E hFr hg
  have h3 : emap (1 : fixedGroup k θ) = Psi E 1 := by
    rw [map_one]; rfl
  rw [h2, h3] at h1
  have := Psi_injective E h1
  have hne : wmatS fWord ≠ 1 := by unfold fWord; decide +kernel
  exact hne (by rw [wmatS_eq]; exact this)

theorem RE_inv : RE E hFr * (fE E hFr)⁻¹ * (RE E hFr)⁻¹ = fE E hFr := by
  have hf : ∀ l ∈ fWord, Good l := fun l hl => (fWord_good l hl).1
  have hR : ∀ l ∈ RWord, Good l := fun l hl => (RWord_good l hl).1
  unfold fE RE
  rw [gw_inv E hFr hf, gw_inv E hFr hR, ← gw_append, ← gw_append]
  refine gw_eq_of_wmat E hFr ?_ hf ?_
  · intro l hl; simp only [List.mem_append, List.mem_reverse] at hl
    rcases hl with (h | h) | h
    · exact hR l h
    · exact hf l h
    · exact hR l h
  · rw [← wmatS_eq, ← wmatS_eq]
    unfold fWord RWord; decide +kernel

theorem two_f_part (E : Emb k) (hFr : ∀ c, θ c = c ^ 2) :
    ∃ f R : fixedGroup k θ, f ∈ G1two k θ ∧ R ∈ G1two k θ ∧ f ^ 17 = 1 ∧ f ≠ 1 ∧ R * f⁻¹ * R⁻¹ = f :=
  ⟨fE E hFr, RE E hFr, fE_mem E hFr, RE_mem E hFr, fE_pow E hFr, fE_ne_one E hFr, RE_inv E hFr⟩

end CFSG.LeanEval.Ore.TwoFpf
