module

public import LeanEval.Ore.Lie.PSp.Gauss.Heis
public import LeanEval.Ore.Lie.PSp.Gauss.Glue

/-!
# Assembling the factorisation of `h` from that of the Schur complement

With `X = 1 + N`, `G = X⁻¹ h`, `D = id_{⟨v,w⟩} ⊕ L'` (and `D⁻¹ = id ⊕ L'⁻¹`):
`L = X ∘ D`, `U = D⁻¹ ∘ G`, so `L U = X G = h`.
* `L (b c) - b c`: for `c = inl 0`: `h v - v ∈ Q + K w`; for `c = inr 0`: `0`;
  for `c = g j`: `(L' - 1)(bQ j) + ω (L' bQ j) c • w`, later vectors only.
* `U (b c) - b c`: `c = inl 0`: `0`; `c = g j`: `a • v + (U' - 1)(bQ j)`; `c = inr 0`:
  `s • v + L'⁻¹ q₁` with `q₁ ∈ Q`.
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open Module PSpTorus CFSG.FeitThompson
open LinearMap (BilinForm)

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

section aux
variable {ω : BilinForm K V} {v w : V}

/-- `D_f z = z - π z + f (π z)`: identity on `⟨v,w⟩`, `f` on `Q`. -/
@[expose] def dmap (hω : ω.IsAlt) (hvw : ω v w = 1) (f : hypQ ω v w →ₗ[K] hypQ ω v w) :
    V →ₗ[K] V :=
  LinearMap.id - hypProj ω v w + (hypQ ω v w).subtype ∘ₗ f ∘ₗ
    (hypProj ω v w).codRestrict (hypQ ω v w) (fun z => hypProj_mem hω hvw z)

lemma dmap_apply (hω : ω.IsAlt) (hvw : ω v w = 1) (f : hypQ ω v w →ₗ[K] hypQ ω v w) (z : V) :
    dmap hω hvw f z = z - hypProj ω v w z + (f ⟨hypProj ω v w z, hypProj_mem hω hvw z⟩ : V) := rfl

lemma hypProj_hypProj (hω : ω.IsAlt) (hvw : ω v w = 1) (z : V) :
    hypProj ω v w (hypProj ω v w z) = hypProj ω v w z :=
  hypProj_of_mem hω (hypProj_mem hω hvw z)

lemma dmap_comp (hω : ω.IsAlt) (hvw : ω v w = 1) (f g : hypQ ω v w →ₗ[K] hypQ ω v w) (z : V) :
    dmap hω hvw f (dmap hω hvw g z) = dmap hω hvw (f ∘ₗ g) z := by
  have e : hypProj ω v w (dmap hω hvw g z) = (g ⟨hypProj ω v w z, hypProj_mem hω hvw z⟩ : V) := by
    rw [dmap_apply, map_add, map_sub, hypProj_hypProj hω hvw, hypProj_of_mem hω (g _).2]; abel
  have e2 : (⟨hypProj ω v w (dmap hω hvw g z), hypProj_mem hω hvw _⟩ : hypQ ω v w)
      = g ⟨hypProj ω v w z, hypProj_mem hω hvw z⟩ := Subtype.ext e
  rw [dmap_apply hω hvw f (dmap hω hvw g z), e2, e, dmap_apply hω hvw g z,
    dmap_apply hω hvw (f ∘ₗ g) z]
  simp only [LinearMap.comp_apply]
  abel

lemma dmap_id (hω : ω.IsAlt) (hvw : ω v w = 1) (z : V) :
    dmap hω hvw LinearMap.id z = z := by
  rw [dmap_apply]; simp

lemma dmap_of_mem (hω : ω.IsAlt) (hvw : ω v w = 1) (f : hypQ ω v w →ₗ[K] hypQ ω v w)
    (q : hypQ ω v w) : dmap hω hvw f (q : V) = (f q : V) := by
  have h1 : hypProj ω v w (q : V) = q := hypProj_of_mem hω q.2
  rw [dmap_apply]
  simp only [h1]
  simp

lemma hypProj_v' (hω : ω.IsAlt) (hvw : ω v w = 1) : hypProj ω v w v = 0 := by
  rw [hypProj_apply, hvw, hω v]; simp

lemma hypProj_w' (hω : ω.IsAlt) (hvw : ω v w = 1) : hypProj ω v w w = 0 := by
  rw [hypProj_apply, hω w, alt_swap hω w v, hvw]; simp

lemma dmap_v (hω : ω.IsAlt) (hvw : ω v w = 1) (f : hypQ ω v w →ₗ[K] hypQ ω v w) :
    dmap hω hvw f v = v := by
  have h0 := hypProj_v' hω hvw
  rw [dmap_apply]
  have : (⟨hypProj ω v w v, hypProj_mem hω hvw v⟩ : hypQ ω v w) = 0 := Subtype.ext h0
  rw [this, h0]; simp

lemma dmap_w (hω : ω.IsAlt) (hvw : ω v w = 1) (f : hypQ ω v w →ₗ[K] hypQ ω v w) :
    dmap hω hvw f w = w := by
  have h0 := hypProj_w' hω hvw
  rw [dmap_apply]
  have : (⟨hypProj ω v w w, hypProj_mem hω hvw w⟩ : hypQ ω v w) = 0 := Subtype.ext h0
  rw [this, h0]; simp

lemma exists_dequiv (hω : ω.IsAlt) (hvw : ω v w = 1) (f f' : hypQ ω v w ≃ₗ[K] hypQ ω v w) :
    ∃ D : V ≃ₗ[K] V, (∀ z, D z = dmap hω hvw (f : hypQ ω v w →ₗ[K] hypQ ω v w) z) ∧
      ∀ z, D.symm z = dmap hω hvw (f.symm : hypQ ω v w →ₗ[K] hypQ ω v w) z := by
  refine ⟨LinearEquiv.ofLinear (dmap hω hvw (f : hypQ ω v w →ₗ[K] hypQ ω v w))
    (dmap hω hvw (f.symm : hypQ ω v w →ₗ[K] hypQ ω v w)) ?_ ?_, fun z => rfl, fun z => rfl⟩
  · ext z
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [dmap_comp]
    have : (f : hypQ ω v w →ₗ[K] hypQ ω v w) ∘ₗ (f.symm : hypQ ω v w →ₗ[K] hypQ ω v w)
        = LinearMap.id := by ext; simp
    rw [this, dmap_id]
  · ext z
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [dmap_comp]
    have : (f.symm : hypQ ω v w →ₗ[K] hypQ ω v w) ∘ₗ (f : hypQ ω v w →ₗ[K] hypQ ω v w)
        = LinearMap.id := by ext; simp
    rw [this, dmap_id]

lemma exists_xequiv (hω : ω.IsAlt) (hvw : ω v w = 1) {h : V →ₗ[K] V} (hhv : ω (h v) w = 1) :
    ∃ X : V ≃ₗ[K] V, (∀ z, X z = z + heisN ω h v w z) ∧
      ∀ z, X.symm z = z - heisN ω h v w z := by
  refine ⟨LinearEquiv.ofLinear (LinearMap.id + heisN ω h v w) (LinearMap.id - heisN ω h v w) ?_ ?_,
    fun z => rfl, fun z => rfl⟩
  · ext z
    simp [heisN_sq hω hvw hhv]
  · ext z
    simp [heisN_sq hω hvw hhv]

lemma pos_g (n : ℕ) (a : Fin n ⊕ Fin n) :
    pos (n + 1) (Sum.map Fin.succ Fin.succ a) = pos n a + 1 := by
  rcases a with j | j
  · exact pos_inl_succ n j
  · exact pos_inr_succ n j

lemma cases_g (n : ℕ) (c : Fin (n + 1) ⊕ Fin (n + 1)) :
    (∃ a, c = Sum.map Fin.succ Fin.succ a) ∨ c = Sum.inl 0 ∨ c = Sum.inr 0 := by
  rcases c with i | i
  · cases i using Fin.cases with
    | zero => exact Or.inr (Or.inl rfl)
    | succ j => exact Or.inl ⟨Sum.inl j, rfl⟩
  · cases i using Fin.cases with
    | zero => exact Or.inr (Or.inr rfl)
    | succ j => exact Or.inl ⟨Sum.inr j, rfl⟩

end aux

theorem assemble {n : ℕ} [FiniteDimensional K V] {ω : BilinForm K V} (hω : ω.IsAlt)
    (hnd : ω.SeparatingLeft)
    {v w : V} (hvw : ω v w = 1) {h : V →ₗ[K] V} (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y)
    (b : Basis (Fin (n + 1) ⊕ Fin (n + 1)) K V) (bQ : Basis (Fin n ⊕ Fin n) K (hypQ ω v w))
    (hb0 : b (Sum.inl 0) = v) (hb1 : b (Sum.inr 0) = w)
    (hbl : ∀ j : Fin n, b (Sum.inl j.succ) = (bQ (Sum.inl j) : V))
    (hbr : ∀ j : Fin n, b (Sum.inr j.succ) = (bQ (Sum.inr j) : V))
    (L' U' : hypQ ω v w ≃ₗ[K] hypQ ω v w)
    (hL' : LoUniMap bQ (pos n) (L' : hypQ ω v w →ₗ[K] hypQ ω v w))
    (hU' : UpUniMap bQ (pos n) (U' : hypQ ω v w →ₗ[K] hypQ ω v w))
    (hLU : ∀ q, schur hω hvw (h := h) q = L' (U' q)) :
    ∃ L U : V ≃ₗ[K] V, LoUniMap b (pos (n + 1)) (L : V →ₗ[K] V) ∧
      UpUniMap b (pos (n + 1)) (U : V →ₗ[K] V) ∧ ∀ z, h z = L (U z) := by
  classical
  set g : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.succ Fin.succ with hg
  have hbg : ∀ a, b (g a) = (bQ a : V) := by
    rintro (j | j)
    · exact hbl j
    · exact hbr j
  -- transport of spans
  have claim : ∀ (S : Set (Fin n ⊕ Fin n)) (q : hypQ ω v w),
      q ∈ Submodule.span K (bQ '' S) → (q : V) ∈ Submodule.span K (b '' (g '' S)) := by
    intro S q hq
    have : (q : V) ∈ (Submodule.span K (bQ '' S)).map (hypQ ω v w).subtype :=
      Submodule.mem_map_of_mem hq
    rw [Submodule.map_span] at this
    have e : (hypQ ω v w).subtype '' (bQ '' S) = b '' (g '' S) := by
      rw [Set.image_image, Set.image_image]
      refine Set.image_congr ?_
      intro a _
      exact (hbg a).symm
    rwa [e] at this
  have claim_univ : ∀ (q : hypQ ω v w) (m : ℕ), (∀ a, pos (n + 1) (g a) < m ∨ True) →
      (q : V) ∈ Submodule.span K (b '' (g '' Set.univ)) := by
    intro q m _
    apply claim
    rw [Set.image_univ, bQ.span_eq]; trivial
  obtain ⟨D, hD, hDs⟩ := exists_dequiv hω hvw L' L'
  obtain ⟨X, hX, hXs⟩ := exists_xequiv hω hvw hhv
  have hinj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hnd
    intro y
    rw [← hh x y, hx]; simp
  obtain ⟨H, hH⟩ : ∃ H : V ≃ₗ[K] V, ∀ z, H z = h z :=
    ⟨LinearEquiv.ofBijective h ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, fun z => rfl⟩
  have hG : ∀ z, heisG ω h v w z = X.symm (h z) := by
    intro z; rw [hXs]; simp [heisG]
  have hQmem : ∀ q : hypQ ω v w, (q : V) ∈ hypQ ω v w := fun q => q.2
  have hgpos : ∀ a, pos (n + 1) (g a) = pos n a + 1 := pos_g n
  have hgne0 : ∀ a, g a ≠ Sum.inr 0 := by
    rintro (j | j) <;> simp [hg]
  have hgne1 : ∀ a, g a ≠ Sum.inl 0 := by
    rintro (j | j) <;> simp [hg]
  have hwpos : ∀ a, pos (n + 1) a < pos (n + 1) (Sum.inr 0) ∨ a = Sum.inr 0 := by
    intro a
    by_cases ha : a = Sum.inr 0
    · exact Or.inr ha
    · left; rw [pos_inr_zero]; exact pos_lt_pos_inr_zero n a ha
  -- Q-part lies in span of all `b (g a)`
  have hQspan : ∀ (q : hypQ ω v w) (c : Fin (n + 1) ⊕ Fin (n + 1)),
      (∀ a, pos (n + 1) c < pos (n + 1) (g a)) →
      (q : V) ∈ Submodule.span K (b '' {a | pos (n + 1) c < pos (n + 1) a}) := by
    intro q c hc
    refine Submodule.span_mono ?_ (claim_univ q 0 (fun _ => Or.inr trivial))
    rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
    exact ⟨g a, hc a, rfl⟩
  have hQspan' : ∀ (q : hypQ ω v w) (c : Fin (n + 1) ⊕ Fin (n + 1)),
      (∀ a, pos (n + 1) (g a) < pos (n + 1) c) →
      (q : V) ∈ Submodule.span K (b '' {a | pos (n + 1) a < pos (n + 1) c}) := by
    intro q c hc
    refine Submodule.span_mono ?_ (claim_univ q 0 (fun _ => Or.inr trivial))
    rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
    exact ⟨g a, hc a, rfl⟩
  have hwmem : ∀ c, c ≠ Sum.inr 0 → w ∈ Submodule.span K (b '' {a | pos (n + 1) c < pos (n + 1) a}) := by
    intro c hc
    apply Submodule.subset_span
    refine ⟨Sum.inr 0, ?_, hb1⟩
    show pos (n + 1) c < pos (n + 1) (Sum.inr 0)
    rw [pos_inr_zero]; exact pos_lt_pos_inr_zero n c hc
  have hvmem : ∀ c, c ≠ Sum.inl 0 → v ∈ Submodule.span K (b '' {a | pos (n + 1) a < pos (n + 1) c}) := by
    intro c hc
    apply Submodule.subset_span
    refine ⟨Sum.inl 0, ?_, hb0⟩
    show pos (n + 1) (Sum.inl 0) < pos (n + 1) c
    rw [pos_inl_zero]; exact zero_lt_pos n c hc
  refine ⟨D.trans X, (H.trans X.symm).trans D.symm, ?_, ?_, ?_⟩
  · -- lower
    intro c
    rcases cases_g n c with ⟨a, rfl⟩ | rfl | rfl
    · have e1 : (D.trans X : V ≃ₗ[K] V) (b (g a)) =
          (L' (bQ a) : V) + ω (L' (bQ a) : V) (heisC ω h v w) • w := by
        simp only [LinearEquiv.trans_apply, hD, hX, hbg]
        rw [dmap_of_mem hω hvw]
        simp only [LinearEquiv.coe_coe]
        rw [heisN_of_mem hω (L' (bQ a)).2]
      have e2 : (D.trans X : V ≃ₗ[K] V) (b (g a)) - b (g a) =
          (((L' : hypQ ω v w →ₗ[K] hypQ ω v w) (bQ a) - bQ a : hypQ ω v w) : V)
            + ω (L' (bQ a) : V) (heisC ω h v w) • w := by
        rw [e1, hbg]; simp; abel
      rw [LinearEquiv.coe_coe, e2]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hwmem _ (hgne0 a)))
      have := claim _ _ (hL' a)
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      have ha'' : pos n a < pos n a' := ha'
      exact ⟨g a', by show pos (n + 1) (g a) < pos (n + 1) (g a'); rw [hgpos, hgpos]; omega, rfl⟩
    · have e1 : (D.trans X : V ≃ₗ[K] V) (b (Sum.inl 0)) = h v := by
        simp only [LinearEquiv.trans_apply, hD, hX, hb0, dmap_v hω hvw]
        exact heisN_v hω hvw hhv
      rw [LinearEquiv.coe_coe, e1, hb0]
      have hd := decomp hω hvw (h v)
      have : h v - v = (-(ω (h v) v)) • w + hypProj ω v w (h v) := by
        rw [hhv] at hd
        conv_lhs => rw [hd]
        simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
      rw [this]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
      · have := hwmem (Sum.inl 0) (by simp)
        simpa [hb1] using this
      · exact hQspan ⟨_, hypProj_mem hω hvw (h v)⟩ _ (fun a => by
          rw [pos_inl_zero, hgpos]; omega)
    · have e1 : (D.trans X : V ≃ₗ[K] V) (b (Sum.inr 0)) = w := by
        simp only [LinearEquiv.trans_apply, hD, hX, hb1, dmap_w hω hvw]
        rw [heisN_w hω hvw hhv]; simp
      rw [LinearEquiv.coe_coe, e1, hb1]; simp
  · -- upper
    intro c
    rcases cases_g n c with ⟨a, rfl⟩ | rfl | rfl
    · have hq := (bQ a).2
      have e1 : ((H.trans X.symm).trans D.symm : V ≃ₗ[K] V) (b (g a)) =
          ω (heisG ω h v w (bQ a : V)) w • v + (U' (bQ a) : V) := by
        simp only [LinearEquiv.trans_apply, hDs, hH, hbg]
        rw [← hG]
        have hw' := heisG_eq hω hvw hhv hh (bQ a)
        conv_lhs => rw [hw']
        rw [map_add, map_smul, dmap_v hω hvw, dmap_of_mem hω hvw]
        simp only [LinearEquiv.coe_coe, hLU, LinearEquiv.symm_apply_apply]
      rw [LinearEquiv.coe_coe, e1]
      have e3 : ω (heisG ω h v w (bQ a : V)) w • v + (U' (bQ a) : V) - b (g a)
          = ω (heisG ω h v w (bQ a : V)) w • v
            + (((U' : hypQ ω v w →ₗ[K] hypQ ω v w) (bQ a) - bQ a : hypQ ω v w) : V) := by
        rw [hbg]; simp; abel
      rw [e3]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hvmem _ (hgne1 a))) ?_
      have := claim _ _ (hU' a)
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      have ha'' : pos n a' < pos n a := ha'
      exact ⟨g a', by show pos (n + 1) (g a') < pos (n + 1) (g a); rw [hgpos, hgpos]; omega, rfl⟩
    · have e1 : ((H.trans X.symm).trans D.symm : V ≃ₗ[K] V) (b (Sum.inl 0)) = v := by
        simp only [LinearEquiv.trans_apply, hDs, hH, hb0]
        rw [← hG, heisG_v hω hvw hhv, dmap_v hω hvw]
      rw [LinearEquiv.coe_coe, e1, hb0]; simp
    · set q0 : hypQ ω v w := ⟨hypProj ω v w (heisG ω h v w w), hypProj_mem hω hvw _⟩ with hq0d
      have hq0 : dmap hω hvw (L'.symm : hypQ ω v w →ₗ[K] hypQ ω v w) (hypProj ω v w (heisG ω h v w w))
          = (L'.symm q0 : V) := dmap_of_mem hω hvw _ q0
      have e1 : ((H.trans X.symm).trans D.symm : V ≃ₗ[K] V) (b (Sum.inr 0)) =
          ω (heisG ω h v w w) w • v + w + (L'.symm q0 : V) := by
        simp only [LinearEquiv.trans_apply, hDs, hH, hb1]
        rw [← hG]
        have hw' := heisG_w hω hvw hhv hh
        conv_lhs => rw [hw']
        rw [map_add, map_add, map_smul, dmap_v hω hvw, dmap_w hω hvw]
        rw [hq0]
      rw [LinearEquiv.coe_coe, e1, hb1]
      have e3 : ω (heisG ω h v w w) w • v + w + (L'.symm q0 : V) - w
          = ω (heisG ω h v w w) w • v + (L'.symm q0 : V) := by abel
      rw [e3]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hvmem _ (by simp))) ?_
      refine hQspan' (L'.symm q0) _ (fun a' => ?_)
      rw [pos_inr_zero]; exact pos_lt_pos_inr_zero n _ (hgne0 a')
  · intro z
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hH]

end CFSG.LeanEval.Ore.PSpGauss
