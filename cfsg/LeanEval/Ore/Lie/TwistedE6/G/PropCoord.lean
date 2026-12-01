module

public import LeanEval.Ore.Lie.TwistedE6.G.PropRad

/-!
# ²E₆ item I3(C), layer 2: twisted `Rad j` and `Coord j` versus the untwisted radical / coordinate
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Isogeny
  CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Minuscule.MinData.Valid CFSG.LieType.Steinberg.Adjoint

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- height of an `E₆` vector with `orbitSum = c • β` -/
theorem height_of_orbitSum_e6 {α : Fin (Tag.rank .E6) → ℤ} {β : Fin (Tag.rank .F4) → ℤ} {c : ℕ}
    (h : orbitSum orbitMap α = c • β) : height α = c * ht β := by
  have e : ∑ j, orbitSum orbitMap α j = ∑ i, α i := by
    unfold orbitSum
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ _) _
  have e2 : ∑ j, (c • β) j = c * ht β := by
    simp [ht, Finset.mul_sum]
  rw [h] at e
  unfold height
  rw [← e, e2]

theorem orbitSum_single_e6 (i : Fin (Tag.rank .E6)) :
    orbitSum orbitMap (Pi.single i (1 : ℤ) : Fin (Tag.rank .E6) → ℤ) =
      (Pi.single (orbitMap i) 1 : Fin (Tag.rank .F4) → ℤ) := by
  funext c
  unfold orbitSum
  rw [Finset.sum_filter, Finset.sum_eq_single i]
  · by_cases h : orbitMap i = c
    · simp [h]
    · simp [h, Pi.single_apply, Ne.symm h]
  · intro x _ hx
    simp [Pi.single_apply, hx]
  · simp

theorem orbitMap_repE6 (j : Fin (Tag.rank .F4)) : orbitMap (repE6 j) = ⟨3 - j.val, by
    have := j.2; change 3 - j.val < 4; omega⟩ := by
  have h4 : Tag.rank .F4 = 4 := rfl
  rcases j with ⟨_ | _ | _ | _ | n, hn⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exfalso; omega

/-- elements of the twisted radical `Rad j` lie in the untwisted radical of every `E₆` simple root
`i` of the orbit of `j`. -/
theorem rad_mem_unt (j : Fin (Tag.rank .F4)) {i : Fin (Tag.rank .E6)}
    (hi : orbitMap i = ⟨3 - j.val, by have := j.2; change 3 - j.val < 4; omega⟩)
    {q : fixedGroup k θ} (hq : q ∈ Rad (θ := θ) j) :
    psiAd q ∈ CFSG.LeanEval.Ore.Chev.Rad Tag.E6 k i := by
  have hle : Rad (θ := θ) j ≤ (CFSG.LeanEval.Ore.Chev.Rad Tag.E6 k i).comap (psiAd (θ := θ)) := by
    refine iSup₂_le fun β hβ => ?_
    intro x hx
    have hx1 := (Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 hx)).1
    have key : (⨆ α ∈ {α : Fin (Tag.rank .E6) → ℤ | IsRoot .E6 α},
        ⨆ (_ : ∃ c : ℕ, 0 < c ∧ orbitSum orbitMap α = c • β), e6Data_valid.rootGroup k α) ≤
        (CFSG.LeanEval.Ore.Chev.Rad Tag.E6 k i).comap (psiM k) := by
      refine iSup₂_le fun α hα => iSup_le fun ⟨c, hc, he⟩ => ?_
      intro g hg
      have hpos : 0 < height α := by
        rw [height_of_orbitSum_e6 he]; exact mul_pos (by exact_mod_cast hc) hβ.2.1
      have hne : ∃ x, x ∉ ({i} : Set (Fin (Tag.rank .E6))) ∧ α x ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hsupp : ∀ x, x ≠ i → α x = 0 := fun x hx => hcon x (by simpa using hx)
        rcases eq_single_of_support hα hsupp with h1 | h1
        · -- α = α_i : its orbit sum is the simple root of `j`
          apply hβ.2.2
          rw [h1, orbitSum_single_e6, hi] at he
          set f : Fin (Tag.rank .F4) := ⟨3 - j.val, by have := j.2; change 3 - j.val < 4; omega⟩
          have e1 := congrFun he f
          simp only [Pi.single_eq_same, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul] at e1
          have hc1 : c = 1 := by
            have : (c : ℤ) ∣ 1 := ⟨β f, e1⟩
            have := Int.eq_one_of_dvd_one (by positivity) this
            exact_mod_cast this
          subst hc1
          funext x
          change β x = (Pi.single f (1 : ℤ) : Fin (Tag.rank .F4) → ℤ) x
          by_cases hx : x = f
          · subst hx; simpa using e1.symm
          · have := congrFun he x
            simp [Pi.single_apply, hx] at this
            simpa [Pi.single_apply, hx] using this.symm
        · have : height α < 0 := by rw [h1]; simp [height]
          omega
      obtain ⟨c0, rfl⟩ := (e6Data_valid.mem_rootGroup k).1 hg
      exact psiM_xm_mem hα (mem_parabolicRadicalRoots_iff.2 ⟨hα, hpos, hne⟩) c0
    exact key hx1
  exact hle hq

open CFSG.LeanEval.Ore.GaussAbstract

/-- the untwisted coordinates of `q · x_a(c) x_b(d)` at the two members `a, b` of an orbit -/
theorem coord_pair {a b : Fin (Tag.rank .E6)} (hab : a ≠ b) {q : ModGL Tag.E6 k}
    (hqa : q ∈ CFSG.LeanEval.Ore.Chev.Rad Tag.E6 k a) (hqb : q ∈ CFSG.LeanEval.Ore.Chev.Rad Tag.E6 k b)
    (c d : k) :
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k a (q * (xUnit Tag.E6 k a c * xUnit Tag.E6 k b d)) c ∧
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k b (q * (xUnit Tag.E6 k a c * xUnit Tag.E6 k b d)) d := by
  constructor
  · refine ⟨q * (xUnit Tag.E6 k a c * xUnit Tag.E6 k b d * (xUnit Tag.E6 k a c)⁻¹),
      mul_mem hqa ?_, by group⟩
    exact CFSG.LeanEval.Ore.Chev.conj_mem_Rad
      (CFSG.LeanEval.Ore.Chev.xUnit_mem_levi (K := k) a c)
      (CFSG.LeanEval.Ore.Chev.xUnit_mem_Rad (K := k) (j := a) hab.symm d)
  · refine ⟨q * xUnit Tag.E6 k a c, mul_mem hqb (CFSG.LeanEval.Ore.Chev.xUnit_mem_Rad hab c), by group⟩

variable {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

theorem coord_unt_0 {h0 : 0 < Tag.rank .F4} {U : fixedGroup k θ} {b : Apar θ ⟨0, h0⟩}
    (h : (e6tCore hθ bad).Coord ⟨0, h0⟩ U b) :
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 0) (psiAd U) b ∧
      CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 5) (psiAd U) (θ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  have e : (e6tCore hθ bad).x ⟨0, h0⟩ b = xx hθ ⟨0, h0⟩ b := rfl
  have hx := psiAd_xx_0 hθ (h0 := h0) b
  rw [e, psiAd_mul_coe, hx]
  exact coord_pair (by decide) (rad_mem_unt ⟨0, h0⟩ rfl hq)
    (rad_mem_unt ⟨0, h0⟩ rfl hq) b (θ b)

theorem coord_unt_1 {h0 : 1 < Tag.rank .F4} {U : fixedGroup k θ} {b : Apar θ ⟨1, h0⟩}
    (h : (e6tCore hθ bad).Coord ⟨1, h0⟩ U b) :
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 2) (psiAd U) b ∧
      CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 4) (psiAd U) (θ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  have e : (e6tCore hθ bad).x ⟨1, h0⟩ b = xx hθ ⟨1, h0⟩ b := rfl
  have hx := psiAd_xx_1 hθ (h0 := h0) b
  rw [e, psiAd_mul_coe, hx]
  exact coord_pair (by decide) (rad_mem_unt ⟨1, h0⟩ rfl hq)
    (rad_mem_unt ⟨1, h0⟩ rfl hq) b (θ b)

theorem coord_unt_2 {h0 : 2 < Tag.rank .F4} {U : fixedGroup k θ} {b : Apar θ ⟨2, h0⟩}
    (h : (e6tCore hθ bad).Coord ⟨2, h0⟩ U b) :
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 3) (psiAd U) (aKp θ ⟨2, h0⟩ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  have e : (e6tCore hθ bad).x ⟨2, h0⟩ b = xx hθ ⟨2, h0⟩ b := rfl
  have hx := psiAd_xx_2 hθ (h0 := h0) b
  rw [e, psiAd_mul_coe, hx]
  exact ⟨psiAd q, rad_mem_unt ⟨2, h0⟩ rfl hq, rfl⟩

theorem coord_unt_3 {h0 : 3 < Tag.rank .F4} {U : fixedGroup k θ} {b : Apar θ ⟨3, h0⟩}
    (h : (e6tCore hθ bad).Coord ⟨3, h0⟩ U b) :
    CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 1) (psiAd U) (aKp θ ⟨3, h0⟩ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  have e : (e6tCore hθ bad).x ⟨3, h0⟩ b = xx hθ ⟨3, h0⟩ b := rfl
  have hx := psiAd_xx_3 hθ (h0 := h0) b
  rw [e, psiAd_mul_coe, hx]
  exact ⟨psiAd q, rad_mem_unt ⟨3, h0⟩ rfl hq, rfl⟩

end CFSG.LeanEval.Ore.TwistedE6Core
