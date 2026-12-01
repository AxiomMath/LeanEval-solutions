module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChange
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.NoStableLine.BaseChangeAlg

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Point sums under the index-two base change

`baseChange_frobSum_eq`: the point sum of `Ψ ∘ π` over `U'(𝔽_{p^{2n}})` equals the point sum of
`Re Ψ` over `U(𝔽_{p^{2n}})`, where `Ψ = extendByZero H (ι' ∘ θ)`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f]
  {U' : Scheme.{0}} [ConnectedSpace U'] {f' : U' ⟶ Spec (.of (GaloisField p 2))}
  [LocallyOfFiniteType f'] (g : U' ⟶ U) (hg : IsBC f g f') (x' : GeometricPoint U')

theorem bcDeg_ne_zero (y' : closedPoints U') : bcDeg f g hg y' ≠ 0 := by
  haveI := finite_residueField f' y'.1 y'.2
  haveI := finite_residueField f (g.base y'.1) (baseChange_closed f g hg y')
  exact residueFieldMapDegree_ne_zero g y'

/-- `π(F_{y'}^k) = h F_y^{e k} h⁻¹`. -/
theorem bc_pi_frob_pow (y' : closedPoints U') :
    ∃ h : EtaleFundamentalGroup U (x'.map g), ∀ k : ℕ,
      etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' y' ^ k) =
        h * geometricFrobeniusFamily f (x'.map g) (cpMap f g hg y') ^ (bcDeg f g hg y' * k) *
          h⁻¹ := by
  obtain ⟨h, hh⟩ := baseChange_frob f g hg x' y'
  refine ⟨h, fun k => ?_⟩
  rw [map_pow, hh, conj_pow, pow_mul]

variable (ℓ : ℕ) [Fact ℓ.Prime]

include hg in
/-- **Identity of point sums** for the index-two base change. -/
theorem baseChange_frobSum_eq [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))] [QuasiCompact f']
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] (ι' : E →+* ℂ)
    (H : Subgroup (EtaleFundamentalGroup U (x'.map g)))
    (hHN : (etaleFundamentalGroupMap f (x'.map g)).toMonoidHom.ker ≤ H) (hHidx : H.index = 2)
    (hH : ∀ (y : closedPoints U) (k : ℕ), 2 ∣ residueDegree f y.1 * k →
        geometricFrobeniusFamily f (x'.map g) y ^ k ∈ H)
    (θ : H →* Eˣ) (hsymm : SwapInv H θ)
    (hunit : ∀ (y : closedPoints U) (k : ℕ), 0 < k →
      ∀ h : geometricFrobeniusFamily f (x'.map g) y ^ k ∈ H,
      2 ∣ residueDegree f y.1 * k → IsUnitAtConj ℓ ι' ((θ ⟨_, h⟩ : Eˣ) : E))
    (n : ℕ) (hn : 1 ≤ n) :
    frobSumK f' x' (fun γ => extendByZero H (fun g => ι' ((θ g : Eˣ) : E))
        (etaleFundamentalGroupMap g x' γ)) n =
      ((frobSum f (x'.map g)
        (fun γ => (extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) γ).re) (2 * n) : ℝ) : ℂ) := by
  classical
  obtain ⟨hrange, hodd⟩ := baseChange_range f g hg x' H hHN hHidx
  have hdeg := baseChange_deg f g hg
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : EtaleFundamentalGroup U (x'.map g) → ℂ,
      Ψ = extendByZero H (fun g => ι' ((θ g : Eˣ) : E)) := ⟨_, rfl⟩
  rw [← hΨ]
  have hΨmem : ∀ (a : EtaleFundamentalGroup U (x'.map g)) (ha : a ∈ H),
      Ψ a = ι' ((θ ⟨a, ha⟩ : Eˣ) : E) := fun a ha => by rw [hΨ, extendByZero, dite_eq_left ha]
  obtain ⟨Tp, hTp_def⟩ : ∃ Tp : closedPoints U' → ℂ, Tp = fun y' =>
      if residueDegree f' y'.1 ∣ n then (residueDegree f' y'.1 : ℂ) *
        Ψ (etaleFundamentalGroupMap g x'
          (geometricFrobeniusFamily f' x' y' ^ (n / residueDegree f' y'.1))) else 0 := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T : closedPoints U → ℝ, T = fun y =>
      if residueDegree f y.1 ∣ 2 * n then (residueDegree f y.1 : ℝ) *
        (Ψ (geometricFrobeniusFamily f (x'.map g) y ^ (2 * n / residueDegree f y.1))).re
        else 0 := ⟨_, rfl⟩
  have hL : frobSumK f' x' (fun γ => Ψ (etaleFundamentalGroupMap g x' γ)) n = ∑ᶠ y', Tp y' := by
    rw [hTp_def]; simp only [frobSumK, finsum_eq_if]
  have hR : frobSum f (x'.map g) (fun γ => (Ψ γ).re) (2 * n) = ∑ᶠ y, T y := by
    rw [hT_def]; simp only [frobSum, finsum_eq_if]
  have hTpfin : (Function.support Tp).Finite :=
    (finite_setOf_closedPoints_residueDegree_le f' n).subset fun y' hy' => by
      by_contra hlt
      apply hy'
      rw [hTp_def]
      simp only
      rw [ite_eq_right]
      intro hd
      exact hlt (Nat.le_of_dvd hn hd)
  have hTfin : (Function.support T).Finite :=
    (finite_setOf_closedPoints_residueDegree_le f (2 * n)).subset fun y hy => by
      by_contra hlt
      apply hy
      rw [hT_def]
      simp only
      rw [ite_eq_right]
      intro hd
      exact hlt (Nat.le_of_dvd (by omega) hd)
  rw [hL, hR, finsum_fiberwise (cpMap f g hg) Tp hTpfin, ← Complex.ofRealHom_eq_coe,
    map_finsum Complex.ofRealHom hTfin]
  refine finsum_congr fun y => ?_
  obtain ⟨s, hs, hev, hod⟩ := baseChange_fibre f g hg y
  have hconv : ∑ᶠ (y' : closedPoints U') (_ : cpMap f g hg y' = y), Tp y' = ∑ y' ∈ s, Tp y' := by
    have : ∀ y', (cpMap f g hg y' = y) = (y' ∈ s) := fun y' => propext (hs y').symm
    simp only [this]
    exact finsum_mem_finset_eq_sum Tp s
  rw [hconv]
  by_cases hd : 2 ∣ residueDegree f y.1
  · -- even degree
    obtain ⟨hcard, hdeg1⟩ := hev hd
    obtain ⟨y1, y2, hne, h1y, h2y, h₁, h₁H, h₂, h₂H, e1, e2⟩ :=
      baseChange_coset f g hg x' H hHN hHidx y hd
    have hs1 : y1 ∈ s := (hs _).2 h1y
    have hs2' : y2 ∈ s := (hs _).2 h2y
    have hsub : ({y1, y2} : Finset (closedPoints U')) ⊆ s := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hs1
      · rw [Finset.mem_singleton.1 hz]; exact hs2'
    have hsEq : s = {y1, y2} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])).symm
    rw [hsEq, Finset.sum_pair hne]
    obtain ⟨c, hc⟩ := hd
    have hd1 : residueDegree f' y1.1 = c := by
      have := hdeg y1; rw [h1y, hdeg1 y1 hs1, hc] at this; omega
    have hd2 : residueDegree f' y2.1 = c := by
      have := hdeg y2; rw [h2y, hdeg1 y2 hs2', hc] at this; omega
    by_cases hcn : c ∣ n
    · have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hcn (by omega)
      obtain ⟨m, rfl⟩ := hcn
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; omega
        · exact h0
      have hn1 : c * m / c = m := Nat.mul_div_cancel_left m hcpos
      have h2 : 2 * (c * m) / (2 * c) = m := by
        rw [show 2 * (c * m) = (2 * c) * m by ring, Nat.mul_div_cancel_left _ (by omega)]
      have hdm : 2 ∣ residueDegree f y.1 * m := ⟨c * m, by rw [hc]; ring⟩
      have hFm := hH y m hdm
      have hu := (hunit y m hmpos hFm hdm).norm_eq
      have mem1 : h₁ * geometricFrobeniusFamily f (x'.map g) y ^ m * h₁⁻¹ ∈ H := by
        have := hrange (geometricFrobeniusFamily f' x' y1 ^ m)
        rwa [map_pow, e1, conj_pow] at this
      have mem2 : h₂ * geometricFrobeniusFamily f (x'.map g) y ^ m * h₂⁻¹ ∈ H := by
        have := hrange (geometricFrobeniusFamily f' x' y2 ^ m)
        rwa [map_pow, e2, conj_pow] at this
      have core := even_core ι' hsymm (geometricFrobeniusFamily f (x'.map g) y) h₁ h₂ c m hFm
        h₁H h₂H mem1 mem2 hu
      rw [← hΨ] at core
      simp only [hTp_def, hT_def, hd1, hd2, hc, hn1, h2, dvd_mul_right, ite_true, map_pow, e1, e2,
        mul_dvd_mul_iff_left (two_ne_zero)]
      rw [Complex.ofRealHom_eq_coe]
      push_cast at core ⊢
      linear_combination core
    · have h2 : ¬ 2 * c ∣ 2 * n := fun h => hcn ((Nat.mul_dvd_mul_iff_left (by norm_num)).1 h)
      simp only [hTp_def, hT_def, hd1, hd2, hc, ite_eq_right hcn, ite_eq_right h2]
      simp
  · -- odd degree
    obtain ⟨hcard, hdeg2⟩ := hod hd
    obtain ⟨y0, hy0⟩ := Finset.card_eq_one.1 hcard
    rw [hy0, Finset.sum_singleton]
    have hy0s : y0 ∈ s := hy0 ▸ Finset.mem_singleton_self y0
    have hcp : cpMap f g hg y0 = y := (hs _).1 hy0s
    have he : bcDeg f g hg y0 = 2 := hdeg2 y0 hy0s
    have hd' : residueDegree f' y0.1 = residueDegree f y.1 := by
      have := hdeg y0; rw [hcp, he] at this; omega
    obtain ⟨h, hh⟩ := bc_pi_frob_pow f g hg x' y0
    rw [hcp, he] at hh
    have hnF := hodd y hd
    by_cases hdn : residueDegree f y.1 ∣ n
    · obtain ⟨k, hk⟩ := hdn
      have hdpos : 0 < residueDegree f y.1 := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ (by omega)
      have hnk : n / residueDegree f y.1 = k := by
        rw [hk]; exact Nat.mul_div_cancel_left k hdpos
      have h2k : 2 * n / residueDegree f y.1 = 2 * k := by
        rw [hk, show 2 * (residueDegree f y.1 * k) = residueDegree f y.1 * (2 * k) by ring]
        exact Nat.mul_div_cancel_left _ hdpos
      have ha := hH y (2 * k) ⟨residueDegree f y.1 * k, by ring⟩
      have hc : h * geometricFrobeniusFamily f (x'.map g) y ^ (2 * k) * h⁻¹ ∈ H := by
        have := hrange (geometricFrobeniusFamily f' x' y0 ^ k)
        rwa [hh] at this
      have core := odd_core ι' hsymm (geometricFrobeniusFamily f (x'.map g) y) h (2 * k) hnF ha hc
        (residueDegree f y.1)
      rw [← hΨ] at core
      have hdvd2 : residueDegree f y.1 ∣ 2 * n := ⟨2 * k, by rw [hk]; ring⟩
      simp only [hTp_def, hT_def, hd', hnk, h2k, ite_eq_left (show residueDegree f y.1 ∣ n from ⟨k,
          hk⟩),
        ite_eq_left hdvd2, hh, Complex.ofRealHom_eq_coe]
      exact core
    · have hco : Nat.Coprime (residueDegree f y.1) 2 :=
        Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hd)
      have h2 : ¬ residueDegree f y.1 ∣ 2 * n := fun h' =>
        hdn ((Nat.Coprime.dvd_mul_left hco).1 h')
      simp only [hTp_def, hT_def, hd', ite_eq_right hdn, ite_eq_right h2]
      simp

end DirichletWeylBound.CharSum.NoStableLine
