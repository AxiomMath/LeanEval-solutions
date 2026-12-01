module

public import LeanEval.Ore.Lie.GLNielsen.FrevAlg

/-!
# `frev` preserves coprimality and `UReg` (P2 helper)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

theorem coeff_zero_ne_of_dvd {z f : K[X]} (hz : z ∣ f) (hf : f.coeff 0 ≠ 0) : z.coeff 0 ≠ 0 := by
  obtain ⟨s, rfl⟩ := hz
  rw [Polynomial.mul_coeff_zero] at hf
  exact left_ne_zero_of_mul hf

theorem coeff_zero_ne_of_dvd' {z f : K[X]} (hz : z ∣ f) (hf : f.coeff 0 ≠ 0) :
    ∃ s, f = z * s ∧ s.coeff 0 ≠ 0 := by
  obtain ⟨s, rfl⟩ := hz
  rw [Polynomial.mul_coeff_zero] at hf
  exact ⟨s, rfl, right_ne_zero_of_mul hf⟩

theorem isCoprime_frev {p q : K[X]} (hp : p.Monic) (hq : q.Monic) (hp0 : p.coeff 0 ≠ 0)
    (hq0 : q.coeff 0 ≠ 0) (h : IsCoprime p q) : IsCoprime (frev p) (frev q) := by
  have hfp0 : (frev p).coeff 0 ≠ 0 := by rw [coeff_zero_frev hp hp0]; exact inv_ne_zero hp0
  have hfq0 : (frev q).coeff 0 ≠ 0 := by rw [coeff_zero_frev hq hq0]; exact inv_ne_zero hq0
  refine isCoprime_of_prime_dvd (fun h0 => (frev_monic hp hp0).ne_zero h0.1) ?_
  intro z hz hzp hzq
  obtain ⟨s, hs, hs0⟩ := coeff_zero_ne_of_dvd' hzp hfp0
  obtain ⟨t, ht, ht0⟩ := coeff_zero_ne_of_dvd' hzq hfq0
  have hz0 := coeff_zero_ne_of_dvd hzp hfp0
  have e1 : p = frev z * frev s := by
    rw [← frev_mul hz0 hs0, ← hs, frev_frev hp hp0]
  have e2 : q = frev z * frev t := by
    rw [← frev_mul hz0 ht0, ← ht, frev_frev hq hq0]
  have hu : IsUnit (frev z) := h.isUnit_of_dvd' ⟨_, e1⟩ ⟨_, e2⟩
  have hd : (frev z).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  have hd' : z.natDegree = 0 := by
    unfold frev at hd
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hz0), Polynomial.reverse_natDegree,
      natTrailingDegree_zero_of hz0] at hd
    simpa using hd
  apply hz.not_isUnit
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd']
  exact isUnit_C.2 (isUnit_iff_ne_zero.2 hz0)

theorem frev_map (σ : K →+* K) {f : K[X]} (h0 : f.coeff 0 ≠ 0) :
    frev (f.map σ) = (frev f).map σ := by
  have h0' : (f.map σ).coeff 0 ≠ 0 := by rw [coeff_map]; exact (map_ne_zero σ).2 h0
  have hd : (f.map σ).natDegree = f.natDegree := Polynomial.natDegree_map σ
  ext n
  unfold frev
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_reverse, hd, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.coeff_C_mul]
  simp [Polynomial.coeff_map, Polynomial.coeff_reverse]

theorem ureg_frev {σ : K →+* K} {g : K[X]} (hm : g.Monic) (h0 : g.coeff 0 ≠ 0) (h : UReg σ g) :
    UReg σ (frev g) := by
  have hmm : (g.map σ).Monic := hm.map σ
  have h0' : (g.map σ).coeff 0 ≠ 0 := by rw [coeff_map]; exact (map_ne_zero σ).2 h0
  have hq : (frev (g.map σ)).Monic := frev_monic hmm h0'
  have hq0 : (frev (g.map σ)).coeff 0 ≠ 0 := by
    rw [coeff_zero_frev hmm h0']; exact inv_ne_zero h0'
  have := isCoprime_frev hm hq h0 hq0 h
  unfold UReg
  rw [← frev_map σ h0, frev_frev hmm h0']
  rwa [frev_frev hmm h0'] at this

end CFSG.LeanEval.Ore.GLNielsen
