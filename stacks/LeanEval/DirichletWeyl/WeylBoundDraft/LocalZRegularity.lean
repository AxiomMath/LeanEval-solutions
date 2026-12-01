module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZPrincipal
public import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LocalZRegularity

open Complex Filter Set LocalGeometricSeries
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

theorem differentiable_ramanujan_term (k : ℕ) (η : ℕ → ℂ) (n : ℕ) :
    Differentiable ℂ (fun s : ℂ => LocalRamanujanSeries.term (p := p) k η s n) := by
  unfold LocalRamanujanSeries.term
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  fun_prop

/-- The actual infinite scalar series is holomorphic to the right of one half. -/
theorem differentiableAt_ramanujan_series (k : ℕ) (hk : k = 1 ∨ k = 2) (η : ℕ → ℂ)
    (hη : ∀ n, ‖η n‖ ≤ 1) (s : ℂ) (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (LocalRamanujanSeries.series (p := p) k η) s := by
  let a : ℝ := (s.re+1/2)/2
  have ha : 1/2 < a := by dsimp [a]; linarith
  have has : a < s.re := by dsimp [a]; linarith
  have ho : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    (summable_weight (Fact.out : p.Prime).two_le k ha)
    (fun n => (differentiable_ramanujan_term (p := p) k η n).differentiableOn (s := {z : ℂ | a < z.re}))
    ho (fun n z hz => LocalRamanujanSeries.norm_term_le k hk η hη z hz.le n)
  exact hd.differentiableAt (ho.mem_nhds has)

/-- The four-variable principal local series is jointly holomorphic in its domain. -/
theorem differentiableAt_principal_series (k : ℕ) (hk : k = 1 ∨ k = 2)
    (χ : DirichletCharacter ℂ (p^k)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    DifferentiableAt ℂ (LocalZ.series k 1 χ η) s := by
  have hi (i : Fin 4) : DifferentiableAt ℂ
      (fun z : Fin 4 → ℂ => LocalRamanujanSeries.series (p := p) k (η i) (z i)) s := by
    have hout : DifferentiableAt ℂ (LocalRamanujanSeries.series (p := p) k (η i)) (s i) :=
      differentiableAt_ramanujan_series (p := p) k hk (η i) (hη i) (s i) (hs i)
    have he : DifferentiableAt ℂ (fun z : Fin 4 → ℂ => z i) s := by fun_prop
    simpa only [Function.comp_def] using hout.comp s he
  let F : (Fin 4 → ℂ) → ℂ := fun z =>
    LocalRamanujanSeries.series (p := p) k (η 0) (z 0)*LocalRamanujanSeries.series (p := p) k (η 1) (z 1)*
      LocalRamanujanSeries.series (p := p) k (η 2) (z 2) +
      ((p^k : ℕ) : ℂ)*χ (-1)*LocalRamanujanSeries.series (p := p) k (η 3) (z 3)
  have hF : DifferentiableAt ℂ F s := by
    dsimp [F]
    have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
    fun_prop
  have hopen : IsOpen {z : Fin 4 → ℂ | ∀ i, 1/2 < (z i).re} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (by fun_prop))
  have he : LocalZ.series k 1 χ η =ᶠ[𝓝 s] F := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact LocalZPrincipal.series_eq k hk χ hχ η hη0 hη z hz
  exact hF.congr_of_eventuallyEq he

end DirichletWeylBound.LocalZRegularity
