module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedBroadPlusBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedBroadMinusBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortBroadNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedBroadBothSigns
open Complex Real

/-- The full original PLUS and MINUS broad families share one arbitrarily small
positive power width and one conductor-uniform constant. -/
theorem exists_bound {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (E γ : ℝ)(hE : 0<E)(hγ : 0<γ)(M : ℕ)(hM : 182≤M) :
    ∃δmax : ℝ,0<δmax ∧ δmax≤1/2 ∧ ∀δ : ℝ,0<δ → δ≤δmax →
    ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,
    64*Real.pi*(q:ℝ)^γ≤T → ∀b : Bool,
    ‖AdmissibleShortBroadHReplacement.broad χ b T (T^δ) M‖≤C*(q:ℝ)^E*T^(1+E) := by
  obtain ⟨δp,hp,hphalf,hplus⟩ := SelectedBroadPlusBound.exists_bound hA hprime E hE M hM
  obtain ⟨δm,hm,hmhalf,hminus⟩ := SelectedBroadMinusBound.exists_bound hA hprime E γ hE hγ M
  refine ⟨min δp δm,lt_min hp hm,(min_le_left _ _).trans hphalf,?_⟩
  intro δ hδ hδmax
  obtain ⟨C,hC,hc⟩ := hplus δ γ hδ (hδmax.trans (min_le_left _ _)) hγ
  obtain ⟨D,hD,hd⟩ := hminus δ hδ (hδmax.trans (min_le_right _ _))
  refine ⟨C+D,by positivity,?_⟩
  intro q iq hq χ hχ T hT b
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hT0 : 0<T := lt_of_lt_of_le (by positivity : 0<64*Real.pi*(q:ℝ)^γ) hT
  cases b
  · exact (hc q hq χ hχ T hT).trans (by gcongr;linarith)
  · exact (hd q hq χ hχ T hT).trans (by gcongr;linarith)

/-- The original signed broad spectral producer follows from the actual NEWshort
residual sign. The prime-field bound and residual sign remain explicit premises. -/
theorem natural_bound_of_residual {A : ℝ}(hA : 2≤A)(hprime : PrimeFieldCharacterSumBound A)
    (M : ℕ)(hM : 182≤M)
    (hr : ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive → χ≠1 →
      ∀T Δ : ℝ,∀hΔ : 1≤Δ,∀hT : Δ^2≤T,0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re) :
    NaturalShortBroadReduction.Bound M :=
  NaturalShortBroadNorm.bound_of_norm_and_residual M
    (fun E γ hE hγ=>exists_bound hA hprime E γ hE hγ M hM) hr

end DirichletWeylBound.SelectedBroadBothSigns
