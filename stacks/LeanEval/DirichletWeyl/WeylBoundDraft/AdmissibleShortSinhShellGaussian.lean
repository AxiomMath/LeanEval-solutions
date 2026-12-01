module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhShellPacket
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhShellGaussian
open TriplePhaseStationaryJets
abbrev Param := EuclideanSpace ℝ (Fin 6)

def coordinatesLinear : (Param×TriplePhaseGeometry.Vector)→ₗ[ℝ] SinhShellGeometry.Domain where
  toFun x := ((x.1 0,x.1 1),((fun i : Fin 3=>x.1 ⟨i.val+2,by omega⟩),x.2),x.1 5)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

def coordinates : (Param×TriplePhaseGeometry.Vector)→L[ℝ] SinhShellGeometry.Domain :=
  coordinatesLinear.toContinuousLinearMap

def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ)(x : Param×TriplePhaseGeometry.Vector) : ℂ :=
  AdmissibleShortSinhShellPacket.packetJet χ j l m s T Δ b Y₁ Y₂ (coordinates x)

lemma contDiff_amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (amplitude χ j l m s T Δ b Y₁ Y₂) :=
  (AdmissibleShortSinhShellPacket.contDiff_packetJet χ j l m hs hΔ hDT hb Y₁ Y₂).comp coordinates.contDiff

lemma amplitude_zero {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ)(p : Param)(z : TriplePhaseGeometry.Vector)(hz : z∉commonSupport) :
    amplitude χ j l m s T Δ b Y₁ Y₂ (p,z)=0 := by
  have hm : AdmissibleShortIndependentGeometry.multiplier (SinhShellGeometry.geometry (coordinates (p,z)))=0 := by
    by_contra hn
    exact hz (AdmissibleShortGaussianAmplitude.multiplier_support _ hn)
  simp only [amplitude,AdmissibleShortSinhShellPacket.packetJet,
    AdmissibleShortIndependentPacket.packetJet,hm,zero_mul]

lemma exists_decay {K : Set SinhShellGeometry.Domain}(hK : IsCompact K)(M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀x : Param×TriplePhaseGeometry.Vector,
      SinhShellGeometry.project (coordinates x)∈K →
      ‖iteratedFDeriv ℝ N (amplitude χ j l m s T Δ b Y₁ Y₂) x‖≤C/(1+|x.1 5|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhShellPacket.exists_decay hK M N j l m
  refine ⟨C*(‖coordinates‖+1)^N,by positivity,?_⟩
  intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt x hx
  have hDT' : Δ≤T := by nlinarith
  have hf := AdmissibleShortSinhShellPacket.contDiff_packetJet χ j l m hs hΔ hDT' hbt.le Y₁ Y₂
  change ‖iteratedFDeriv ℝ N ((AdmissibleShortSinhShellPacket.packetJet χ j l m s T Δ b Y₁ Y₂) ∘ coordinates) x‖≤_
  rw [coordinates.iteratedFDeriv_comp_right hf x (by simp : (N:ℕ∞ω)≤∞)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ N (AdmissibleShortSinhShellPacket.packetJet χ j l m s T Δ b Y₁ Y₂) (coordinates x)‖*
        ∏_i : Fin N,‖coordinates‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (C/(1+|x.1 5|)^M)*(‖coordinates‖+1)^N := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      gcongr
      · exact hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt (coordinates x) hx
      · linarith
    _ = _ := by ring

lemma exists_decay_up_to {K : Set SinhShellGeometry.Domain}(hK : IsCompact K)(M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀n≤N,∀x : Param×TriplePhaseGeometry.Vector,
      SinhShellGeometry.project (coordinates x)∈K →
      ‖iteratedFDeriv ℝ n (amplitude χ j l m s T Δ b Y₁ Y₂) x‖≤C/(1+|x.1 5|)^M := by
  induction N with
  | zero =>
    obtain ⟨C,hC,hb⟩ := exists_decay hK M 0 j l m
    refine ⟨C,hC,?_⟩
    intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt n hn x hx
    have hn : n=0 := by omega
    subst n
    exact hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt x hx
  | succ N ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := exists_decay hK M (N+1) j l m
    refine ⟨C+D,by positivity,?_⟩
    intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt n hn x hx
    by_cases hN : n≤N
    · exact (hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt n hN x hx).trans (by gcongr;linarith)
    · have hn : n=N+1 := by omega
      subst n
      exact (hd χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt x hx).trans (by gcongr;linarith)

/-- The true Gaussian integral of the corrected original MINUS shell amplitude. -/
def packet {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u : ℝ)(p : Param) : ℂ :=
  TriplePhaseParameterJets.family σ (amplitude χ j l m s T Δ b Y₁ Y₂) u p

/-- Every independent shell/log-H jet retains sharp H^-3/2 and arbitrary scaled-packet decay.
The shell radius may approach zero: only H=X*sinh(v)≥1 is required for Gaussian decay. -/
theorem exists_bound {K : Set SinhShellGeometry.Domain}(hK : IsCompact K)(M J n j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ : ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀p : Param,
      (∀z∈commonSupport,SinhShellGeometry.project (coordinates (p,z))∈K) → ∀H : ℝ,1≤H →
      ‖iteratedFDeriv ℝ J (fun u=>iteratedFDeriv ℝ n (packet χ j l m σ s T Δ b Y₁ Y₂ u) p)
        (Real.log H)‖≤C*H^(-3/2:ℝ)/(1+|p 5|)^M := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseLocalJointJetBound.exists_bound (d:=6) J
  obtain ⟨B,hB,hamp⟩ := exists_decay_up_to hK M (n+(2*J+4)) j l m
  refine ⟨C*(volume commonSupport).toReal*B+1,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ hσ hs hΔ hDT hbt p hp H hH
  have hDT' : Δ≤T := by nlinarith
  have hden : 0<(1+|p 5|)^M := by positivity
  have h := hb σ hσ (amplitude χ j l m s T Δ b Y₁ Y₂)
    (contDiff_amplitude χ j l m hs hΔ hDT' hbt.le Y₁ Y₂)
    commonSupport compact_commonSupport (amplitude_zero χ j l m s T Δ b Y₁ Y₂)
    n p (B/(1+|p 5|)^M) (div_nonneg hB.le hden.le)
    (fun k hk z hz=>hamp χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt (n+k) (by omega) (p,z) (hp z hz)) H hH
  apply h.trans
  calc
    _ = (C*(volume commonSupport).toReal*B)*H^(-3/2:ℝ)/(1+|p 5|)^M := by ring
    _ ≤ _ := by gcongr;linarith

end DirichletWeylBound.AdmissibleShortSinhShellGaussian
