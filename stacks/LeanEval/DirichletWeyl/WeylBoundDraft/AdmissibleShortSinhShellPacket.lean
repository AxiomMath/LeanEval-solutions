module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortIndependentPacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhShellPacket
open SinhShellGeometry

/-- The actual corrected packet on a nonsingular independent sinh-shell chart. -/
def packetJet {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (s T Δ b Y₁ Y₂ : ℝ)(p : Domain) : ℂ :=
  AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂ (geometry p)

lemma contDiff_packetJet {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (packetJet χ j l m s T Δ b Y₁ Y₂) :=
  (AdmissibleShortIndependentPacket.contDiff_packetJet χ j l m hs hΔ hDT hb Y₁ Y₂).comp contDiff_geometry

/-- Full true shell/spatial jets retain arbitrary W-decay, uniformly as the shell radius tends to zero. -/
theorem exists_decay {K : Set Domain}(hK : IsCompact K)(M N j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀p,project p∈K →
      ‖iteratedFDeriv ℝ N (packetJet χ j l m s T Δ b Y₁ Y₂) p‖≤C/(1+|p.2.2|)^M := by
  let K' := (fun p=>AdmissibleShortIndependentGeometry.project (geometry p)) '' K
  have hK' : IsCompact K' := hK.image (by
    change Continuous (fun p : Domain=>(physical p,(parameters p,p.2.1.2),(0:ℝ)))
    exact contDiff_physical.continuous.prodMk
      ((contDiff_parameters.continuous.prodMk (by fun_prop)).prodMk continuous_const))
  obtain ⟨D,hD,hd⟩ := exists_geometry_jets hK N
  have hbound (n : ℕ)(hn : n≤N) : ∃B : ℝ,0<B ∧
      ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀p,project p∈K →
      ‖iteratedFDeriv ℝ n (AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂) (geometry p)‖≤B/(1+|p.2.2|)^M := by
    obtain ⟨B,hB,hb⟩ := AdmissibleShortIndependentPacket.exists_decay hK' M n j l m
    refine ⟨B,hB,?_⟩
    intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt p hp
    have hp' : AdmissibleShortIndependentGeometry.project (geometry p)∈K' :=
      ⟨project p,hp,(projected_geometry p).symm⟩
    exact hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt (geometry p) hp'
  choose B hB hb using hbound
  let A : ℝ := ∑n : Fin (N+1),B n.val (by omega)
  have hA : 0<A := Finset.sum_pos (fun n _=>hB n.val (by omega)) Finset.univ_nonempty
  refine ⟨(N.factorial:ℝ)*A*D^N,by positivity,?_⟩
  intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt p hp
  have hDT' : Δ≤T := by nlinarith
  have hf := AdmissibleShortIndependentPacket.contDiff_packetJet χ j l m hs hΔ hDT' hbt.le Y₁ Y₂
  have hden : 0<(1+|p.2.2|)^M := by positivity
  have hj (i : ℕ)(hi : i≤N) :
      ‖iteratedFDeriv ℝ i (AdmissibleShortIndependentPacket.packetJet χ j l m s T Δ b Y₁ Y₂) (geometry p)‖≤A/(1+|p.2.2|)^M := by
    have hBA : B i hi≤A := by
      exact Finset.single_le_sum (fun n _=>(hB n.val (by omega)).le) (Finset.mem_univ (⟨i,by omega⟩:Fin (N+1)))
    exact (hb i hi χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt p hp).trans
      (div_le_div_of_nonneg_right hBA hden.le)
  have hh := norm_iteratedFDeriv_comp_le hf contDiff_geometry (by simp : (N:ℕ∞ω)≤∞) p
    (C:=A/(1+|p.2.2|)^M) (D:=D) hj (fun i hi hiN=>hd i hi hiN p hp)
  exact hh.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortSinhShellPacket
