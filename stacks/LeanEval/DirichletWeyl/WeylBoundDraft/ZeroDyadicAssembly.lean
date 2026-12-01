module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualZeroModulusLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicScaleCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroDyadicAssembly
open DyadicPoisson NormalizedMinusEstimate

abbrev Index := Fin 4 → ℕ

def primal (v : Index) : DyadicSeries.Scale := ((v 0,v 1),v 2)
def modulus (v : Index) : ℝ := (2:ℝ)^(v 3)

/-- All positive complementary moduli in the actual dyadic modulus band. -/
def moduli (q : ℕ) (C : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2*C/(q:ℝ)⌋₊).filter (fun r => C/2 ≤ (q:ℝ)*r)

theorem mem_moduli {q r : ℕ} {C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) :
    r ∈ moduli q C ↔ 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  simp only [moduli,Finset.mem_filter,Finset.mem_Icc]
  rw [Nat.le_floor_iff (by positivity : 0 ≤ 2*C/(q:ℝ)),le_div_iff₀ hq0]
  constructor
  · rintro ⟨⟨hr,hu⟩,hl⟩
    exact ⟨hr,hl,by simpa [mul_comm] using hu⟩
  · rintro ⟨hr,hl,hu⟩
    exact ⟨⟨hr,by simpa [mul_comm] using hu⟩,hl⟩

def admissible (q T η : ℝ) (v : Index) : Prop :=
  q/2 ≤ modulus v ∧
  scales (primal v) 1*scales (primal v) 2 ≤ q^2*T^2*(q^η)^2 ∧
  argumentScale (primal v) (modulus v) ≤ T^2*q^η

def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ) (v : Index) : ℝ :=
  ∑ r ∈ moduli q (modulus v),
    (ActualZeroModulus.mass χ T d (primal v) false r +
     ActualZeroModulus.mass χ T d (primal v) true r)

/-- Sum all zero-frequency patterns, both signs and four actual dyadic indices.
The modulus band and its count are supplied here, rather than assumed. -/
theorem exists_sum_bound {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ,
      1 ≤ T → T ≤ q → 0 < d →
      ∀ S : Finset Index, (∀ v ∈ S, ∀ i, (2:ℝ)^(v i) ≤ (q:ℝ)^L) →
      (∀ v ∈ S, admissible q T η v) →
      (∑ v ∈ S, mass χ T d v) ≤ K*T^13*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := ActualZeroModulusLoss.exists_bound (L+1) (by linarith) (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 4 hL (half_pos hε)
  refine ⟨η,2*K*D,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd S hscale hadm
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hpoint (v : Index) (hv : v ∈ S) : mass χ T d v ≤ 2*K*T^13*(q:ℝ)^(ε/2) := by
    have hC0 : 0 < modulus v := by unfold modulus; positivity
    have had := hadm v hv
    have hband (r : ℕ) (hr : r ∈ moduli q (modulus v)) :=
      (mem_moduli (by omega : 0 < q) hC0.le).mp hr
    have hcap (r : ℕ) (hr : r ∈ moduli q (modulus v)) : ((q*r:ℕ):ℝ) ≤ (q:ℝ)^(L+1) := by
      calc
        _ ≤ 2*modulus v := by simpa only [Nat.cast_mul] using (hband r hr).2.2
        _ ≤ (q:ℝ)*(q:ℝ)^L := by
          have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
          exact mul_le_mul hq2r (hscale v hv 3) hC0.le hq0.le
        _ = _ := by rw [Real.rpow_add hq0,Real.rpow_one]; ring
    have hp := hb q hq2 hq χ hχ T d (modulus v) hT hTq hd had.1 (primal v) had.2.1 had.2.2
      (moduli q (modulus v)) false hband hcap
    have hm := hb q hq2 hq χ hχ T d (modulus v) hT hTq hd had.1 (primal v) had.2.1 had.2.2
      (moduli q (modulus v)) true hband hcap
    unfold mass
    rw [Finset.sum_add_distrib]
    linarith
  calc
    _ ≤ ∑ _v ∈ S, 2*K*T^13*(q:ℝ)^(ε/2) := Finset.sum_le_sum hpoint
    _ = (S.card:ℝ)*(2*K*T^13*(q:ℝ)^(ε/2)) := by simp
    _ ≤ (D*(q:ℝ)^(ε/2))*(2*K*T^13*(q:ℝ)^(ε/2)) := by
      gcongr
      exact hcount q hq1 S hscale
    _ = _ := by
      have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) = (q:ℝ)^ε := by rw [← Real.rpow_add hq0]; congr 1; ring
      calc
        _ = (2*K*D)*T^13*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.ZeroDyadicAssembly
