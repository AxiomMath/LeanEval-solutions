module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalProfileGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalBranches
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson

/-- The center of the original modulus q*x_3, not the complementary coordinate alone. -/
def modulus (q : ℕ) (k : Index 4) : ℝ := (q:ℝ)*scales k 3

def numerator (v : DyadicTailSummation.Index) : ℝ := Real.sqrt (∏i,DyadicPoisson.scales v.2 i)

def physicalX (q : ℕ) (v : DyadicTailSummation.Index) (k : Index 4) : ℝ := numerator v/modulus q k

lemma modulus_pos {q : ℕ} [NeZero q] (k : Index 4) : 0<modulus q k := by
  unfold modulus
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)) (scales_pos k 3)

lemma numerator_pos (v : DyadicTailSummation.Index) : 0<numerator v :=
  Real.sqrt_pos.mpr (Finset.prod_pos (fun i _=>DyadicPoisson.scales_pos v.2 i))

lemma physicalX_pos {q : ℕ} [NeZero q] (v : DyadicTailSummation.Index) (k : Index 4) : 0<physicalX q v k :=
  div_pos (numerator_pos v) (modulus_pos k)

lemma support_modulus {q : ℕ} [NeZero q] {P : Space 4→ℂ} {k : Index 4} {x : Space 4}
    (hx : x∈Function.support (packet P k)) :
    modulus q k/2≤(q:ℝ)*x 3 ∧ (q:ℝ)*x 3≤2*modulus q k := by
  have h := support_scales P k hx 3
  have hq : (0:ℝ)≤q := Nat.cast_nonneg q
  have hl := mul_le_mul_of_nonneg_left h.1 hq
  have hu := mul_le_mul_of_nonneg_left h.2 hq
  dsimp [modulus]
  constructor <;> nlinarith

/-- Every physical point, not only the dyadic center, has the stated X range. -/
lemma support_physicalX {q : ℕ} [NeZero q] (v : DyadicTailSummation.Index)
    {P : Space 4→ℂ} {k : Index 4} {x : Space 4} (hx : x∈Function.support (packet P k)) :
    physicalX q v k/2≤numerator v/((q:ℝ)*x 3) ∧
      numerator v/((q:ℝ)*x 3)≤2*physicalX q v k := by
  obtain ⟨hl,hu⟩ := support_modulus (q:=q) hx
  exact PhysicalProfileGeometry.ratio_bounds (numerator_pos v).le (modulus_pos k) hl hu

inductive Branch where
  | smallU | transition | largeU
  deriving DecidableEq

instance : Fintype Branch where
  elems := {.smallU,.transition,.largeU}
  complete := by intro B;cases B <;> simp

/-- True support factors are retained: small U uses X_center>=2T²; the large-U boundary
uses X_center<T²/(2E). The transition interval is never silently discarded. -/
def branch (q : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (k : Index 4) : Branch :=
  if 2*T^2≤physicalX q v k then .smallU
  else if T^2/(2*E)≤physicalX q v k then .transition else .largeU

def selected (q K : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (B : Branch) : Finset (Index 4) :=
  (packets 4 K).filter (fun k=>branch q T E v k=B)

lemma smallU_iff (q : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (k : Index 4) :
    branch q T E v k=.smallU ↔ 2*T^2≤physicalX q v k := by
  unfold branch
  split_ifs <;> simp_all

lemma transition_iff (q : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (k : Index 4) :
    branch q T E v k=.transition ↔ physicalX q v k<2*T^2 ∧ T^2/(2*E)≤physicalX q v k := by
  unfold branch
  split_ifs <;> simp_all

lemma largeU_iff (q : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (k : Index 4) :
    branch q T E v k=.largeU ↔ physicalX q v k<2*T^2 ∧ physicalX q v k<T^2/(2*E) := by
  unfold branch
  split_ifs <;> simp_all

lemma smallU_support {q : ℕ} [NeZero q] {T E : ℝ} (v : DyadicTailSummation.Index)
    {P : Space 4→ℂ} {k : Index 4} {x : Space 4} (hx : x∈Function.support (packet P k))
    (hB : branch q T E v k=.smallU) : T^2≤numerator v/((q:ℝ)*x 3) := by
  exact PhysicalProfileGeometry.smallU ((smallU_iff q T E v k).mp hB)
    (support_physicalX (q:=q) v hx).1

lemma transition_support {q : ℕ} [NeZero q] {T E : ℝ} (hE : 0<E) (v : DyadicTailSummation.Index)
    {P : Space 4→ℂ} {k : Index 4} {x : Space 4} (hx : x∈Function.support (packet P k))
    (hB : branch q T E v k=.transition) : T^2≤(4*E)*(numerator v/((q:ℝ)*x 3)) := by
  exact PhysicalProfileGeometry.transition hE ((transition_iff q T E v k).mp hB).2
    (support_physicalX (q:=q) v hx).1

lemma largeU_support {q : ℕ} [NeZero q] {T E : ℝ} (hE : 0<E) (v : DyadicTailSummation.Index)
    {P : Space 4→ℂ} {k : Index 4} {x : Space 4} (hx : x∈Function.support (packet P k))
    (hB : branch q T E v k=.largeU) : E*(numerator v/((q:ℝ)*x 3))<T^2 := by
  exact PhysicalProfileGeometry.largeU hE ((largeU_iff q T E v k).mp hB).2
    (support_physicalX (q:=q) v hx).2

lemma sum_selected (q K : ℕ) (T E : ℝ) (v : DyadicTailSummation.Index) (f : Index 4→ℂ) :
    (∑B : Branch,∑k∈selected q K T E v B,f k)=∑k∈packets 4 K,f k := by
  classical
  simp only [selected,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- Exact physical branch decomposition of the entire original finite family. -/
lemma finite_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T E : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑B : Branch,∑k∈selected q K T E v B,
        AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k := by
  simp_rw [sum_selected]
  exact AdmissibleShortPhysicalSpectrum.finite_eq χ hχ b T hΔ M K hQ hK

/-- Each physical branch may use its own genuine contour. All sixteen strata remain present. -/
lemma finite_spectral_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T E : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M K : ℕ) (hQ : 0≤(q:ℝ)*T)
    (hK : ∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K)
    (c : Branch→ℝ) (hc : ∀B,0<c B) (hc1 : ∀B,c B<1/2)
    (τ : Branch→Fin 4→ℝ) (hτ : ∀B i,1/2<τ B i) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑B : Branch,∑k∈selected q K T E v B,
        ((2*π:ℝ)^4:ℂ)⁻¹*
          (PrincipalResidueBound.residueSum χ (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) (c B)+
            ∫t : Space 4,verticalSpectrum (AdmissibleShortPhysicalProfile.profile χ b T Δ M v e k) (τ B) t*
              SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine (τ B) t)) := by
  rw [finite_eq χ hχ b T E hΔ M K hQ hK]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro k _
  exact AdmissibleShortPhysicalSpectrum.series_eq_residues hq χ hχ b T hΔ M v e k (hc B) (hc1 B) (τ B) (hτ B)

end DirichletWeylBound.AdmissibleShortPhysicalBranches
