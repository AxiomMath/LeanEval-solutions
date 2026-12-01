module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeNeighborIntegrality
public import LeanEval.DirichletWeyl.WeylBoundDraft.TraceZeroInvariantCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLattice

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ActualPrimeNeighborCount
open PrimeHeckeRepresentatives PrimeNeighborReduction PrimeNeighborIntegrality TernaryThetaLattice
variable (p : ℕ) [Fact p.Prime]

/-- The literal source Hecke representative sends the actual original lattice vector into that lattice. -/
def Neighbor {N : ℕ} (v : Lattice N) (i : Index p) : Prop :=
  ∃ w : Lattice N,conjugate p v.val i=fun j=>(w.val j:ℚ)

lemma neighbor_iff_integral {N : ℕ} (hN : p.Coprime N) (v : Lattice N) (i : Index p) :
    Neighbor p v i ↔ Integral p v.val i := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.val,hw⟩
  · rintro ⟨w,hw⟩
    refine ⟨⟨w,?_⟩,hw⟩
    induction i using OnePoint.rec with
    | infty =>
      rw [conjugate_infty] at hw
      have hh : (v.val 2:ℚ)/(p:ℚ)=(w 2:ℚ) := congrFun hw 2
      have hz : v.val 2=w 2*(p:ℤ) := by exact_mod_cast (div_eq_iff (prime_ne_zero p)).mp hh
      apply Int.dvd_of_dvd_mul_left_of_gcd_one (hz ▸ v.property)
      simpa only [Int.gcd_natCast_natCast] using hN.symm.gcd_eq_one
    | coe b =>
      rw [conjugate_coe] at hw
      have hh : (((p:ℤ)*v.val 2:ℤ):ℚ)=(w 2:ℚ) := congrFun hw 2
      have hz : (p:ℤ)*v.val 2=w 2 := by exact_mod_cast hh
      rw [←hz]
      exact dvd_mul_of_dvd_right v.property _

lemma neighbor_iff_invariant {N : ℕ} (hN : p.Coprime N) (v : Lattice N) (i : Index p) :
    Neighbor p v i ↔ TraceZeroInvariantLines.Invariant (reduce p v.val) (line p i) :=
  (neighbor_iff_integral p hN v i).trans (integral_iff_invariant p v.val i)

/-- Actual original-level rational source-neighbors biject with genuine invariant lines. -/
def neighborEquiv {N : ℕ} (hN : p.Coprime N) (v : Lattice N) :
    {i : Index p // Neighbor p v i} ≃
      {L : TraceZeroInvariantLines.Line (ZMod p) // TraceZeroInvariantLines.Invariant (reduce p v.val) L} :=
  (line p).subtypeEquiv (neighbor_iff_invariant p hN v)

/-- Actual cardinality of the source-neighbor integrality conditions. -/
def count {N : ℕ} (v : Lattice N) : ℕ := Nat.card {i : Index p // Neighbor p v i}

lemma count_eq {N : ℕ} (hN : p.Coprime N) (v : Lattice N) :
    count p v=TraceZeroInvariantCount.count (reduce p v.val) :=
  Nat.card_congr (neighborEquiv p hN v)

lemma reduce_quadratic (v : Fin 3→ℤ) :
    TernaryTraceZero.quadratic (reduce p v)=((TernaryTraceZero.quadratic v : ℤ) : ZMod p) := by
  simp [TernaryTraceZero.quadratic,reduce]

lemma reduce_zero_iff (v : Fin 3→ℤ) : reduce p v=0 ↔ ∀ j,(p:ℤ)∣v j := by
  simp only [funext_iff,reduce,Pi.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma reduction_matrix (v : Fin 3→ℤ) :
    TernaryTraceZero.matrix (reduce p v)=
      (TernaryTraceZero.matrix v).map (Int.castRingHom (ZMod p)) := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [TernaryTraceZero.matrix,reduce]

lemma reduce_matrix_zero_iff (v : Fin 3→ℤ) :
    TernaryTraceZero.matrix (reduce p v)=0 ↔ reduce p v=0 := by
  have h0 : TernaryTraceZero.matrix (0 : Fin 3→ZMod p)=0 := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [TernaryTraceZero.matrix]
  constructor
  · intro h
    exact TernaryTraceZero.matrix_injective (h.trans h0.symm)
  · intro h
    rw [h,h0]

lemma count_zero {N : ℕ} (hN : p.Coprime N) (v : Lattice N) (hv : reduce p v.val=0) :
    count p v=p+1 := by
  rw [count_eq p hN v,hv,TraceZeroInvariantCount.count_zero,ZMod.card]

lemma count_nonzero {N : ℕ} (hN : p.Coprime N) (hp2 : p≠2) (v : Lattice N)
    (hv : reduce p v.val≠0) :
    (count p v:ℤ)=1+quadraticChar (ZMod p) ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p) := by
  rw [count_eq p hN v,TraceZeroInvariantCount.count_nonzero (by simpa only [ZMod.ringChar_zmod_n] using hp2) _ hv,
    reduce_quadratic]

/-- Full finite multiplicity formula for the unchanged original level q² source lattice at p∤2q. -/
lemma original (q : ℕ) (hgood : ¬p∣2*q) (v : Lattice (q*q)) :
    (count p v:ℤ)=if reduce p v.val=0 then (p:ℤ)+1
      else 1+quadraticChar (ZMod p) ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p) := by
  classical
  have hc : p.Coprime (2*q) := ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hgood
  have hq : p.Coprime q := hc.of_dvd_right (dvd_mul_left q 2)
  have h2 : p.Coprime 2 := hc.of_dvd_right (dvd_mul_right 2 q)
  have hp2 : p≠2 := by
    intro hp2
    subst p
    norm_num at h2
  split_ifs with hv
  · exact_mod_cast count_zero p (hq.mul_right hq) v hv
  · exact count_nonzero p (hq.mul_right hq) hp2 v hv

/-- The exceptional branch is exactly the zero reduction of the actual integral matrix. -/
lemma original_matrix (q : ℕ) (hgood : ¬p∣2*q) (v : Lattice (q*q)) :
    (count p v:ℤ)=if (TernaryTraceZero.matrix v.val).map (Int.castRingHom (ZMod p))=0
      then (p:ℤ)+1 else 1+quadraticChar (ZMod p) ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p) := by
  simpa only [←reduction_matrix,reduce_matrix_zero_iff] using original p q hgood v

lemma original_nilpotent (q : ℕ) (hgood : ¬p∣2*q) (v : Lattice (q*q))
    (hv : reduce p v.val≠0) (hD : ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p)=0) :
    count p v=1 := by
  have h:=original p q hgood v
  simpa [hv,hD] using h

lemma original_split (q : ℕ) (hgood : ¬p∣2*q) (v : Lattice (q*q))
    (hv : reduce p v.val≠0) (hD : ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p)≠0)
    (hs : IsSquare ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p)) : count p v=2 := by
  have h:=original p q hgood v
  rw [ite_eq_right hv,(quadraticChar_one_iff_isSquare hD).mpr hs] at h
  exact_mod_cast h

lemma original_nonsplit (q : ℕ) (hgood : ¬p∣2*q) (v : Lattice (q*q))
    (hv : reduce p v.val≠0) (hs : ¬IsSquare ((TernaryTraceZero.quadratic v.val : ℤ) : ZMod p)) : count p v=0 := by
  have h:=original p q hgood v
  rw [ite_eq_right hv,quadraticChar_neg_one_iff_not_isSquare.mpr hs] at h
  simpa using h

end DirichletWeylBound.ActualPrimeNeighborCount
