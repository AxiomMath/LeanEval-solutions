module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAllRangeBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroAllRangeAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSingleSignZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.OuterHarmonicWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TruncatedSingleSign
open Complex Real

/-- One actual nonzero-frequency sign, retaining every octant. -/
def nonzero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) (b : Bool) : ℂ :=
  if b then ActualMinusPhysicalSum.original χ T d S else ActualPlusPhysicalSum.original χ T d S

/-- Actual physical assembly for one sign, including every zero pattern. -/
def physical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (S : Finset NonoscillatoryDyadicAssembly.Index) (Z : Finset ZeroDyadicAssembly.Index)
    (b : Bool) : ℂ := nonzero χ T d S b+PhysicalSingleSignZero.original χ T d Z b

/-- The original finite harmonic outer sum for one sign. -/
def value {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) (D : ℕ)
    (S : ℕ → Finset NonoscillatoryDyadicAssembly.Index) (Z : ℕ → Finset ZeroDyadicAssembly.Index)
    (b : Bool) : ℂ :=
  ∑d∈Finset.Icc 1 D,if d.Coprime q then (2/(d:ℂ))*physical χ T d (S d) (Z d) b else 0

/-- Both Bool choices obey one uniform physical bound, without relying on cancellation between signs. -/
theorem exists_physical_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d : ℝ,1≤T → T≤q → 0<d →
      ∀S : Finset NonoscillatoryDyadicAssembly.Index,∀Z : Finset ZeroDyadicAssembly.Index,
      (∀v∈S,∀i,(2:ℝ)^(v i)≤(q:ℝ)^L) → (∀v∈Z,∀i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀v∈S,ActualAllRangeBound.admissible q T η v) →
      (∀v∈Z,ZeroAllRangeAssembly.admissible q T η v) → ∀b : Bool,
      ‖physical χ T d S Z b‖≤K*T^38*(q:ℝ)^ε := by
  obtain ⟨ηn,Qn,Kn,hηn,hηn1,hQn,hKn,hn⟩ := ActualAllRangeBound.exists_bound hA hprime hL hε
  obtain ⟨ηz,Qz,Kz,hηz,hηz1,hQz,hKz,hz⟩ := ZeroAllRangeAssembly.exists_sum_bound hL hε
  refine ⟨min ηn ηz,max Qn Qz,Kn+Kz,lt_min hηn hηz,
    (min_le_left _ _).trans hηn1,hQn.trans (le_max_left _ _),by positivity,?_⟩
  intro q _ hq2 hq hqQ χ hχ T d hT hTq hd S Z hS hZ hadmS hadmZ b
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hpn : (q:ℝ)^(min ηn ηz)≤(q:ℝ)^ηn := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_left _ _)
  have hpz : (q:ℝ)^(min ηn ηz)≤(q:ℝ)^ηz := Real.rpow_le_rpow_of_exponent_le hq1 (min_le_right _ _)
  have hn' : ‖nonzero χ T d S b‖≤Kn*T^38*(q:ℝ)^ε := by
    have h := hn q hq2 hq ((le_max_left _ _).trans hqQ) χ hχ T d hT hTq hd S hS (by
      intro v hv
      have hh := hadmS v hv
      exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left hpn (by positivity))⟩)
    cases b
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hz' : ‖PhysicalSingleSignZero.original χ T d Z b‖≤Kz*T^13*(q:ℝ)^ε := by
    apply (PhysicalSingleSignZero.norm_original_le χ (zero_lt_one.trans_le hT) hd Z b).trans
    apply hz q hq2 hq ((le_max_right _ _).trans hqQ) χ hχ T d hT hTq hd Z hZ
    intro v hv
    have hh := hadmZ v hv
    refine ⟨hh.1,hh.2.trans ?_⟩
    gcongr
  calc
    _ ≤ ‖nonzero χ T d S b‖+‖PhysicalSingleSignZero.original χ T d Z b‖ := norm_add_le _ _
    _ ≤ Kn*T^38*(q:ℝ)^ε+Kz*T^13*(q:ℝ)^ε := add_le_add hn' hz'
    _ ≤ Kn*T^38*(q:ℝ)^ε+Kz*T^38*(q:ℝ)^ε := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (show (13:ℕ)≤38 by norm_num)) hKz.le)
        (by positivity))
    _ = _ := by ring

/-- Each sign's complete finite physical outer sum has the fixed height exponent38. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    {L ε : ℝ} (hL : 0≤L) (hε : 0<ε) :
    ∃η Q₀ K : ℝ,0<η ∧ η≤1 ∧ 1≤Q₀ ∧ 0<K ∧
      ∀(q : ℕ) [NeZero q],2≤q → q.IsCubeFree' → Q₀≤q →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T : ℝ,1≤T → T≤q →
      ∀D : ℕ,(D:ℝ)≤(q:ℝ)^L →
      ∀S : ℕ → Finset NonoscillatoryDyadicAssembly.Index,∀Z : ℕ → Finset ZeroDyadicAssembly.Index,
      (∀d∈Finset.Icc 1 D,d.Coprime q → ∀v∈S d,∀i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀d∈Finset.Icc 1 D,d.Coprime q → ∀v∈Z d,∀i,(2:ℝ)^(v i)≤(q:ℝ)^L) →
      (∀d∈Finset.Icc 1 D,d.Coprime q → ∀v∈S d,ActualAllRangeBound.admissible q T η v) →
      (∀d∈Finset.Icc 1 D,d.Coprime q → ∀v∈Z d,ZeroAllRangeAssembly.admissible q T η v) →
      ∀b : Bool,‖value χ T D S Z b‖≤K*T^38*(q:ℝ)^ε := by
  obtain ⟨η,Q₀,K,hη,hη1,hQ₀,hK,hb⟩ := exists_physical_bound hA hprime hL (half_pos hε)
  refine ⟨η,Q₀,2*K*(1+L/(ε/2)),hη,hη1,hQ₀,by positivity,?_⟩
  intro q _ hq2 hq hqQ χ hχ T hT hTq D hD S Z hS hZ hadmS hadmZ b
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hqp : (0:ℝ)<q := zero_lt_one.trans_le hq1
  have hterm (d : ℕ) (hd : d∈Finset.Icc 1 D) :
      ‖if d.Coprime q then (2/(d:ℂ))*physical χ T d (S d) (Z d) b else 0‖≤
        2*(d:ℝ)⁻¹*(K*T^38*(q:ℝ)^(ε/2)) := by
    have hd0 : (0:ℝ)<d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    split_ifs with hc
    · rw [norm_mul,norm_div]
      have he : ‖(2:ℂ)‖/‖(d:ℂ)‖=2*(d:ℝ)⁻¹ := by simp [div_eq_mul_inv]
      rw [he]
      exact mul_le_mul_of_nonneg_left (hb q hq2 hq hqQ χ hχ T d hT hTq hd0
        (S d) (Z d) (hS d hd hc) (hZ d hd hc) (hadmS d hd hc) (hadmZ d hd hc) b) (by positivity)
    · simp only [norm_zero]
      positivity
  have hh := OuterHarmonicWeight.sum_inv_le hq1 hL (half_pos hε) D hD
  calc
    _ ≤ ∑d∈Finset.Icc 1 D,2*(d:ℝ)⁻¹*(K*T^38*(q:ℝ)^(ε/2)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = 2*(∑d∈Finset.Icc 1 D,(d:ℝ)⁻¹)*(K*T^38*(q:ℝ)^(ε/2)) := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
    _ ≤ 2*((1+L/(ε/2))*(q:ℝ)^(ε/2))*(K*T^38*(q:ℝ)^(ε/2)) := by gcongr
    _ = _ := by
      rw [show 2*((1+L/(ε/2))*(q:ℝ)^(ε/2))*(K*T^38*(q:ℝ)^(ε/2))=
        (2*K*(1+L/(ε/2)))*T^38*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) by ring,
        ← Real.rpow_add hqp,show ε/2+ε/2=ε by ring]

end DirichletWeylBound.TruncatedSingleSign
