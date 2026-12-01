module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspSchwartzExtension
open Classical Complex MeasureTheory Filter Topology CompactSmoothL2Tests AllCuspLogPackets
open AllCuspCompactSynthesis AllCuspWeightedCompactGram AllCuspSchwartzSynthesis SchwartzCompactCutoff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma tests_add (g h : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    tests χ (g+h) n=tests χ g n+tests χ h n := by
  funext i
  apply Subtype.ext
  funext t
  change cut n t*(g i t+h i t)=cut n t*g i t+cut n t*h i t
  ring

lemma tests_smul (c : ℂ) (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    tests χ (c•g) n=c•tests χ g n := by
  funext i
  apply Subtype.ext
  funext t
  change cut n t*(c*g i t)=c*(cut n t*g i t)
  ring

lemma approximant_add (g h : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    approximant χ (g+h) n=approximant χ g n+approximant χ h n := by
  simp only [approximant,tests_add,map_add]

lemma approximant_smul (c : ℂ) (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    approximant χ (c•g) n=c•approximant χ g n := by
  simp only [approximant,tests_smul,map_smul]

lemma wave_add (hχ : χ^2≠1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ) :
    wave χ (g+h)=wave χ g+wave χ h := by
  apply tendsto_nhds_unique (tendsto_wave χ hχ (g+h))
  change Tendsto (fun n=>approximant χ (g+h) n) atTop _
  simpa only [approximant_add] using (tendsto_wave χ hχ g).add (tendsto_wave χ hχ h)

lemma wave_smul (hχ : χ^2≠1) (c : ℂ) (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    wave χ (c•g)=c•wave χ g := by
  apply tendsto_nhds_unique (tendsto_wave χ hχ (c•g))
  change Tendsto (fun n=>approximant χ (c•g) n) atTop _
  simpa only [approximant_smul] using (tendsto_wave χ hχ g).const_smul c

/-- Complex linearity of the genuine Schwartz extension in the original Hilbert space. -/
def linear (hχ : χ^2≠1) : (SingularCusp χ→SchwartzMap ℝ ℂ)→ₗ[ℂ] CompactQuotientL2.DomainL2 q where
  toFun := wave χ
  map_add' := wave_add χ hχ
  map_smul' := wave_smul χ hχ

lemma eventually_compact_test (g : space) :
    ∀ᶠ n : ℕ in atTop, (approx (schwartz g) n).val=schwartz g := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max |lower g| |upper g|)
  filter_upwards [eventually_ge_atTop N] with n hn
  ext t
  change cut n t*g.val t=g.val t
  by_cases ht : g.val t=0
  · rw [ht,mul_zero]
  have hb := support_bounds g ht
  have hab : |t|≤max |lower g| |upper g| := by
    rw [abs_le]
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hb.1)
    · exact hb.2.trans ((le_abs_self _).trans (le_max_right _ _))
  have htn : |t|≤(n:ℝ)+1 := hab.trans (hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hn))
  have hc : cut n t=1 := by
    apply ShortSmallCutoff.one
    rw [abs_mul,abs_of_pos (scale_pos n),scale]
    exact (inv_mul_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr (by simpa only [mul_one] using htn)
  rw [hc,one_mul]

lemma eventually_tests (g : SingularCusp χ→space) :
    ∀ᶠ n : ℕ in atTop, tests χ (fun i=>schwartz (g i)) n=g := by
  have he := (Filter.eventually_all.mpr (fun i=>eventually_compact_test (g i)))
  filter_upwards [he] with n hn
  funext i
  apply Subtype.ext
  funext t
  exact congrArg (fun f : SchwartzMap ℝ ℂ=>f t) (hn i)

/-- The Schwartz limit agrees exactly with the original compact Poincare synthesis. -/
lemma wave_eq_synthesis (hχ : χ^2≠1) (g : SingularCusp χ→space) :
    wave χ (fun i=>schwartz (g i))=synthesis χ g := by
  apply tendsto_nhds_unique (tendsto_wave χ hχ (fun i=>schwartz (g i)))
  apply (tendsto_const_nhds (x:=synthesis χ g)).congr'
  filter_upwards [eventually_tests χ g] with n hn
  simp only [approximant,hn]

end DirichletWeylBound.AllCuspSchwartzExtension
