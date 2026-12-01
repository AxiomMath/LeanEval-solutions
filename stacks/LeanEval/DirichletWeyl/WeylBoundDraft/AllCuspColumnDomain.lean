module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnDomain
open Complex Set Filter Topology
variable (q : ℕ) [NeZero q]

/-- The actual nonzero-denominator domain for every finite projected primitive row. -/
def regular (s : ℂ) : Prop := 0<s.re ∧ s≠1/2 ∧ s≠1 ∧
  ∀ ψ : DirichletCharacter ℂ q,BinaryPrimitiveContinuation.denominator q ψ s≠0

lemma isOpen_regular : IsOpen {s : ℂ | regular q s} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hp : ∀ᶠ w in 𝓝 s,0<w.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1
  have hh := eventually_ne_nhds hs.2.1
  have h1 := eventually_ne_nhds hs.2.2.1
  have hd : ∀ᶠ w in 𝓝 s,∀ ψ : DirichletCharacter ℂ q,
      BinaryPrimitiveContinuation.denominator q ψ w≠0 := by
    apply Filter.eventually_all.mpr
    intro ψ
    exact (BinaryPrimitiveContinuation.analyticAt_denominator q ψ hs.1 hs.2.1).continuousAt.eventually
      (eventually_ne_nhds (hs.2.2.2 ψ))
  filter_upwards [hp,hh,h1,hd] with w hwp hwh hw1 hwd
  exact ⟨hwp,hwh,hw1,hwd⟩

lemma regular_of_closed {s : ℂ} (hs : 1/2≤s.re) (hh : s≠1/2) (h1 : s≠1) : regular q s :=
  ⟨by linarith,hh,h1,fun ψ=>BinaryPrimitiveContinuation.denominator_ne_zero q ψ hs hh⟩

/-- The corrected original-character column uses the conjugate spectral point in the raw rows. -/
def domain : Set ℂ := {s | regular q (starRingEnd ℂ s)}

lemma isOpen_domain : IsOpen (domain q) :=
  (isOpen_regular q).preimage Complex.continuous_conj

lemma mem_domain {s : ℂ} (hs : 1/2≤s.re) (hh : s≠1/2) (h1 : s≠1) : s∈domain q := by
  apply regular_of_closed q (by simpa only [conj_re] using hs)
  · intro he
    apply hh
    have htwo : starRingEnd ℂ (2:ℂ)=2 := map_ofNat _ _
    simpa only [conj_conj,map_div₀,map_one,htwo] using congrArg (starRingEnd ℂ) he
  · intro he
    apply h1
    simpa using congrArg (starRingEnd ℂ) he

end DirichletWeylBound.AllCuspColumnDomain
