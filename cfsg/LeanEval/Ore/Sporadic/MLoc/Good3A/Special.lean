module

public import LeanEval.Ore.Sporadic.MLoc.CgenRows
public import LeanEval.Ore.Sporadic.MLoc.Good3A
public import LeanEval.Ore.Sporadic.MLoc.Good3A.Cover39
public import CFSG.Monster.Existence.Census.TwoClasses
public import LeanEval.Ore.Sporadic.MWord.Dih78.Facts

/-!
# Good3A: the special classes 39a and 78a

`comm_39`, `comm_78`: elements of order 39 (with a commuting involution) / 78 with no
`Hmat`-conjugate are commutators.  Reduced to two sorried sub-lemmas (see the tasks).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Open CFSG.Monster.Existence

namespace Good3ASpecial

/-- commutator set is conjugation invariant -/
theorem conjMemComm {g : Gmat} (c : Gmat) (h : g ∈ commutatorSet Gmat) :
    c * g * c⁻¹ ∈ commutatorSet Gmat := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨c * a * c⁻¹, c * b * c⁻¹, ?_⟩
  simp only [commutatorElement_def]; group

theorem orderOf_conj39 {g : Gmat} {n : ℕ} (c : Gmat) (h : orderOf g = n) :
    orderOf (c * g * c⁻¹) = n := by
  rw [← h]; symm
  exact SemiconjBy.orderOf_eq c (by simp [SemiconjBy, mul_assoc])

/-- The order-39 elements of `C(2A)` form one `C(2A)`-class (via `B`: Sylow-13, `C_B(13A) = 13 × S₄`;
see `MLoc/Good3A/Cover39`). -/
theorem cover39 : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 39 →
    ∀ y' ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y' = 39 →
    ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = y' :=
  CFSG.LeanEval.Ore.BM.cgen_cover39

/-- the 78a word model (`MWord/Dih78`): an element `g0` of order 78 with `g0 ^ 39 = tGmat`,
`g0 ^ 40` (order 39) a commutator (inverted by a word involution), and the dihedral-glue statement
(`MWord.DihGlue.dih_single_cover`, `q = 39`) for it. -/
theorem dih78_data : ∃ g0 : Gmat, orderOf g0 = 78 ∧ g0 ^ 39 = tGmat ∧
    g0 ^ 40 ∈ commutatorSet Gmat ∧
    ((∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 39 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = g0 ^ 40) →
      ∀ h : Gmat, orderOf h = 78 → IsConj (h ^ 39) tGmat → h ∈ commutatorSet Gmat) := by
  refine ⟨CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.g78, CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.g78_order, CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.g78_pow39,
    CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.g78_pow40_comm, fun hcov h hh hc => ?_⟩
  exact CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78.dih78_cover hcov h hh hc

theorem order39_pow40 {g0 : Gmat} (h : orderOf g0 = 78) : orderOf (g0 ^ 40) = 39 := by
  rw [orderOf_pow' _ (by norm_num), h]; norm_num

theorem g40_mem_cent {g0 : Gmat} (h39 : g0 ^ 39 = tGmat) :
    g0 ^ 40 ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := by
  rw [Subgroup.mem_centralizer_iff]
  intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
  rw [← h39]; exact ((Commute.pow_pow_self g0 40 39).eq).symm

end Good3ASpecial

open Good3ASpecial in
theorem comm_39 : ∀ g : Gmat, orderOf g = 39 → ¬ NoInvol g → (∀ c, c * g * c⁻¹ ∉ HmatG) →
    g ∈ commutatorSet Gmat := by
  intro g hg hni hn
  obtain ⟨g0, h78, h39, hcomm, -⟩ := dih78_data
  simp only [NoInvol, not_forall, not_not] at hni
  obtain ⟨w, hw, hwg⟩ := hni
  rcases Census.generated_group_two_involution_classes _ hw with h | h
  · exfalso
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    apply hn c⁻¹
    apply cent_xGmat_le_HmatG'
    rw [Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    have e : xGmat = c⁻¹ * w * c := by rw [← hc]; group
    rw [e]
    calc c⁻¹ * w * c * (c⁻¹ * g * c) = c⁻¹ * (w * g) * c := by group
      _ = c⁻¹ * (g * w) * c := by rw [hwg]
      _ = c⁻¹ * g * c * (c⁻¹ * w * c) := by group
  · obtain ⟨c, hc⟩ := isConj_iff.1 h.symm
    -- hc : c * w * c⁻¹ = tGmat
    have hmem : c * g * c⁻¹ ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
      rw [← hc]
      calc c * w * c⁻¹ * (c * g * c⁻¹) = c * (w * g) * c⁻¹ := by group
        _ = c * (g * w) * c⁻¹ := by rw [hwg]
        _ = c * g * c⁻¹ * (c * w * c⁻¹) := by group
    have ho : orderOf (c * g * c⁻¹) = 39 := by exact (orderOf_conj39 c hg)
    obtain ⟨x, hx, hxy⟩ := cover39 _ hmem ho _ (g40_mem_cent h39) (order39_pow40 h78)
    have h1 : (x * c) * g * (x * c)⁻¹ ∈ commutatorSet Gmat := by
      have : (x * c) * g * (x * c)⁻¹ = g0 ^ 40 := by rw [← hxy]; group
      rw [this]; exact hcomm
    have := conjMemComm (x * c)⁻¹ h1
    simpa [mul_assoc] using this

open Good3ASpecial in
theorem comm_78 : ∀ g : Gmat, orderOf g = 78 → (∀ c, c * g * c⁻¹ ∉ HmatG) →
    g ∈ commutatorSet Gmat := by
  intro g hg hn
  obtain ⟨g0, h78, h39, -, hdih⟩ := dih78_data
  have hc : IsConj (g ^ 39) tGmat := pow_isConj_tGmat (q := 39) (by norm_num) (by simpa using hg) hn
  obtain ⟨c, hc'⟩ := isConj_iff.1 hc
  have hmem : c * g * c⁻¹ ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    rw [← hc']
    calc c * g ^ 39 * c⁻¹ * (c * g * c⁻¹) = c * (g ^ 39 * g) * c⁻¹ := by group
      _ = c * (g * g ^ 39) * c⁻¹ := by rw [← pow_succ, ← pow_succ']
      _ = c * g * c⁻¹ * (c * g ^ 39 * c⁻¹) := by group
  have ho : orderOf (c * g * c⁻¹) = 78 := by exact (orderOf_conj39 c hg)
  have hcov : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 39 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = g0 ^ 40 :=
    fun y hy hoy => cover39 y hy hoy _ (g40_mem_cent h39) (order39_pow40 h78)
  have := hdih hcov (c * g * c⁻¹) ho (by
    rw [conj_pow, hc'])
  have := conjMemComm c⁻¹ this
  simpa [mul_assoc] using this

end CFSG.LeanEval.Ore.M
