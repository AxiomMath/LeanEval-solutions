module

public import CFSG.Adapters.TauCetiExceptional.BigCellOp
public import CFSG.LieType.Chevalley.SimpleBruhatMultiplication
public import CFSG.LieType.Chevalley.BruhatDecomposition
public import CFSG.LieType.Chevalley.LongestElement
public import CFSG.LieType.Chevalley.WeylNormalizerQuotient
public import CFSG.LieType.Chevalley.ToralCentralizerQuotient

/-!
# `R(w0) * R(w0) ⊇ R(w)` for every Weyl element (Bruhat cells `R(w) = B n_w B`)

Pure Hecke-style bookkeeping from the simple-reflection multiplication rules
`R(s)R(w) = R(sw)` (length up) and `R(s)R(w) = R(sw) ∪ R(w)` (length down).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
open scoped Pointwise

variable {τ : Tag} {K : Type} [Field K]

theorem R_one_mul (z : WeylGroup τ) :
    bruhatCell τ K 1 * bruhatCell τ K z ⊆ bruhatCell τ K z := by
  rintro _ ⟨a, ha, x, hx, rfl⟩
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_bruhatCell.1 ha
  obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_bruhatCell.1 hx
  refine mem_bruhatCell.2 ⟨b1 * canonicalRep (coxeterSystem τ) K 1 * b2 * c1, ?_, c2, hc2, by group⟩
  rw [canonicalRep_one]
  simpa using mul_mem (mul_mem hb1 hb2) hc1

theorem R_sub_mul_R (i : Fin τ.rank) (v : WeylGroup τ) :
    bruhatCell τ K (simple τ i * v) ⊆ bruhatCell τ K (simple τ i) * bruhatCell τ K v := by
  rcases length_simple_mul_cases v i with h | h
  · rw [bruhatCell_simple_mul_of_length_eq_add_one h]
  · rw [bruhatCell_simple_mul_of_length_eq_sub_one (by omega)]
    exact Set.subset_union_left

theorem R_self_sub_mul_R {i : Fin τ.rank} {v : WeylGroup τ}
    (h : (coxeterSystem τ).length (simple τ i * v) + 1 = (coxeterSystem τ).length v) :
    bruhatCell τ K v ⊆ bruhatCell τ K (simple τ i) * bruhatCell τ K v := by
  rw [bruhatCell_simple_mul_of_length_eq_sub_one (by omega)]
  exact Set.subset_union_right


theorem longest_facts (τ : Tag) :
    (∀ u : WeylGroup τ, (coxeterSystem τ).length u ≤ (coxeterSystem τ).length (longest τ)) ∧
    longest τ * longest τ = 1 ∧
    ∀ w : WeylGroup τ, (coxeterSystem τ).length w + (coxeterSystem τ).length (w * longest τ) =
      (coxeterSystem τ).length (longest τ) := by
  obtain ⟨w₀, hmax, huniq, -, hsq, hlen, hmul⟩ := weyl_longest_element τ
  have hc : longest τ = w₀ := huniq _ (Finite.exists_max (coxeterSystem τ).length).choose_spec
  rw [hc]
  refine ⟨hmax, by rw [← pow_two]; exact hsq, fun w => ?_⟩
  have := hmax w
  rw [hmul w, hlen] at *
  omega

theorem length_simple_mul_longest (i : Fin τ.rank) :
    (coxeterSystem τ).length (simple τ i * longest τ) + 1 = (coxeterSystem τ).length (longest τ) := by
  obtain ⟨hmax, -, -⟩ := longest_facts τ
  rcases length_simple_mul_cases (longest τ) i with h | h
  · have := hmax (simple τ i * longest τ); omega
  · exact h

theorem exists_simple_mul_length {y : WeylGroup τ} (hy : y ≠ 1) :
    ∃ i, (coxeterSystem τ).length (simple τ i * y) + 1 = (coxeterSystem τ).length y := by
  obtain ⟨i, hi⟩ := exists_length_simple_mul_eq_sub_one hy
  refine ⟨i, ?_⟩
  have : (coxeterSystem τ).length y ≠ 0 := fun h0 =>
    hy ((coxeterSystem τ).length_eq_zero_iff.1 h0)
  omega

theorem simple_mul_simple_mul (i : Fin τ.rank) (y : WeylGroup τ) :
    simple τ i * (simple τ i * y) = y := by
  rw [← mul_assoc, simple_mul_simple_self, one_mul]

/-- `R w₀ ⊆ R y * R w₀`. -/
theorem R_longest_sub_mul : ∀ (n : ℕ) (y : WeylGroup τ), (coxeterSystem τ).length y = n →
    bruhatCell τ K (longest τ) ⊆ bruhatCell τ K y * bruhatCell τ K (longest τ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy
  by_cases h1 : y = 1
  · subst h1
    intro x hx
    exact Set.mem_mul.2 ⟨1, one_mem_bruhatCell_one, x, hx, one_mul x⟩
  · obtain ⟨i, hi⟩ := exists_simple_mul_length (τ := τ) h1
    set y' := simple τ i * y with hy'
    have hyy : y = simple τ i * y' := (simple_mul_simple_mul i y).symm
    have hadd : (coxeterSystem τ).length (simple τ i * y') = (coxeterSystem τ).length y' + 1 := by
      rw [← hyy]; omega
    have IH := ih _ (by omega) y' rfl
    intro x hx
    have hx2 : x ∈ bruhatCell τ K (simple τ i) * bruhatCell τ K (longest τ) :=
      R_self_sub_mul_R (length_simple_mul_longest i) hx
    obtain ⟨a, ha, x', hx', rfl⟩ := hx2
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (IH hx')
    refine Set.mem_mul.2 ⟨a * c, ?_, d, hd, by group⟩
    rw [hyy, ← bruhatCell_simple_mul_of_length_eq_add_one hadd]
    exact Set.mul_mem_mul ha hc

/-- `R (y * w₀) ⊆ R y * R w₀`. -/
theorem R_mul_longest_sub : ∀ (n : ℕ) (y : WeylGroup τ), (coxeterSystem τ).length y = n →
    bruhatCell τ K (y * longest τ) ⊆ bruhatCell τ K y * bruhatCell τ K (longest τ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy
  by_cases h1 : y = 1
  · subst h1
    intro x hx
    rw [one_mul] at hx
    exact Set.mem_mul.2 ⟨1, one_mem_bruhatCell_one, x, hx, one_mul x⟩
  · obtain ⟨i, hi⟩ := exists_simple_mul_length (τ := τ) h1
    set y' := simple τ i * y with hy'
    have hyy : y = simple τ i * y' := (simple_mul_simple_mul i y).symm
    have hadd : (coxeterSystem τ).length (simple τ i * y') = (coxeterSystem τ).length y' + 1 := by
      rw [← hyy]; omega
    have IH := ih _ (by omega) y' rfl
    intro x hx
    rw [hyy, mul_assoc] at hx
    obtain ⟨a, ha, x', hx', rfl⟩ := Set.mem_mul.1 (R_sub_mul_R i (y' * longest τ) hx)
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 (IH hx')
    refine Set.mem_mul.2 ⟨a * c, ?_, d, hd, by group⟩
    rw [hyy, ← bruhatCell_simple_mul_of_length_eq_add_one hadd]
    exact Set.mul_mem_mul ha hc


/-- additive product of cells. -/
theorem R_mul_sub_of_add : ∀ (n : ℕ) (z z' : WeylGroup τ), (coxeterSystem τ).length z = n →
    (coxeterSystem τ).length (z * z') = (coxeterSystem τ).length z + (coxeterSystem τ).length z' →
    bruhatCell τ K z * bruhatCell τ K z' ⊆ bruhatCell τ K (z * z') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z z' hz hl
  by_cases h1 : z = 1
  · subst h1
    rw [one_mul]
    exact R_one_mul z'
  · obtain ⟨i, hi⟩ := exists_simple_mul_length (τ := τ) h1
    set z₀ := simple τ i * z with hz₀
    have hzz : z = simple τ i * z₀ := (simple_mul_simple_mul i z).symm
    have hadd : (coxeterSystem τ).length (simple τ i * z₀) = (coxeterSystem τ).length z₀ + 1 := by
      rw [← hzz]; omega
    have hle := (coxeterSystem τ).length_mul_le z₀ z'
    have hcases := length_simple_mul_cases (z₀ * z') i
    have hzz' : z * z' = simple τ i * (z₀ * z') := by rw [hzz, mul_assoc]
    have hl0 := hl
    have hlen' : (coxeterSystem τ).length (simple τ i * (z₀ * z')) = (coxeterSystem τ).length z + (coxeterSystem τ).length z' := by
      rw [← hzz']; exact hl0
    have hlz : (coxeterSystem τ).length z = (coxeterSystem τ).length z₀ + 1 := by
      have := hadd; rwa [← hzz] at this
    have hl₀ : (coxeterSystem τ).length (z₀ * z') = (coxeterSystem τ).length z₀ + (coxeterSystem τ).length z' := by
      omega
    have IH := ih _ (by omega) z₀ z' rfl hl₀
    have hadd2 : (coxeterSystem τ).length (simple τ i * (z₀ * z')) = (coxeterSystem τ).length (z₀ * z') + 1 := by
      omega
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [hzz, ← bruhatCell_simple_mul_of_length_eq_add_one hadd] at ha
    obtain ⟨a1, ha1, a2, ha2, rfl⟩ := ha
    have h2 : a2 * b ∈ bruhatCell τ K (z₀ * z') := IH (Set.mul_mem_mul ha2 hb)
    rw [hzz', ← bruhatCell_simple_mul_of_length_eq_add_one hadd2]
    have := Set.mul_mem_mul ha1 h2
    simpa [mul_assoc] using this

theorem R_mul_longest_sub_longest_mul (z : WeylGroup τ) :
    bruhatCell τ K z * bruhatCell τ K (longest τ) ⊆
      bruhatCell τ K (longest τ) * bruhatCell τ K (longest τ) := by
  obtain ⟨hmax, hsq, hlen⟩ := longest_facts τ
  set z' := z⁻¹ * longest τ with hz'
  have hzz : z * z' = longest τ := by rw [hz']; group
  have hl : (coxeterSystem τ).length (z * z') = (coxeterSystem τ).length z + (coxeterSystem τ).length z' := by
    have := hlen z⁻¹
    rw [(coxeterSystem τ).length_inv, ← hz'] at this
    rw [hzz]; omega
  have h1 := R_mul_sub_of_add (K := K) _ z z' rfl hl
  rw [hzz] at h1
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have hb' := R_longest_sub_mul (K := K) _ z' rfl hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.1 hb'
  have : a * c ∈ bruhatCell τ K (longest τ) := h1 (Set.mul_mem_mul ha hc)
  simpa [mul_assoc] using Set.mul_mem_mul this hd

/-- Every Bruhat cell lies in `R w₀ * R w₀`. -/
theorem R_sub_longest_mul_longest (x : WeylGroup τ) :
    bruhatCell τ K x ⊆ bruhatCell τ K (longest τ) * bruhatCell τ K (longest τ) := by
  obtain ⟨hmax, hsq, hlen⟩ := longest_facts τ
  have hx : x = (x * longest τ) * longest τ := by rw [mul_assoc, hsq, mul_one]
  intro g hg
  have h1 := R_mul_longest_sub (K := K) _ (x * longest τ) rfl (hx ▸ hg)
  exact R_mul_longest_sub_longest_mul _ h1

end CFSG.LeanEval.Ore.Chev
