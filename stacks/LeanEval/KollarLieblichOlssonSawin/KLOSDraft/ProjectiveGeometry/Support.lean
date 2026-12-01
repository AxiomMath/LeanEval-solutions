module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Coords

set_option maxSynthPendingDepth 3

/-!
# The formula `f [Σ xᵢ eᵢ] = [Σ φ(xᵢ) e'ᵢ]`, by induction on the support
-/

@[expose] public noncomputable section

universe u v u' v'

namespace KLOS

open Projectivization

variable {K : Type u} {L : Type u'} {V : Type v} {W : Type v'} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  {f : Projectivization K V ≃ Projectivization L W}

lemma li3_blocks {ι : Type*} [DecidableEq ι] {e : ι → V} (h : LinearIndependent K e) {x : ι → K}
    {a b : ι} (hab : a ≠ b) {S : Finset ι} (haS : a ∉ S) (hbS : b ∉ S) (hne : S.Nonempty)
    (hxa : x a ≠ 0) (hxb : x b ≠ 0) (hxS : ∀ i ∈ S, x i ≠ 0) :
    LI3 K (x a • e a) (x b • e b) (∑ i ∈ S, x i • e i) := by
  intro s t r hstr
  rw [linearIndependent_iff'] at h
  have hsum : ∑ i ∈ insert a (insert b S), (if i = a then s * x a else if i = b then t * x b
      else r * x i) • e i = s • (x a • e a) + t • (x b • e b) + r • ∑ i ∈ S, x i • e i := by
    rw [Finset.sum_insert (by simp [hab, haS]), Finset.sum_insert hbS]
    simp only [if_true, if_neg hab.symm, hab, if_false]
    rw [Finset.smul_sum]
    have : ∑ i ∈ S, (if i = a then s * x a else if i = b then t * x b else r * x i) • e i
        = ∑ i ∈ S, r • x i • e i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := fun h' => haS (h' ▸ hi)
      have hib : i ≠ b := fun h' => hbS (h' ▸ hi)
      simp [hia, hib, mul_smul]
    rw [this]
    simp only [mul_smul]
    abel
  have h0 := h _ _ (by rw [hsum]; exact hstr)
  have ha := h0 a (by simp)
  have hb := h0 b (by simp)
  obtain ⟨i, hi⟩ := hne
  have hc := h0 i (by simp [hi])
  have hia : i ≠ a := fun h' => haS (h' ▸ hi)
  have hib : i ≠ b := fun h' => hbS (h' ▸ hi)
  simp only [if_true, hab.symm, if_false, hia, hib] at ha hb hc
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.1 ha).resolve_right hxa
  · exact (mul_eq_zero.1 hb).resolve_right hxb
  · exact (mul_eq_zero.1 hc).resolve_right (hxS i hi)

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

end

variable {ι : Type*} [DecidableEq ι] {e : ι → V} {e' : ι → W}

lemma corr_single {f : Projectivization K V → Projectivization L W}
    (h1 : ∀ i, Corr f (e i) (e' i)) (φ : K →+* L)
    {i : ι} {y : K} (hy : y ≠ 0) : Corr f (y • e i) (φ y • e' i) :=
  ((h1 i).smul_left hy).smul_right ((map_ne_zero φ).2 hy)

lemma corr_pair {f : Projectivization K V → Projectivization L W} (φ : K →+* L)
    (hφ : ∀ i j, i ≠ j → ∀ a : K, Corr f (a • e i + e j) (φ a • e' i + e' j))
    {i j : ι} (hij : i ≠ j) {x y : K} (hy : y ≠ 0) :
    Corr f (x • e i + y • e j) (φ x • e' i + φ y • e' j) := by
  have h' := ((hφ i j hij (x / y)).smul_left hy).smul_right ((map_ne_zero φ).2 hy)
  have e1 : y • ((x / y) • e i + e j) = x • e i + y • e j := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hy]
  have e2 : φ y • (φ (x / y) • e' i + e' j) = φ x • e' i + φ y • e' j := by
    rw [smul_add, smul_smul, ← map_mul, mul_div_cancel₀ _ hy]
  rwa [e1, e2] at h'

section
variable (hf : ∀ p q r, ProjCollinear p q r ↔ ProjCollinear (f p) (f q) (f r))
include hf

variable (h : LinearIndependent K e) (h1 : ∀ i, Corr f (e i) (e' i)) (φ : K →+* L)
  (hφ : ∀ i j, i ≠ j → ∀ a : K, Corr f (a • e i + e j) (φ a • e' i + e' j))
include h h1 hφ

theorem corr_sum (x : ι → K) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → S.Nonempty → (∀ i ∈ S, x i ≠ 0) →
      Corr f (∑ i ∈ S, x i • e i) (∑ i ∈ S, φ (x i) • e' i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hne hx
    obtain ⟨c0, hc0⟩ := hne
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · have hn1 : 1 ≤ n := hn ▸ Finset.card_pos.2 ⟨c0, hc0⟩
      interval_cases n
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hn
        simpa using corr_single h1 φ (hx i (by simp))
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hn
        simpa [Finset.sum_pair hij] using
          corr_pair φ hφ hij (hx j (by simp))
    · -- pick two distinct points of the support
      have hcard : 2 ≤ (S.erase c0).card := by
        rw [Finset.card_erase_of_mem hc0]; omega
      obtain ⟨b, hb⟩ : (S.erase c0).Nonempty := Finset.card_pos.1 (by omega)
      set a := c0 with ha
      have hba : b ≠ a := (Finset.mem_erase.1 hb).1
      have hbS : b ∈ S := (Finset.mem_erase.1 hb).2
      set S2 := (S.erase a).erase b with hS2
      have hS2card : S2.card = n - 2 := by
        rw [hS2, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hc0, hn]; omega
      have hS2ne : S2.Nonempty := Finset.card_pos.1 (by omega)
      have haS2 : a ∉ S2 := by simp [hS2]
      have hbS2 : b ∉ S2 := by simp [hS2]
      have hS2S : ∀ i ∈ S2, i ∈ S := fun i hi =>
        (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).2
      -- decomposition of sums
      have hsplit : ∀ F : ι → V, ∑ i ∈ S, F i = F a + F b + ∑ i ∈ S2, F i := by
        intro F
        rw [← Finset.add_sum_erase S F hc0, ← Finset.add_sum_erase (S.erase a) F hb, add_assoc]
      have hsplit' : ∀ F : ι → W, ∑ i ∈ S, F i = F a + F b + ∑ i ∈ S2, F i := by
        intro F
        rw [← Finset.add_sum_erase S F hc0, ← Finset.add_sum_erase (S.erase a) F hb, add_assoc]
      have hsplitb : ∀ F : ι → V, ∑ i ∈ S.erase b, F i = F a + ∑ i ∈ S2, F i := by
        intro F
        have : a ∈ S.erase b := by simp [Ne.symm hba, hc0]
        rw [← Finset.add_sum_erase (S.erase b) F this, Finset.erase_right_comm]
      have hsplitb' : ∀ F : ι → W, ∑ i ∈ S.erase b, F i = F a + ∑ i ∈ S2, F i := by
        intro F
        have : a ∈ S.erase b := by simp [Ne.symm hba, hc0]
        rw [← Finset.add_sum_erase (S.erase b) F this, Finset.erase_right_comm]
      have hxa : x a ≠ 0 := hx a hc0
      have hxb : x b ≠ 0 := hx b hbS
      have hxS2 : ∀ i ∈ S2, x i ≠ 0 := fun i hi => hx i (hS2S i hi)
      have hA := corr_single (i := a) h1 φ hxa
      have hB := corr_single (i := b) h1 φ hxb
      have hR := ih (n - 2) (by omega) S2 hS2card hS2ne hxS2
      have hAR := ih (n - 1) (by omega) (S.erase b) (by rw [Finset.card_erase_of_mem hbS, hn])
        ⟨a, by simp [Ne.symm hba, hc0]⟩ (fun i hi => hx i (Finset.mem_of_mem_erase hi))
      rw [hsplitb (fun i => x i • e i), hsplitb' (fun i => φ (x i) • e' i)] at hAR
      beta_reduce at hAR
      have hAB := corr_pair (x := x a) φ hφ hba.symm hxb
      have li := li3_blocks h hba.symm haS2 hbS2 hS2ne hxa hxb hxS2
      have li' := hA.li3 hf hB hR li
      rw [hsplit (fun i => x i • e i), hsplit' (fun i => φ (x i) • e' i)]
      beta_reduce
      refine Corr.engine hf (p1 := x a • e a + x b • e b) (p2 := ∑ i ∈ S2, x i • e i)
        (p3 := x a • e a + ∑ i ∈ S2, x i • e i) (p4 := x b • e b)
        (q1 := φ (x a) • e' a + φ (x b) • e' b) (q2 := ∑ i ∈ S2, φ (x i) • e' i)
        (q3 := φ (x a) • e' a + ∑ i ∈ S2, φ (x i) • e' i) (q4 := φ (x b) • e' b)
        hAB hR hAR hB
        (li.li2_of 1 1 0 0 0 1 (by module) (by module) (by norm_num))
        (li.li2_of 1 0 1 0 1 0 (by module) (by module) (by norm_num))
        (li.ne_of 1 1 1 (by module) (by norm_num))
        (li'.ne_of 1 1 1 (by module) (by norm_num))
        (a := 1) (b := 1) (c := 1) (d := 1) (by module) (by module)
        (a' := 1) (b' := 1) (c' := 1) (d' := 1) (by module) (by module)
        (Or.inl (li.li3_of 1 1 0 0 0 1 1 0 1 (by module) (by module) (by module) (by norm_num)))
end

end KLOS

end
