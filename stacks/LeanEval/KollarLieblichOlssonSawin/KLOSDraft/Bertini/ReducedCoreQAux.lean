module

public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary polynomial lemmas for `KLOS.nilpotent_quotient_annihilated_by_poly`

* `KLOS.dvd_of_forall_map_dvd`: divisibility by a monic polynomial can be tested after mapping
  along a jointly injective family of ring homomorphisms (division with remainder commutes with
  the maps).
* `KLOS.irreducible_X_pow_char_pow_sub_C`: in characteristic `p`, `X ^ p ^ e - a` is irreducible
  as soon as `a` is not a `p`-th power (also for `p = 2`, unlike the Kummer-theoretic lemmas of
  Mathlib).
-/

@[expose] public noncomputable section

namespace KLOS

open Polynomial

theorem dvd_of_forall_map_dvd {P : Type*} [CommRing P] {f a : P[X]} (hf : f.Monic)
    {K : Type*} {L : K → Type*} [∀ k, CommRing (L k)] (φ : ∀ k, P →+* L k)
    (hφ : ∀ x, (∀ k, φ k x = 0) → x = 0) (h : ∀ k, f.map (φ k) ∣ a.map (φ k)) : f ∣ a := by
  rw [← modByMonic_eq_zero_iff_dvd hf]
  ext n
  rw [coeff_zero]
  apply hφ
  intro k
  have h1 := (modByMonic_eq_zero_iff_dvd (hf.map (φ k))).2 (h k)
  rw [← map_modByMonic _ hf] at h1
  simpa [coeff_map] using congrArg (coeff · n) h1

theorem irreducible_X_pow_char_pow_sub_C {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] (e : ℕ) {a : K} (ha : a ∉ Set.range (frobenius K p)) :
    Irreducible (X ^ (p ^ e) - C a) := by
  classical
  have hpe : 0 < p ^ e := pow_pos hp.out.pos e
  have hf0 : X ^ (p ^ e) - C a ≠ 0 := X_pow_sub_C_ne_zero hpe a
  haveI : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨g, hgm, hgi, hgf⟩ := exists_monic_irreducible_factor (X ^ (p ^ e) - C a)
    (not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_pow_sub_C]; exact hpe))
  have hD : g.natSepDegree = 1 :=
    ((natSepDegree_X_pow_char_pow_sub_C p e a) ▸ natSepDegree_le_of_dvd g _ hgf hf0).antisymm
      (Nat.pos_of_ne_zero ((natSepDegree_ne_zero_iff _).2 hgi.natDegree_pos.ne'))
  obtain ⟨n, y, -, rfl⟩ :=
    hgm.eq_X_pow_char_pow_sub_C_of_natSepDegree_eq_one_of_irreducible p hgi hD
  have hle : p ^ n ≤ p ^ e := by
    simpa [natDegree_X_pow_sub_C] using natDegree_le_of_dvd hgf hf0
  have hne : n ≤ e := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle
  haveI := Fact.mk hgi
  have hr : (AdjoinRoot.root (X ^ p ^ n - C y)) ^ (p ^ n) =
      algebraMap K (AdjoinRoot (X ^ p ^ n - C y)) y := by
    have := AdjoinRoot.eval₂_root (X ^ p ^ n - C y)
    simpa [sub_eq_zero] using this
  have hra : (AdjoinRoot.root (X ^ p ^ n - C y)) ^ (p ^ e) =
      algebraMap K (AdjoinRoot (X ^ p ^ n - C y)) a := by
    have := AdjoinRoot.mk_eq_zero.2 hgf
    simpa [sub_eq_zero] using this
  have hay : a = y ^ (p ^ (e - n)) := by
    apply (algebraMap K (AdjoinRoot (X ^ p ^ n - C y))).injective
    rw [← hra, map_pow, ← hr, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hne]
  rcases Nat.eq_or_lt_of_le hne with h | h
  · subst h; rw [Nat.sub_self, pow_zero, pow_one] at hay; rw [hay]; exact hgi
  · exfalso
    apply ha
    refine ⟨y ^ (p ^ (e - n - 1)), ?_⟩
    rw [frobenius_def, ← pow_mul, hay, ← pow_succ]
    congr 2
    omega

end KLOS

end
