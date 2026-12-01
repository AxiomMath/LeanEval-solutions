module

public import LeanEval.NikolovSegal.Inputs.MS.ONS.Normalizer

/-!
# O'Nan–Scott-lite: product type (Cartesian decompositions)
-/

@[expose] public section

namespace NikolovSegal.MS.ONS

open Equiv Pointwise

/-- The image of a fibre under `g` is a fibre, if `g` respects the equivalence relations. -/
private lemma smul_fibre_mem {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k)) (g : Perm (Fin n))
    (π : Perm (Fin d))
    (h : ∀ ω ω' : Fin n, ∀ i, (e ω i = e ω' i ↔ e (g ω) (π i) = e (g ω') (π i)))
    (i : Fin d) (a : Fin k) :
    g • (e ⁻¹' {f | f i = a}) ∈ Set.range fun a : Fin k => e ⁻¹' {f | f (π i) = a} := by
  set ω0 : Fin n := e.symm (fun _ => a)
  refine ⟨e (g ω0) (π i), ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_smul_set_iff_inv_smul_mem,
    Equiv.Perm.smul_def]
  have := h (g⁻¹ x) ω0 i
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
  have h0 : e ω0 i = a := by simp [ω0]
  rw [← h0, ← this]

private lemma smul_range_fibre {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k)) (g : Perm (Fin n))
    (π : Perm (Fin d))
    (h : ∀ ω ω' : Fin n, ∀ i, (e ω i = e ω' i ↔ e (g ω) (π i) = e (g ω') (π i))) (i : Fin d) :
    g • (Set.range fun a : Fin k => e ⁻¹' {f | f i = a}) =
      Set.range fun a : Fin k => e ⁻¹' {f | f (π i) = a} := by
  have hinv : ∀ ω ω' : Fin n, ∀ i, (e ω i = e ω' i ↔
      e (g⁻¹ ω) (π⁻¹ i) = e (g⁻¹ ω') (π⁻¹ i)) := by
    intro ω ω' j
    have := h (g⁻¹ ω) (g⁻¹ ω') (π⁻¹ j)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
    exact this.symm
  rw [Set.smul_set_range]
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact smul_fibre_mem e g π h i a
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := smul_fibre_mem e g⁻¹ π⁻¹ hinv (π i) b
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at ha
    refine ⟨a, ?_⟩
    simp only
    rw [ha]
    exact smul_inv_smul g _

private lemma smul_cartFamily_le {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k)) (g : Perm (Fin n))
    (π : Perm (Fin d))
    (h : ∀ ω ω' : Fin n, ∀ i, (e ω i = e ω' i ↔ e (g ω) (π i) = e (g ω') (π i))) :
    g • cartFamily e ⊆ cartFamily e := by
  rintro _ ⟨P, ⟨i, rfl⟩, rfl⟩
  exact ⟨π i, (smul_range_fibre e g π h i).symm⟩

/-- A permutation that maps coordinate fibres to coordinate fibres (along a permutation `π` of
the coordinates) stabilises the Cartesian decomposition. -/
theorem mem_cartStab_of {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k)) (g : Perm (Fin n))
    (π : Perm (Fin d))
    (h : ∀ ω ω' : Fin n, ∀ i, (e ω i = e ω' i ↔ e (g ω) (π i) = e (g ω') (π i))) :
    g ∈ cartStab e := by
  have hinv : ∀ ω ω' : Fin n, ∀ i, (e ω i = e ω' i ↔
      e (g⁻¹ ω) (π⁻¹ i) = e (g⁻¹ ω') (π⁻¹ i)) := by
    intro ω ω' j
    have := h (g⁻¹ ω) (g⁻¹ ω') (π⁻¹ j)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
    exact this.symm
  have h1 := smul_cartFamily_le e g π h
  have h2 := smul_cartFamily_le e g⁻¹ π⁻¹ hinv
  show g • cartFamily e = cartFamily e
  apply Set.Subset.antisymm h1
  intro x hx
  exact ⟨g⁻¹ • x, h2 (Set.smul_mem_smul_set hx), by simp⟩

private lemma smul_fibre_conj {n d k : ℕ} (e e' : Fin n ≃ (Fin d → Fin k)) (i : Fin d)
    (a : Fin k) :
    (e.trans e'.symm) • (e ⁻¹' {f | f i = a}) = e' ⁻¹' {f | f i = a} := by
  ext x
  simp [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def]

/-- **P2.**  Cartesian decompositions with the same `(d, k)` are conjugate:
`cartStab e' = g · cartStab e · g⁻¹` for `g = e.trans e'.symm` (a permutation of `Fin n`). -/
theorem cartStab_conj {n d k : ℕ} (e e' : Fin n ≃ (Fin d → Fin k)) :
    (cartStab e).map (MulAut.conj (e.trans e'.symm)).toMonoidHom = cartStab e' := by
  have : (e.trans e'.symm) • cartFamily e = cartFamily e' := by
    simp only [cartFamily, Set.smul_set_range, smul_fibre_conj]
  unfold cartStab
  rw [← this, MulAction.stabilizer_smul_eq_stabilizer_map_conj]

/-- The action of `cartStab e` on the (finite) set of coordinate partitions. -/
private def cartAct {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k)) (G : Subgroup (Perm (Fin n)))
    (hG : G ≤ cartStab e) : G →* Perm (cartFamily e) where
  toFun g := Equiv.Perm.subtypePerm (MulAction.toPerm (g : Perm (Fin n))) (by
    intro P
    have this : (g : Perm (Fin n)) • cartFamily e = cartFamily e := hG g.2
    have key : (g : Perm (Fin n)) • P ∈ (g : Perm (Fin n)) • cartFamily e ↔ P ∈ cartFamily e :=
      Set.smul_mem_smul_set_iff
    rw [this] at key
    exact key)
  map_one' := Equiv.ext fun P => Subtype.ext (by simp)
  map_mul' g h := Equiv.ext fun P =>
      Subtype.ext (mul_smul (g : Perm (Fin n)) (h : Perm (Fin n)) (P : Set (Set (Fin n))))

private lemma cartAct_coe {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k))
    (G : Subgroup (Perm (Fin n))) (hG : G ≤ cartStab e) (g : G) (P : cartFamily e) :
    ((cartAct e G hG g P : cartFamily e) : Set (Set (Fin n))) =
        (g : Perm (Fin n)) • (P : Set (Set (Fin n))) := rfl

private lemma card_cartFamily_le {n d k : ℕ} (e : Fin n ≃ (Fin d → Fin k)) :
    Nat.card (cartFamily e) ≤ d := by
  have := Finite.card_range_le (fun i : Fin d => Set.range fun a : Fin k => e ⁻¹' {f | f i = a})
  simpa [cartFamily] using this

/-- **P1.**  For `d, k ≥ 2` (so `n = k^d ≥ 4`), `Alt n` does not stabilise a Cartesian
decomposition.  Proof: `Alt n` acts on the `≤ d < n` coordinate partitions; the kernel is normal
of index `< |Alt n|`, so by simplicity it is all of `Alt n`; but then a 3-cycle moves a block of
the first partition to a set meeting it but different from it, contradiction.
(The hypothesis `5 ≤ n` excludes the case `n = 4`.) -/
theorem not_alt_le_cartStab {n d k : ℕ} (hn : 5 ≤ n) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (e : Fin n ≃ (Fin d → Fin k)) :
    ¬ alternatingGroup (Fin n) ≤ cartStab e := by
  intro hle
  have hnk : n = k ^ d := by simpa using Fintype.card_congr e
  have hdn : d < n := by
    rw [hnk]; exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hk d)
  set φ := cartAct e _ hle
  haveI : Fact (5 ≤ Nat.card (Fin n)) := ⟨by simpa using hn⟩
  haveI : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  haveI := φ.normal_ker
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hker | hker
  · have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).1 hker
    have h1 := Nat.card_le_card_of_injective _ hinj
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin n)
    rw [Nat.card_perm] at h1 h2
    have h3 : Nat.card (cartFamily e) ≤ n - 1 := (card_cartFamily_le e).trans (by omega)
    have h4 := Nat.factorial_le h3
    have h5 : n * (n - 1).factorial = n.factorial := Nat.mul_factorial_pred (by omega)
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2 h5
    have h6 := Nat.factorial_pos (n - 1)
    nlinarith
  · have hone : ∀ g : alternatingGroup (Fin n), φ g = 1 := fun g => by
      have : g ∈ φ.ker := hker ▸ Subgroup.mem_top g
      exact this
    have hk0 : 0 < k := by omega
    have hd1 : 1 < d := by omega
    set i0 : Fin d := ⟨0, by omega⟩ with hi0
    set i1 : Fin d := ⟨1, by omega⟩ with hi1
    have hi01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
    set a0 : Fin k := ⟨0, hk0⟩ with ha0
    set a1 : Fin k := ⟨1, by omega⟩ with ha1
    have ha01 : a0 ≠ a1 := by simp [ha0, ha1, Fin.ext_iff]
    set f0 : Fin d → Fin k := fun _ => a0
    set x : Fin n := e.symm f0
    set y : Fin n := e.symm (Function.update f0 i1 a1)
    set z : Fin n := e.symm (Function.update f0 i0 a1)
    have hx : e x i0 = a0 := by simp [x, f0]
    have hy : e y i0 = a0 := by simp [y, f0, Function.update_of_ne hi01]
    have hyz : e y i0 ≠ e z i0 := by simp [y, z, f0, Function.update_of_ne hi01, ha01]
    have hz : e z i0 = a1 := by simp [z]
    have hxy : x ≠ y := fun h => by
      have := congrArg (fun w => e w i1) h
      simp [x, y, f0, ha01] at this
    have hxz : x ≠ z := fun h => by
      have := congrArg (fun w => e w i0) h
      simp [x, z, f0, ha01] at this
    have hyz' : y ≠ z := fun h => hyz (by rw [h])
    set c : Perm (Fin n) := Equiv.swap x z * Equiv.swap x y with hc
    have hcA : c ∈ alternatingGroup (Fin n) := by
      show Equiv.Perm.sign c = 1
      rw [hc, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxz,
        Equiv.Perm.sign_swap hxy]
      decide
    have hcx : c x = y := by simp [hc, Equiv.swap_apply_of_ne_of_ne hxy.symm hyz']
    have hcy : c y = z := by simp [hc]
    have hc1 := hone ⟨c, hcA⟩
    set P0 : cartFamily e := ⟨_, ⟨i0, rfl⟩⟩ with hP0
    have hcP : c • (P0 : Set (Set (Fin n))) = P0 := by
      have := congrArg (fun σ : Perm (cartFamily e) => ((σ P0 : cartFamily e) : Set (Set (Fin n))))
        hc1
      exact (cartAct_coe e _ hle ⟨c, hcA⟩ P0).symm.trans this
    set B : Set (Fin n) := e ⁻¹' {f | f i0 = a0}
    have hB : B ∈ (P0 : Set (Set (Fin n))) := ⟨a0, rfl⟩
    have hcB : c • B ∈ (P0 : Set (Set (Fin n))) := by
      rw [← hcP]; exact Set.smul_mem_smul_set hB
    obtain ⟨a', ha'⟩ := hcB
    have hyc : y ∈ c • B := by
      rw [← hcx]; exact Set.smul_mem_smul_set (show x ∈ B from hx)
    have hzc : z ∈ c • B := by
      rw [← hcy]; exact Set.smul_mem_smul_set (show y ∈ B from hy)
    rw [← ha'] at hyc hzc
    have h1 : e y i0 = a' := hyc
    have h2 : e z i0 = a' := hzc
    rw [hy] at h1
    rw [hz] at h2
    exact ha01 (h1.trans h2.symm)

private lemma normal_of_alt_le {n : ℕ} (hn : 2 ≤ n) {H : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) : H.Normal := by
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hdvd : H.index ∣ (alternatingGroup (Fin n)).index := Subgroup.index_dvd_of_le hAH
  rw [alternatingGroup.index_eq_two] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
  · rw [Subgroup.index_eq_one] at h
    subst h
    infer_instance
  · exact Subgroup.normal_of_index_eq_two h

/-- **P-count.**  `FamCart n H` lies in `≤ n * n` classes: by maximality `M = H ⊓ cartStab e`
(`not_alt_le_cartStab` shows `H ⊓ cartStab e ≠ H`), and by `cartStab_conj` there is one class for
each pair `(d, k)` with `k ^ d = n`, `d, k < n`. -/
theorem hasClassReps_famCart {n : ℕ} (hn : 5 ≤ n) {H : Subgroup (Perm (Fin n))}
    (hAH : alternatingGroup (Fin n) ≤ H) :
    ∃ R : Set (Subgroup (Perm (Fin n))), Nat.card R ≤ n * n ∧ HasClassReps (FamCart n H) R := by
  classical
  have hHn : H.Normal := normal_of_alt_le (by omega) hAH
  have hmapH : ∀ g : Perm (Fin n), H.map (MulAut.conj g).toMonoidHom = H := by
    intro g
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hHn.conj_mem y hy g
    · intro hx
      exact ⟨g⁻¹ * x * g, by simpa using hHn.conj_mem x hx g⁻¹, by
          simp only [MulAut.conj_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe]; group⟩
  refine ⟨Set.range (fun p : Fin n × Fin n =>
    if h : Nonempty (Fin n ≃ (Fin (p.1 : ℕ) → Fin (p.2 : ℕ))) then H ⊓ cartStab h.some else ⊥),
    ?_, ?_⟩
  · refine (Finite.card_range_le _).trans ?_
    simp
  · rintro M ⟨⟨hmax, hprim, hnalt⟩, d, k, hd, hk, e, hMe⟩
    have hnk : n = k ^ d := by simpa using Fintype.card_congr e
    have hdn : d < n := by
      rw [hnk]; exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hk d)
    have hkn : k < n := by
      rw [hnk]
      calc k < k ^ 2 := by nlinarith
        _ ≤ k ^ d := Nat.pow_le_pow_right (by omega) hd
    have hMH : M ≤ H := hmax.1
    have hle : M.subgroupOf H ≤ (H ⊓ cartStab e).subgroupOf H := fun x hx =>
      ⟨hMH hx, hMe hx⟩
    have hMeq : H ⊓ cartStab e = M := by
      rcases hmax.2.le_iff.1 hle with h | h
      · exfalso
        rw [Subgroup.subgroupOf_eq_top] at h
        exact not_alt_le_cartStab hn hd hk e (hAH.trans (h.trans inf_le_right))
      · rw [Subgroup.subgroupOf_inj, inf_eq_left.2 hMH] at h
        rw [inf_eq_left.2 (inf_le_left : H ⊓ cartStab e ≤ H)] at h
        exact h
    have hex : Nonempty (Fin n ≃ (Fin (⟨d, hdn⟩ : Fin n) → Fin (⟨k, hkn⟩ : Fin n))) := ⟨e⟩
    refine ⟨_, ⟨(⟨d, hdn⟩, ⟨k, hkn⟩), rfl⟩, hex.some.trans e.symm, ?_⟩
    simp only [dif_pos hex]
    rw [← hMeq, ← cartStab_conj hex.some e]
    rw [(Subgroup.map_inf_eq _ _ (MulAut.conj (hex.some.trans e.symm)).toMonoidHom
      (MulAut.conj (hex.some.trans e.symm)).injective), hmapH]

end NikolovSegal.MS.ONS
