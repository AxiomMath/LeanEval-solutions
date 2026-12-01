module

public import LeanEval.Ore.Sporadic.BD.P3A.Main
public import LeanEval.Ore.Sporadic.BD.P3A.OuterIso
public import CFSG.Monster.B.TwoA.Amalgam.DistTwoInst

/-!
# P3A: the outer-coset input from an isomorphism `Q₀ ≃* fi22R` at a base pair

`P3AOuterR_of_cert`: given, at one base pair `(v₀, w₀)`, an isomorphism `Ψ : Q₀ ≃* fi22R` carrying
`Q₀′ = cnGroup` onto `fi22P`, a cover of the outer elements of order prime to 3 by 19 elements `R19 c`,
the commutator witnesses `s₀ · Ψ⁻¹ (R19 c)` for 18 of them and the 2B property of the 16th power for
the last, `P3AOuterR z` holds at every pair.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint CFSG.Monster.GMS CFSG.Monster.Existence

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Two pairs in `sphereThree` are `Shat`-conjugate. -/
theorem exists_pair_transport {v₀ w₀ v w : CVert} (h₀ : w₀ ∈ sphereThree v₀)
    (h : w ∈ sphereThree v) : ∃ t : Shat, cvMul v₀ t = v ∧ cvMul w₀ t = w := by
  obtain ⟨g, hg⟩ := cvMul_transitive v₀ v
  have hmem : cvMul w₀ g ∈ sphereThree v := by
    refine ⟨?_, ?_⟩
    · rw [← hg]; exact dist_eq_two_cvMul h₀.1 g
    · rw [← hg]; exact (labelThree_cvMul v₀ w₀ g).2 h₀.2
  have := vStabOrbit_eq_sphereThree exists_rootModel hmem
  have hw : w ∈ vStabOrbit v (cvMul w₀ g) := by
    rw [vStabOrbit_eq_sphereThree exists_rootModel hmem]; exact h
  obtain ⟨s, hs, hsw⟩ := hw
  exact ⟨g * s, by rw [cvMul_mul, hg, hs], by rw [cvMul_mul, hsw]⟩

theorem conj_cnGroup_le {v₀ w₀ v w : CVert} {t : Shat} (hv : cvMul v₀ t = v)
    (hw : cvMul w₀ t = w) {h : Shat} (hh : h ∈ cnGroup v₀ w₀) : t⁻¹ * h * t ∈ cnGroup v w := by
  have hle : cnGroup v₀ w₀ ≤ (cnGroup v w).comap (MulAut.conj t⁻¹).toMonoidHom := by
    rw [cnGroup, Subgroup.closure_le]
    rintro _ ⟨u, hu, rfl⟩
    show (MulAut.conj t⁻¹) (clabelS u) ∈ cnGroup v w
    rw [MulAut.conj_apply, inv_inv]
    have e : t⁻¹ * clabelS u * t = clabelS (cvMul u t) := (clabelS_cvMul u t).symm
    rw [e]
    refine clabelS_mem_cnGroup ⟨?_, ?_⟩
    · rw [← hv]; exact (cgraph_adj_cvMul v₀ u t).2 hu.1
    · rw [← hw]; exact (cgraph_adj_cvMul w₀ u t).2 hu.2
  have := hle hh
  simpa [MulAut.conj_apply] using this

theorem orderOf_conj_eq' {σ τ : Equiv.Perm (Fin 3510)} (h : IsConj σ τ) : orderOf σ = orderOf τ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  have := MulEquiv.orderOf_eq (MulAut.conj c) σ
  simpa [MulAut.conj_apply] using this.symm

theorem isConj_val' {a b : ↥fi22R} (h : IsConj a b) :
    IsConj (a : Equiv.Perm (Fin 3510)) (b : Equiv.Perm (Fin 3510)) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨(c : Equiv.Perm (Fin 3510)), congrArg Subtype.val hc⟩

theorem conj_mem_vStab {x y : CVert} {t a : Shat} (ht : cvMul x t = y) (ha : a ∈ vStab y) :
    t * a * t⁻¹ ∈ vStab x := by
  have h := mem_vStab.1 ha
  rw [mem_vStab]
  calc cvMul x (t * a * t⁻¹) = cvMul (cvMul (cvMul x t) a) t⁻¹ := by simp only [cvMul_mul]
    _ = cvMul (cvMul y a) t⁻¹ := by rw [ht]
    _ = cvMul y t⁻¹ := by rw [h]
    _ = x := by rw [← ht, ← cvMul_mul, mul_inv_cancel, cvMul_one]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem P3AOuterR_of_cert (z : NativeSporadic.B) {v₀ w₀ : CVert} (hw₀ : w₀ ∈ sphereThree v₀)
    (Ψ : ↥(vStab v₀ ⊓ vStab w₀) ≃* ↥fi22R)
    (hΨ : ∀ q : ↥(vStab v₀ ⊓ vStab w₀),
      (Ψ q : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v₀ w₀)
    (R19 : Fin 19 → ↥fi22R)
    (hcov : ∀ x : ↥fi22R, (x : Equiv.Perm (Fin 3510)) ∉ fi22P →
      ¬ 3 ∣ orderOf (x : Equiv.Perm (Fin 3510)) → ∃ c, IsConj (R19 c) x)
    (h16ord : orderOf (R19 (Fin.last 18) : Equiv.Perm (Fin 3510)) = 16)
    (hwit : ∀ c : Fin 18, clabelS v₀ * clabelS w₀ *
      ((Ψ.symm (R19 c.castSucc) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ∈ commutatorSet Shat)
    (h16 : IsConj (babyToShat.symm
      (((Ψ.symm (R19 (Fin.last 18)) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ^ 8)) z) :
    P3AOuterR z := by
  intro v w hw q hq hqn h3 hz
  obtain ⟨t, htv, htw⟩ := exists_pair_transport hw₀ hw
  obtain ⟨-, -, hQ, -⟩ := tabBThree_decomp hw₀
  have hq' := Subgroup.mem_inf.1 hq
  have hq0 : t * q * t⁻¹ ∈ vStab v₀ ⊓ vStab w₀ :=
    Subgroup.mem_inf.2 ⟨conj_mem_vStab htv hq'.1, conj_mem_vStab htw hq'.2⟩
  have hn0 : t * q * t⁻¹ ∉ cnGroup v₀ w₀ := fun hc => by
    have := conj_cnGroup_le htv htw hc
    rw [show t⁻¹ * (t * q * t⁻¹) * t = q by group] at this
    exact hqn this
  let q0 : ↥(vStab v₀ ⊓ vStab w₀) := ⟨t * q * t⁻¹, hq0⟩
  have hord : orderOf (t * q * t⁻¹) = orderOf q := by
    have := MulEquiv.orderOf_eq (MulAut.conj t) q
    simpa [MulAut.conj_apply] using this
  have hout : (Ψ q0 : Equiv.Perm (Fin 3510)) ∉ fi22P := fun h => hn0 ((hΨ q0).1 h)
  have hordΨ : orderOf (Ψ q0 : Equiv.Perm (Fin 3510)) = orderOf q := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
    exact (Subgroup.orderOf_coe q0).symm.trans hord
  have h3' : ¬ 3 ∣ orderOf (Ψ q0 : Equiv.Perm (Fin 3510)) := by rw [hordΨ]; exact h3
  obtain ⟨c, hc⟩ := hcov (Ψ q0) hout h3'
  have hc' : IsConj (Ψ (Ψ.symm (R19 c))) (Ψ q0) := by simpa using hc
  obtain ⟨u, hu⟩ := isConj_iff.1 (isConj_of_isConj_fi22R Ψ hc')
  have hu' : (u : Shat) * (Ψ.symm (R19 c) : Shat) * (u : Shat)⁻¹ = t * q * t⁻¹ :=
    congrArg Subtype.val hu
  have hus : (u : Shat) * (clabelS v₀ * clabelS w₀) = (clabelS v₀ * clabelS w₀) * u :=
    ((hQ u u.2).2).eq
  have hsv : clabelS v * clabelS w = t⁻¹ * (clabelS v₀ * clabelS w₀) * t := by
    rw [← htv, ← htw, clabelS_cvMul, clabelS_cvMul]; group
  have e1 : clabelS v * clabelS w * q =
      t⁻¹ * ((clabelS v₀ * clabelS w₀) * (t * q * t⁻¹)) * t := by
    rw [hsv]; group
  have e2 : (clabelS v₀ * clabelS w₀) * (t * q * t⁻¹) =
      (u : Shat) * ((clabelS v₀ * clabelS w₀) * (Ψ.symm (R19 c) : Shat)) * (u : Shat)⁻¹ := by
    rw [← hu']
    calc (clabelS v₀ * clabelS w₀) * ((u : Shat) * (Ψ.symm (R19 c) : Shat) * (u : Shat)⁻¹)
        = ((clabelS v₀ * clabelS w₀) * (u : Shat)) * (Ψ.symm (R19 c) : Shat) * (u : Shat)⁻¹ := by
          group
      _ = ((u : Shat) * (clabelS v₀ * clabelS w₀)) * (Ψ.symm (R19 c) : Shat) * (u : Shat)⁻¹ := by
          rw [hus]
      _ = _ := by group
  -- the conjugator `d = t⁻¹ u`
  have hd1 : (t⁻¹ * (u : Shat)) * (clabelS v₀ * clabelS w₀ * (Ψ.symm (R19 c) : Shat)) *
      (t⁻¹ * (u : Shat))⁻¹ = clabelS v * clabelS w * q := by
    rw [e1, e2]; group
  have hd2 : (t⁻¹ * (u : Shat)) * (Ψ.symm (R19 c) : Shat) * (t⁻¹ * (u : Shat))⁻¹ = q := by
    have : (t⁻¹ * (u : Shat)) * (Ψ.symm (R19 c) : Shat) * (t⁻¹ * (u : Shat))⁻¹ =
        t⁻¹ * ((u : Shat) * (Ψ.symm (R19 c) : Shat) * (u : Shat)⁻¹) * t := by group
    rw [this, hu']; group
  by_cases hlast : c = Fin.last 18
  · -- class 16b: contradiction with the non-2B hypothesis
    exfalso
    subst hlast
    have hq16 : orderOf q = 16 := by
      rw [← hordΨ]
      have : orderOf (Ψ q0 : Equiv.Perm (Fin 3510)) = orderOf (R19 (Fin.last 18) : Equiv.Perm (Fin 3510)) :=
        (orderOf_conj_eq' (isConj_val' hc)).symm
      rw [this, h16ord]
    have hpow : (t⁻¹ * (u : Shat)) * ((Ψ.symm (R19 (Fin.last 18)) : Shat) ^ 8) *
        (t⁻¹ * (u : Shat))⁻¹ = q ^ 8 := by
      rw [← hd2, conj_pow]
    have hc8 : IsConj (q ^ 8)
        (((Ψ.symm (R19 (Fin.last 18)) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ^ 8) :=
      isConj_iff.2 ⟨(t⁻¹ * (u : Shat))⁻¹, by rw [← hpow]; group⟩
    obtain ⟨x, hx⟩ := isConj_iff.1 hc8
    have hx' : IsConj (babyToShat.symm (q ^ 8)) (babyToShat.symm
        (((Ψ.symm (R19 (Fin.last 18)) : ↥(vStab v₀ ⊓ vStab w₀)) : Shat) ^ 8)) :=
      isConj_iff.2 ⟨babyToShat.symm x, by rw [← map_inv, ← map_mul, ← map_mul, hx]⟩
    have hmod : orderOf q % 2 = 0 := by rw [hq16]
    refine hz hmod ?_
    have h8 : orderOf q / 2 = 8 := by rw [hq16]
    rw [h8]
    exact hx'.trans h16
  · obtain ⟨c', rfl⟩ : ∃ c' : Fin 18, c'.castSucc = c := by
      refine ⟨⟨c.1, ?_⟩, Fin.ext rfl⟩
      have := c.2
      have hne : c.1 ≠ 18 := fun h => hlast (Fin.ext h)
      omega
    rw [← hd1]
    exact CFSG.LeanEval.Ore.P3A.conj_mem_commutatorSet _ (hwit c')

end CFSG.HardMathSupport.Dickson.I271
