module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Finite
public import Mathlib.GroupTheory.NoncommCoprod
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.HallCommExtraspecial
public import CFSG.RankThree.PartOne.S9.Planes.SecondCenter
public import CFSG.RankThree.GroupTheory.SteinbergBYSymplecticCritical

/-! # P. Hall: the derived group of a nilpotent group with all characteristic abelian subgroups
cyclic is abelian

The `p`-group case `derivedComm_of_pGroup` (Gorenstein 5.4.4–5.4.9, via critical subgroups) is the
only sorried input; the passage from `p`-groups to nilpotent groups is proved here. -/

@[expose] public section

open scoped commutatorElement

namespace NikolovSegal.RelComm

/-- The derived subgroup of `H` is abelian. -/
def DerivedComm (H : Type*) [Group H] : Prop :=
  ∀ x ∈ commutator H, ∀ y ∈ commutator H, x * y = y * x

theorem DerivedComm.of_surjective {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (h : DerivedComm A) : DerivedComm B := by
  have hmap : (commutator A).map f = commutator B := by
    rw [commutator, Subgroup.map_commutator, commutator]
    rw [Subgroup.map_top, MonoidHom.range_eq_top.2 hf]
  intro x hx y hy
  rw [← hmap] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [← map_mul, ← map_mul, h a ha b hb]

theorem DerivedComm.pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Group (G i)]
    (h : ∀ i, DerivedComm (G i)) : DerivedComm (∀ i, G i) := by
  have hle : commutator (∀ i, G i) ≤ Subgroup.pi Set.univ (fun i => commutator (G i)) := by
    have := Subgroup.commutator_pi_pi_le (η := ι) (Gs := G) (fun _ => ⊤) (fun _ => ⊤)
    simpa [commutator, Subgroup.pi_top] using this
  intro x hx y hy
  funext i
  exact h i _ (hle hx i (Set.mem_univ i)) _ (hle hy i (Set.mem_univ i))

/-- Transport of the characteristic-abelian-cyclic hypothesis along an isomorphism. -/
theorem charAbelianCyclic_of_mulEquiv {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q)
    (h : ∀ B : Subgroup Q, B.Characteristic → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → IsCyclic B) :
    ∀ A : Subgroup P, A.Characteristic → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → IsCyclic A := by
  intro A hA hAc
  have hBchar : (A.map (e : P →* Q)).Characteristic := by
    rw [Subgroup.characteristic_iff_map_eq]
    intro ψ
    have hφ : A.map ((e.trans (ψ.trans e.symm) : P ≃* P) : P →* P) = A :=
      (Subgroup.characteristic_iff_map_eq.mp hA) _
    calc (A.map (e : P →* Q)).map (ψ : Q →* Q)
        = A.map ((ψ : Q →* Q).comp (e : P →* Q)) := by rw [Subgroup.map_map]
      _ = A.map ((e : P →* Q).comp ((e.trans (ψ.trans e.symm) : P ≃* P))) := by
            congr 1
            ext x
            simp [MulEquiv.trans_apply]
      _ = (A.map ((e.trans (ψ.trans e.symm) : P ≃* P))).map (e : P →* Q) := by
            rw [Subgroup.map_map]
      _ = A.map (e : P →* Q) := by rw [hφ]
  refine (MulEquiv.isCyclic (e.subgroupMap A)).mpr (h _ hBchar ?_)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← map_mul, ← map_mul, hAc a ha b hb]

/-- The characteristic-abelian-cyclic hypothesis passes to characteristic subgroups. -/
theorem charAbelianCyclic_of_characteristic {P : Type*} [Group P] (C : Subgroup P)
    [hC : C.Characteristic]
    (h : ∀ A : Subgroup P, A.Characteristic → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → IsCyclic A) :
    ∀ A : Subgroup C, A.Characteristic → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → IsCyclic A := by
  intro A hA hab
  have hc : (A.map C.subtype).Characteristic :=
    CFSG.RankThree.GroupTheory.SteinbergBY.characteristic_map_subtype hC hA
  have hcyc := h _ hc (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hab a ha b hb))
  exact (Subgroup.equivMapOfInjective A C.subtype C.subtype_injective).isCyclic.2 hcyc

open Subgroup in
/-- Core of the odd case, for `Type` (needed to apply the corpus lemma on the second centre),
by induction on the order. -/
theorem commutator_comm_core {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P = n → IsPGroup p P →
    (∀ C : Subgroup P, C.Characteristic → (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → IsCyclic C) →
    ∀ x y z : P, ⁅⁅x, y⁆, z⁆ = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ hn hP h x y z
  by_cases hcyc : IsCyclic P
  · obtain ⟨g, hg⟩ := hcyc.exists_generator
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
    have : ⁅g ^ a, g ^ b⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.2 ((Commute.zpow_zpow_self g a b).eq)
    rw [this, commutatorElement_one_left]
  obtain ⟨hWc, hmem, hWcom, hWnc⟩ :=
    CFSG.RankThree.PartOne.pgOddSecondCenterPrimeTorsion P p (Fact.out) hp hP
  set W := Subgroup.closure {x : P | x ∈ Subgroup.upperCentralSeries P 2 ∧ x ^ p = 1} with hWdef
  have hnc := hWnc hcyc
  haveI : W.Characteristic := hWc
  have hexp : ∀ w ∈ W, w ^ p = 1 := fun w hw => ((hmem w).1 hw).2
  have hc : ∀ w ∈ W, ∀ g : P, ⁅w, g⁆ ∈ Subgroup.center P := fun w hw g => (hWcom w hw g).1
  have hnab : ∃ a ∈ W, ∃ b ∈ W, a * b ≠ b * a := by
    by_contra hcon
    refine hnc (h W hWc fun a ha b hb => ?_)
    by_contra hne
    exact hcon ⟨a, ha, b, hb, hne⟩
  have hcycZ : IsCyclic (Subgroup.center W) := by
    have hch : ((Subgroup.center W).map W.subtype).Characteristic :=
      CFSG.RankThree.GroupTheory.SteinbergBY.characteristic_map_subtype hWc inferInstance
    have hcyc2 := h _ hch (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hb a))
    exact (Subgroup.equivMapOfInjective (Subgroup.center W) W.subtype
      W.subtype_injective).isCyclic.2 hcyc2
  have hinner := exists_mem_forall_commutator_eq hP W hexp hc hnab hcycZ
  set C : Subgroup P := Subgroup.centralizer (W : Set P) with hCdef
  have hCc : C.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ c hc'
    have hWφ : ∀ w ∈ W, φ.symm w ∈ W := fun w hw =>
      (Subgroup.characteristic_iff_le_comap.1 hWc) φ.symm hw
    rw [Subgroup.mem_comap]
    rw [hCdef, Subgroup.mem_centralizer_iff]
    intro w hw
    have := Subgroup.mem_centralizer_iff.1 hc' (φ.symm w) (hWφ w hw)
    have h2 := congrArg φ this
    simpa using h2
  -- `P = W C`
  have hdec : ∀ x : P, ∃ w ∈ W, ∃ c ∈ C, x = w * c := by
    intro x
    obtain ⟨w, hw, hwv⟩ := hinner x
    refine ⟨w, hw, w⁻¹ * x, ?_, by group⟩
    rw [hCdef, Subgroup.mem_centralizer_iff]
    intro v hv
    have e := hwv v hv
    simp only [commutatorElement_def] at e
    have e' : x * v * x⁻¹ = w * v * w⁻¹ := mul_right_cancel e
    have e2 : x * v = w * v * w⁻¹ * x := by
      calc x * v = (x * v * x⁻¹) * x := by group
        _ = w * v * w⁻¹ * x := by rw [e']
    calc v * (w⁻¹ * x) = w⁻¹ * (w * v * w⁻¹ * x) := by group
      _ = w⁻¹ * (x * v) := by rw [e2]
      _ = w⁻¹ * x * v := by group
  have hCne : C ≠ ⊤ := by
    intro hCt
    obtain ⟨a, ha, b, hb, hab⟩ := hnab
    apply hab
    have : b ∈ C := hCt ▸ Subgroup.mem_top b
    exact Subgroup.mem_centralizer_iff.1 this a ha
  have hlt : Nat.card C < n := by
    rw [← hn]
    refine lt_of_le_of_ne (Subgroup.card_le_card_group C) fun heq => hCne ?_
    exact Subgroup.eq_top_of_card_eq C heq
  have hCcomm : ∀ a b d : C, ⁅⁅a, b⁆, d⁆ = 1 :=
    ih _ hlt C rfl (hP.to_subgroup C) (charAbelianCyclic_of_characteristic C h)
  let ψ : W × C →* P := MonoidHom.noncommCoprod W.subtype C.subtype fun w c =>
    (Subgroup.mem_centralizer_iff.1 c.2 w w.2)
  have hψ : ∀ (w : W) (c : C), ψ (w, c) = w * c := fun w c => rfl
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨w, hw, c, hc', rfl⟩ := hdec x
    exact ⟨(⟨w, hw⟩, ⟨c, hc'⟩), rfl⟩
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  obtain ⟨d, rfl⟩ := hsurj z
  rw [← map_commutatorElement, ← map_commutatorElement]
  have : ⁅⁅a, b⁆, d⁆ = 1 := by
    refine Prod.ext ?_ ?_
    · have h1 : (⁅a.1, b.1⁆ : W) * d.1 = d.1 * ⁅a.1, b.1⁆ := by
        apply Subtype.ext
        exact (Subgroup.mem_center_iff.1 (hc a.1 a.1.2 b.1) d.1).symm
      exact commutatorElement_eq_one_iff_mul_comm.2 h1
    · exact hCcomm a.2 b.2 d.2
  rw [this, map_one]

/-- **P. Hall**, odd primes (Gorenstein 5.4.4–5.4.5): if `p` is odd and all characteristic abelian
subgroups of the finite `p`-group `P` are cyclic, then `P` is a central product of an extraspecial
group and a cyclic group; in particular `P` has class at most `2`. -/
theorem commutator_comm_of_pGroup_odd {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hP : IsPGroup p P)
    (h : ∀ C : Subgroup P, C.Characteristic → (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → IsCyclic C) :
    ∀ x y z : P, ⁅⁅x, y⁆, z⁆ = 1 := by
  let G := Shrink.{0} P
  letI : Group G := (equivShrink.{0} P).symm.group
  let e : G ≃* P := (equivShrink.{0} P).symm.mulEquiv
  haveI : Finite G := Finite.of_equiv P (equivShrink.{0} P)
  have hG : IsPGroup p G := hP.of_surjective e.symm.toMonoidHom e.symm.surjective
  have key := commutator_comm_core hp (Nat.card G) G rfl hG
    (charAbelianCyclic_of_mulEquiv e h)
  intro x y z
  have := congrArg e (key (e.symm x) (e.symm y) (e.symm z))
  simpa [map_commutatorElement] using this

theorem mulAut_comm_of_cyclic {Z : Type*} [Group Z] [IsCyclic Z] (f g : MulAut Z) :
    f * g = g * f := by
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := Z)
  obtain ⟨m, hm⟩ := hc (f c)
  obtain ⟨n, hn⟩ := hc (g c)
  ext x
  obtain ⟨k, rfl⟩ := hc x
  simp only [MulAut.mul_apply, map_zpow, ← hm, ← hn, ← zpow_mul]
  congr 1
  ring

/-- **P. Hall**, the prime `2` (Gorenstein 5.4.6–5.4.9): if all characteristic abelian subgroups of
the finite `2`-group `P` are cyclic, then `P'` is abelian (`P` is a central product of an
extraspecial group and a cyclic group, or has a cyclic subgroup of index `2`, or is dihedral,
semidihedral or quaternion, ...). -/
theorem derivedComm_of_twoGroup {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P)
    (h : ∀ C : Subgroup P, C.Characteristic → (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → IsCyclic C) :
    DerivedComm P := by
  classical
  rcases subsingleton_or_nontrivial P with hs | hnt
  · intro x _ y _
    exact Subsingleton.elim _ _
  have hsymp : ∀ A : Subgroup P, A.Characteristic → IsMulCommutative A → IsCyclic A :=
    fun A hA hc => h A hA fun a ha b hb => congrArg Subtype.val (hc.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  obtain ⟨⟨D, -, hD⟩, hall⟩ :=
    CFSG.RankThree.GroupTheory.SteinbergBY.symplectic_critical_subgroup_central_product hP hsymp
  have hall' := hall D hD
  generalize hZdef : (Subgroup.center D).map D.subtype = Z at hall'
  obtain ⟨hZne, hZcyc, hZchar, z, hzZ, -, -, -, -, -, E, R, hED, -, hER, hERc, -, hEn, hRn,
    hcase, ⟨φ, hφ, hφk⟩, ⟨ψ, hψ, hψk⟩⟩ := hall'
  haveI : Z.Normal := Subgroup.normal_of_characteristic Z
  haveI : IsCyclic Z := hZcyc
  have hRR : ⁅R, R⁆ ≤ Z := by
    rw [Subgroup.commutator_le]
    intro r hr s hs
    have h1 : ψ ⁅(⟨r, hr⟩ : R), ⟨s, hs⟩⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.2 (mulAut_comm_of_cyclic _ _)
    have h2 : (⁅(⟨r, hr⟩ : R), ⟨s, hs⟩⁆) ∈ ψ.ker := h1
    rw [hψk] at h2
    exact h2
  have hEE : ⁅E, E⁆ ≤ Z := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rcases hcase with ⟨-, rfl, -⟩ | ⟨w, -, -, -, -, -, -, -, -, -, -, b, -, -, -, -, hb⟩
    · have : x = 1 := by simpa using hx
      simp [this]
    · have hxD : x ∈ D := hED ▸ Subgroup.mem_sup_left hx
      have hyD : y ∈ D := hED ▸ Subgroup.mem_sup_left hy
      have := hb ⟨x⁻¹, inv_mem hxD⟩ ⟨y⁻¹, inv_mem hyD⟩
      simp only [inv_inv] at this
      rw [commutatorElement_def, this]
      exact Subgroup.pow_mem _ hzZ _
  have hP' : commutator P ≤ Z := by
    haveI := hEn
    haveI := hRn
    haveI : (E ⊔ R).Normal := by rw [hER]; infer_instance
    have key : ⁅E ⊔ R, E ⊔ R⁆ ≤ Z := by
      rw [Subgroup.commutator_sup_right, Subgroup.commutator_sup_left E E R,
        Subgroup.commutator_sup_left R E R, hERc, Subgroup.commutator_comm R E, hERc]
      simp only [sup_bot_eq, bot_sup_eq]
      exact sup_le hEE hRR
    rw [hER] at key
    exact key
  intro x hx y hy
  have := (IsCyclic.commGroup (α := Z)).mul_comm ⟨x, hP' hx⟩ ⟨y, hP' hy⟩
  exact congrArg Subtype.val this

/-- **P. Hall** for `p`-groups (Gorenstein 5.4.4–5.4.9): if all characteristic abelian subgroups of
the finite `p`-group `P` are cyclic, then `P'` is abelian. -/
theorem derivedComm_of_pGroup {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
    (hP : IsPGroup p P)
    (h : ∀ C : Subgroup P, C.Characteristic → (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → IsCyclic C) :
    DerivedComm P := by
  by_cases hp : p = 2
  · subst hp
    exact derivedComm_of_twoGroup hP h
  · have hc := commutator_comm_of_pGroup_odd hp hP h
    have hle : commutator P ≤ Subgroup.center P := by
      rw [commutator, Subgroup.commutator_def]
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨a, -, b, -, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro z
      exact (commutatorElement_eq_one_iff_mul_comm.1 (hc a b z)).symm
    intro x hx y hy
    exact (Subgroup.mem_center_iff.1 (hle hy)) x

/-- A finite nilpotent group all of whose characteristic abelian subgroups are cyclic has abelian
derived subgroup. -/
theorem derivedComm_of_nilpotent {H : Type*} [Group H] [Finite H] [Group.IsNilpotent H]
    (h : ∀ C : Subgroup H, C.Characteristic → (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → IsCyclic C) :
    DerivedComm H := by
  have hn : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p H), P.Normal := fun {p} _ P => inferInstance
  refine DerivedComm.of_surjective (Sylow.directProductOfNormal hn).toMonoidHom
    (Sylow.directProductOfNormal hn).surjective ?_
  refine DerivedComm.pi fun p => DerivedComm.pi fun P => ?_
  haveI := Fact.mk (Nat.prime_of_mem_primeFactors p.2)
  haveI : (P : Subgroup H).Characteristic := Sylow.characteristic_of_normal P inferInstance
  refine derivedComm_of_pGroup (p := p) P.isPGroup' fun C hC hab => ?_
  have hc : (C.map (P : Subgroup H).subtype).Characteristic := inferInstance
  have hcyc := h _ hc (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hab a ha b hb))
  exact (Subgroup.equivMapOfInjective C (P : Subgroup H).subtype
    (Subgroup.subtype_injective _)).isCyclic.2 hcyc

end NikolovSegal.RelComm
