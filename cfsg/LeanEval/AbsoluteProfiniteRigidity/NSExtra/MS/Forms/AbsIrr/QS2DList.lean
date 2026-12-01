module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DImage
public import CFSG.Dihedral.Glauberman.DicksonMaxList
public import CFSG.LinearAlgebra.LinearGroups.TameProjectiveSubgroups

/-! # `qs_two_dim_dickson`, step 2: nonabelian simple subgroups of `PSL_2(F)`

Step 2 of the Dickson classification `qs_two_dim_dickson` (node 11 of `BLUEPRINT-AbsIrr.md`,
case B5 with `m = 2`).  We combine the corpus' list of subgroups of `PSL_2` / `PGL_2`
(`CFSG/Dihedral/Glauberman/DicksonMaxList.lean`) with the observation that a simple group
isomorphic to `PGL_2(K)` is isomorphic to `PSL_2(K)`.

## Main results

* `simple_psl2_subgroup_list` : a nonabelian simple subgroup of `PSL_2(F)`, `|F| = p ^ f`, is
  isomorphic to `PSL_2(GF(p^m))` with `m ∣ f`, or to `A₅`.
* `nonempty_psl2_mulEquiv_of_simple_pgl`, `range_toPGL_normal'`, `nontrivial_psl2'` : helpers.

## References

* Dickson, *Linear groups* (1901); Huppert, *Endliche Gruppen I*, II.8.27 (subgroups of `PSL_2(q)`).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open CFSG.BenderSuzuki.MatrixGroups

open Matrix in
/-- The image of `PSL₂(K)` in `PGL₂(K)` is a normal subgroup. -/
theorem range_toPGL_normal' (K : Type) [Field K] :
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range.Normal := by
  have h : (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range =
      (SpecialLinearGroup.toGL (n := Fin 2) (R := K)).range.map ProjGenLinGroup.mk := by
    rw [MonoidHom.map_range]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using QuotientGroup.induction_on with
      | H A => exact ⟨A, rfl⟩
    · rintro ⟨A, rfl⟩
      exact ⟨QuotientGroup.mk A, rfl⟩
  rw [h, SpecialLinearGroup.range_toGL_eq_ker_det]
  exact (GeneralLinearGroup.det.normal_ker).map _ ProjGenLinGroup.mk_surjective

open Matrix in
/-- `PSL₂(K)` is nontrivial for every field `K`. -/
theorem nontrivial_psl2' (K : Type) [Field K] : Nontrivial (PSL2MatrixGroup K) := by
  let t : SpecialLinearGroup (Fin 2) K := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have ht : t ∉ Subgroup.center (SpecialLinearGroup (Fin 2) K) := by
    intro h
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) hr
    simp [t] at this
  refine ⟨⟨QuotientGroup.mk t, 1, fun h => ht ?_⟩⟩
  exact (QuotientGroup.eq_one_iff t).1 h

open Matrix in
/-- A simple group isomorphic to `PGL₂(K)` is isomorphic to `PSL₂(K)`. -/
theorem nonempty_psl2_mulEquiv_of_simple_pgl {K : Type} [Field K] {G : Type} [Group G]
    (hs : IsSimpleGroup G) (e : G ≃* ProjGenLinGroup (Fin 2) K) :
    Nonempty (PSL2MatrixGroup K ≃* G) := by
  haveI := range_toPGL_normal' K
  have hN : ((ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range.comap
      e.toMonoidHom).Normal := Subgroup.Normal.comap inferInstance _
  haveI := nontrivial_psl2' K
  haveI := hs
  haveI := hN
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
    ((ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range.comap e.toMonoidHom)
    with h | h
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne (1 : PSL2MatrixGroup K)
    have hmem : e.symm (ProjectiveSpecialLinearGroup.toPGL x) ∈
        (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range.comap e.toMonoidHom := by
      simp
    rw [h, Subgroup.mem_bot, MulEquiv.map_eq_one_iff, map_eq_one_iff _
      ProjectiveSpecialLinearGroup.toPGL_injective] at hmem
    exact hx hmem
  · have hsurj : Function.Surjective
        (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)) := by
      intro y
      have : e.symm y ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := K)).range.comap
          e.toMonoidHom := by rw [h]; trivial
      simpa using this
    exact ⟨(MulEquiv.ofBijective _ ⟨ProjectiveSpecialLinearGroup.toPGL_injective, hsurj⟩).trans
      e.symm⟩

/-- A nonabelian simple subgroup of `PSL_2(F)`, `|F| = p ^ f`, is isomorphic to `PSL_2(GF(p^m))`
with `m ∣ f`, or to `A₅`.  (From `dickson_psl2_subgroup_list`: the elementary abelian, cyclic,
dihedral, `A₄`, `S₄`, Borel-type cases are solvable; `PGL_2(GF(p^m))` is not simple except when it
equals `PSL_2` (`p = 2`).) -/
theorem simple_psl2_subgroup_list {F : Type} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hF : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (hs : IsSimpleGroup H) (hn : ¬ IsMulCommutative H) :
    (∃ m, 0 < m ∧ m ∣ f ∧ Nonempty (H ≃* PSL2MatrixGroup (GaloisField p m))) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5)) := by
  classical
  have hp' := (Fact.out : p.Prime)
  have hf0 : f ≠ 0 := CFSG.BenderSuzuki.External.huppert_II_8_27_field_exponent_ne_zero hF
  have hsolv : ∀ [Group.IsSolvable H], False := fun {_} =>
    hn ⟨⟨fun a b => (IsSimpleGroup.comm_iff_isSolvable (G := H)).2 inferInstance a b⟩⟩
  rcases CFSG.Glauberman.Dickson.dickson_psl2_subgroup_list hF H with
    ⟨m, -, -, hel⟩ | ⟨z, -, -, hcyc⟩ | ⟨z, hz, -, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ |
    ⟨m, t, hm, -, -, -, E, C, hE, hEel, hEcard, -⟩ | ⟨m, hmf, ⟨e⟩⟩ | ⟨m, hmf, ⟨e⟩⟩
  · exact (hn hel.toIsMulCommutative).elim
  · exact (hn ⟨⟨fun a b => (IsCyclic.commGroup (α := H)).mul_comm a b⟩⟩).elim
  · haveI : NeZero z := ⟨by omega⟩
    haveI := CFSG.LinearGroups.isSolvable_dihedralGroup z
    haveI : Group.IsSolvable H :=
      Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact hsolv.elim
  · haveI : Group.IsSolvable (alternatingGroup (Fin 4)) := alternatingGroup.isSolvable (by simp)
    haveI : Group.IsSolvable H :=
      Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact hsolv.elim
  · haveI : Group.IsSolvable (Equiv.Perm (Fin 4)) := Equiv.Perm.isSolvable (by simp)
    haveI : Group.IsSolvable H :=
      Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    exact hsolv.elim
  · exact Or.inr ⟨e⟩
  · exfalso
    haveI := hs
    haveI := hE
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal E with h | h
    · have : Nat.card E = 1 := by rw [h]; simp
      rw [hEcard] at this
      exact (Nat.one_lt_pow (by omega) hp'.one_lt).ne' this
    · exact hn (by
        haveI := hEel.toIsMulCommutative
        refine ⟨⟨fun a b => ?_⟩⟩
        have ha : a ∈ E := by rw [h]; trivial
        have hb : b ∈ E := by rw [h]; trivial
        exact congrArg Subtype.val (hEel.toIsMulCommutative.is_comm.comm (⟨a, ha⟩ : E) ⟨b, hb⟩))
  · exact Or.inl ⟨m, Nat.pos_of_ne_zero (by rintro rfl; exact hf0 (zero_dvd_iff.1 hmf)), hmf, ⟨e⟩⟩
  · refine Or.inl ⟨m, ?_, (Dvd.intro_left 2 rfl).trans hmf, ?_⟩
    · exact Nat.pos_of_ne_zero (by rintro rfl; exact hf0 (by simpa using hmf))
    · obtain ⟨e'⟩ := nonempty_psl2_mulEquiv_of_simple_pgl hs e
      exact ⟨e'.symm⟩

end NikolovSegal.MS.Forms.AbsIrr
