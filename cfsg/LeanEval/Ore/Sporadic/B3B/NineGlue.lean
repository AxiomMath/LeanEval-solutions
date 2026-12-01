module

public import LeanEval.Ore.Sporadic.B3B.NineCert2
public import LeanEval.Ore.Sporadic.B3B.NineS
public import LeanEval.Ore.Sporadic.B3B.NineGrp

/-!
# 9-layer: from an orbit certificate to cardinalities in `S`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the two conjugation maps -/
@[expose] def msConj : List Mp := [⟨GD0, packRows GD0i⟩, ⟨GD1, packRows GD1i⟩]

theorem msConj_good : ∀ m ∈ msConj, m.Good := by
  intro m hm
  simp only [msConj, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨RepS_gL0.1, GD0i, RepS_gL0i.1, rfl⟩
  · exact ⟨RepS_gL1.1, GD1i, RepS_gL1i.1, rfl⟩

theorem gensS_top : Subgroup.closure ({gL0, gL1} : Set S) = ⊤ := by
  rw [eq_top_iff]
  intro x hxtop
  clear hxtop
  obtain ⟨x, hx⟩ := x
  unfold S at hx
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact Subgroup.subset_closure (by simp [gL0])
    · exact Subgroup.subset_closure (by simp [gL1])
  | one => exact Subgroup.one_mem _
  | mul a b ha hb iha ihb => exact Subgroup.mul_mem _ iha ihb
  | inv a ha iha => exact Subgroup.inv_mem _ iha

theorem reach_conj {s : S} {sD : Dg} (hs : RepS sD s) {X : Dg} (h : Reach msConj sD X) :
    ∃ c : S, RepS X (c * s * c⁻¹) := by
  induction h with
  | base => exact ⟨1, by simpa using hs⟩
  | @step X k hk _ ih =>
    obtain ⟨c, hc⟩ := ih
    have hk2 : k = 0 ∨ k = 1 := by simp [msConj] at hk; omega
    rcases hk2 with rfl | rfl
    · refine ⟨gL0 * c, ?_⟩
      have := RepS_conj RepS_gL0 hc RepS_gL0i
      simpa [msConj, Mp.app, mul_assoc] using this
    · refine ⟨gL1 * c, ?_⟩
      have := RepS_conj RepS_gL1 hc RepS_gL1i
      simpa [msConj, Mp.app, mul_assoc] using this

/-- from a conjugation-orbit certificate to the order of the centraliser -/
theorem card_centralizer_of_cert (s : S) (sD : Dg) (hs : RepS sD s) (t : PT) (N ri : ℕ) (hri : ri < N)
    (rc : ℕ) (hrc : enc3 sD = rc) (hfull : ∀ i < N, chkFull msConj t N rc ri i = true) :
    Nat.card S = N * Nat.card (Subgroup.centralizer ({s} : Set S)) := by
  subst hrc
  obtain ⟨hchk, hsort⟩ := chkFull_split hfull
  obtain ⟨hwf, hinj, h0, himg, hreach⟩ := cert_sound msConj msConj_good t N ri sD hs.1 hri hchk hsort
  set X : ℕ → Dg := certX t with hXdef
  have hc : ∀ i < N, ∃ c : S, RepS (X i) (c * s * c⁻¹) := fun i hi => reach_conj hs (hreach i hi)
  choose! c hc using hc
  let y : ℕ → S := fun i => c i * s * (c i)⁻¹
  let O : Finset S := (Finset.range N).image y
  have hy : ∀ i < N, RepS (X i) (y i) := fun i hi => ⟨hwf i hi, (hc i hi).2⟩
  have hyinj : ∀ i < N, ∀ j < N, y i = y j → i = j := by
    intro i hi j hj h
    apply hinj i hi j hj
    exact RepS_dg_unique (hy i hi) (by rw [h]; exact hy j hj)
  have hOcard : O.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact hyinj i (by simpa using hi) j (by simpa using hj) h
  have hy0 : y ri = s := by
    have : RepS (X ri) s := by rw [h0]; exact hs
    exact RepS_unique (hy ri hri) this
  have hxO : s ∈ O := Finset.mem_image.2 ⟨ri, by simpa using hri, hy0⟩
  have hcl : ∀ z ∈ O, ∀ g ∈ ({gL0, gL1} : Set S), g * z * g⁻¹ ∈ O := by
    intro z hz g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have hi' : i < N := by simpa using hi
    have hmem : ∀ k (hk : k < msConj.length), ∃ j < N, msConj[k].app (X i) = X j := himg i hi'
    rcases hg with rfl | rfl
    · obtain ⟨j, hj, hj2⟩ := hmem 0 (by simp [msConj])
      refine Finset.mem_image.2 ⟨j, by simpa using hj, ?_⟩
      apply RepS_unique (hy j hj)
      rw [← hj2]
      simpa [msConj, Mp.app, mul_assoc] using RepS_conj RepS_gL0 (hy i hi') RepS_gL0i
    · obtain ⟨j, hj, hj2⟩ := hmem 1 (by simp [msConj])
      refine Finset.mem_image.2 ⟨j, by simpa using hj, ?_⟩
      apply RepS_unique (hy j hj)
      rw [← hj2]
      simpa [msConj, Mp.app, mul_assoc] using RepS_conj RepS_gL1 (hy i hi') RepS_gL1i
  have hreachO : ∀ z ∈ O, ∃ d : S, d * s * d⁻¹ = z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨c i, rfl⟩
  have := class_eq_of_gens ({gL0, gL1} : Set S) gensS_top s O hxO hcl hreachO
  rw [this, hOcard]

/-- right multiplication maps for a list of generators -/
@[expose] def msCay (gp : List (Dg × S)) : List Mp := gp.map fun p => ⟨idD, packRows p.1⟩

theorem msCay_good (gp : List (Dg × S)) (h : ∀ p ∈ gp, RepS p.1 p.2) : ∀ m ∈ msCay gp, m.Good := by
  intro m hm
  simp only [msCay, List.mem_map] at hm
  obtain ⟨p, hp, rfl⟩ := hm
  exact ⟨RepS_one.1, p.1, (h p hp).1, rfl⟩

theorem reach_cay (gp : List (Dg × S)) (h : ∀ p ∈ gp, RepS p.1 p.2) {X : Dg}
    (hr : Reach (msCay gp) idD X) :
    ∃ y ∈ Subgroup.closure {g : S | ∃ p ∈ gp, p.2 = g}, RepS X y := by
  induction hr with
  | base => exact ⟨1, Subgroup.one_mem _, RepS_one⟩
  | @step X k hk _ ih =>
    obtain ⟨y, hy, hyr⟩ := ih
    have hk' : k < gp.length := by simpa [msCay] using hk
    have hp : gp[k] ∈ gp := List.getElem_mem hk'
    refine ⟨y * gp[k].2, Subgroup.mul_mem _ hy (Subgroup.subset_closure ⟨gp[k], hp, rfl⟩), ?_⟩
    have := RepS_conj RepS_one hyr (h _ hp)
    simpa [msCay, Mp.app] using this

/-- from a Cayley-orbit certificate to the order of the generated subgroup -/
theorem card_closure_of_cert (gp : List (Dg × S)) (h : ∀ p ∈ gp, RepS p.1 p.2) (t : PT) (N ri : ℕ)
    (hri : ri < N)
    (rc : ℕ) (hrc : enc3 idD = rc) (hfull : ∀ i < N, chkFull (msCay gp) t N rc ri i = true) :
    Nat.card (Subgroup.closure {g : S | ∃ p ∈ gp, p.2 = g}) = N ∧
      ∀ z ∈ Subgroup.closure {g : S | ∃ p ∈ gp, p.2 = g}, ∃ i < N, RepS (certX t i) z := by
  subst hrc
  obtain ⟨hchk, hsort⟩ := chkFull_split hfull
  obtain ⟨hwf, hinj, h0, himg, hreach⟩ :=
    cert_sound (msCay gp) (msCay_good gp h) t N ri idD RepS_one.1 hri hchk hsort
  set X : ℕ → Dg := certX t with hXdef
  have hc : ∀ i < N, ∃ y ∈ Subgroup.closure {g : S | ∃ p ∈ gp, p.2 = g}, RepS (X i) y :=
    fun i hi => reach_cay gp h (hreach i hi)
  choose! y hyc hy using hc
  let L : Finset S := (Finset.range N).image y
  have hyinj : ∀ i < N, ∀ j < N, y i = y j → i = j := by
    intro i hi j hj e
    apply hinj i hi j hj
    exact RepS_dg_unique (hy i hi) (by rw [e]; exact hy j hj)
  have hLcard : L.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj e
    exact hyinj i (by simpa using hi) j (by simpa using hj) e
  have hy0 : y ri = 1 := by
    have : RepS (X ri) 1 := by rw [h0]; exact RepS_one
    exact RepS_unique (hy ri hri) this
  have h1 : (1 : S) ∈ L := Finset.mem_image.2 ⟨ri, by simpa using hri, hy0⟩
  have hcl : ∀ z ∈ L, ∀ g ∈ {g : S | ∃ p ∈ gp, p.2 = g}, z * g ∈ L := by
    intro z hz g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have hi' : i < N := by simpa using hi
    obtain ⟨p, hp, rfl⟩ := hg
    obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hp
    have hk2 : k < (msCay gp).length := by simpa [msCay] using hk
    obtain ⟨j, hj, hj2⟩ := himg i hi' k hk2
    refine Finset.mem_image.2 ⟨j, by simpa using hj, ?_⟩
    apply RepS_unique (hy j hj)
    rw [← hj2]
    have := RepS_conj RepS_one (hy i hi') (h _ hp)
    simp only [one_mul] at this
    have e : (msCay gp)[k].app (X i) = convD idD (packRows p.1) (X i) := by
      simp [msCay, Mp.app, ← hkp]
    rw [e]
    simpa using this
  have hreachL : ∀ z ∈ L, z ∈ Subgroup.closure {g : S | ∃ p ∈ gp, p.2 = g} := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    exact hyc i (by simpa using hi)
  refine ⟨by rw [card_closure_of_cayley _ L h1 hcl hreachL, hLcard], ?_⟩
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (closure_subset_of_cayley _ L h1 hcl z hz)
  exact ⟨i, by simpa using hi, hy i (by simpa using hi)⟩

end CFSG.LeanEval.Ore.B3B
