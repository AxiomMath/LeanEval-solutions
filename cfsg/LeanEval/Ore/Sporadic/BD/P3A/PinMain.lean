module

public import LeanEval.Ore.Sporadic.BD.P3A.Pin
public import LeanEval.Ore.Sporadic.BD.P3A.Psi
public import CFSG.Sporadic.Bridge.Fi22Surj
import all TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation

/-!
# P3A: the identification `χ : Q′ ≃* fi22P` sending a Fi22-pair in `Shat` to a Fi22-pair of permutations
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem pres_group_data {v w : CVert} (hw : w ∈ sphereThree v) :
    ∃ ε : (TauCeti.Sporadic.fi22Presentation).Group ≃* ↥(cnGroup v w),
      IsSimpleGroup (TauCeti.Sporadic.fi22Presentation).Group := by
  obtain ⟨e1⟩ := native_three_transposition_group_nonempty_mulEquiv_Fi22 hw
  obtain ⟨e2⟩ := CFSG.Sporadic.Bridge.Fi22.nonempty_mulEquiv
  have ε : (TauCeti.Sporadic.fi22Presentation).Group ≃* ↥(cnGroup v w) := e2.symm.trans e1.symm
  refine ⟨ε, ?_⟩
  haveI := (native_three_transposition_group_simple v w hw).1
  exact MulEquiv.isSimpleGroup ε

theorem img2_coe {G : Type*} [Group G] (K : Subgroup G) (x y : K) (i : ℕ) :
    ((img2 x y i : K) : G) = img2 (x : G) (y : G) i := by
  unfold img2; split <;> rfl

theorem wordProd_coe {G : Type*} [Group G] (K : Subgroup G) (x y : K) (u : List (ℕ × Bool)) :
    ((wordProd (img2 x y) u : K) : G) = wordProd (img2 (x : G) (y : G)) u := by
  rw [coe_wordProd]; simp only [img2_coe]

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem exists_chi_pair {v w : CVert} (hw : w ∈ sphereThree v) (A B : Shat)
    (hAQ : A ∈ vStab v ⊓ vStab w) (hBQ : B ∈ vStab v ⊓ vStab w)
    (hrS : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters, wordProd (img2 A B) r = 1)
    (hA1 : A ≠ 1) (a b : Equiv.Perm (Fin 3510)) (haR : a ∈ fi22R) (hbR : b ∈ fi22R)
    (hrP : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters, wordProd (img2 a b) r = 1)
    (ha1 : a ≠ 1) :
    ∃ χ : ↥(cnGroup v w) ≃* ↥fi22P,
      (∀ u : List (ℕ × Bool), (∀ l ∈ u, l.1 < 2) → ∃ h1 h2,
        χ ⟨wordProd (img2 A B) u, h1⟩ = ⟨wordProd (img2 a b) u, h2⟩) ∧
      (∀ g : ↥fi22P, (g : Equiv.Perm (Fin 3510)) ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3510)))) := by
  classical
  obtain ⟨ε, hsimp⟩ := pres_group_data hw
  haveI := hsimp
  haveI : Finite (TauCeti.Sporadic.fi22Presentation).Group := Finite.of_equiv _ ε.symm.toEquiv
  have hP2 := CFSG.Sporadic.Bridge.Fi22.generatorCount_eq
  have hcomm := (native_three_transposition_group_simple v w hw).2.2.2.1
  have hcardcn := (native_three_transposition_group_simple v w hw).2.2.1
  have hperf : ⁅(⊤ : Subgroup (TauCeti.Sporadic.fi22Presentation).Group),
      (⊤ : Subgroup (TauCeti.Sporadic.fi22Presentation).Group)⁆ = ⊤ := by
    have h := Subgroup.map_commutator (⊤ : Subgroup ↥(cnGroup v w)) ⊤ ε.symm.toMonoidHom
    rw [Subgroup.map_top_of_surjective _ ε.symm.surjective] at h
    have hc : ⁅(⊤ : Subgroup ↥(cnGroup v w)), ⊤⁆ = ⊤ := hcomm
    rw [hc, Subgroup.map_top_of_surjective _ ε.symm.surjective] at h
    exact h.symm
  have hcardP : Nat.card (TauCeti.Sporadic.fi22Presentation).Group = 64561751654400 := by
    rw [Nat.card_congr ε.toEquiv, hcardcn]
  obtain ⟨θ₀, -, hTT⟩ := native_order_three_common_neighbor_three_transposition_group
  obtain ⟨h1, h2, -⟩ := hTT v w hw
  haveI : ((cnGroup v w).subgroupOf (vStab v ⊓ vStab w)).Normal := h2
  have hQc := (native_order_three_common_neighbors_exact_3510.1 v w hw).2.2.2.2.2
  -- the B side
  let N1 := (cnGroup v w).subgroupOf (vStab v ⊓ vStab w)
  have hN1 : Nat.card N1 = 64561751654400 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h1).toEquiv, hcardcn]
  have hi1 : Nat.card ↥(vStab v ⊓ vStab w) = 2 * Nat.card N1 := by
    rw [hQc, hN1]
  let x1 : ↥(vStab v ⊓ vStab w) := ⟨A, hAQ⟩
  let y1 : ↥(vStab v ⊓ vStab w) := ⟨B, hBQ⟩
  have hr1 : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters, wordProd (img2 x1 y1) r = 1 :=
    fun r hr => Subtype.ext (by rw [wordProd_coe]; exact hrS r hr)
  have hx1 : x1 ≠ 1 := fun h => hA1 (congrArg Subtype.val h)
  obtain ⟨e1, he1, hcl1⟩ := pair_iso hP2 hperf N1 hi1 (hN1.trans hcardP.symm) x1 y1 hr1 hx1
  -- the permutation side
  haveI hn2 : (fi22P.subgroupOf fi22R).Normal := fi22R_semidirect.1
  let N2 := fi22P.subgroupOf fi22R
  have hN2 : Nat.card N2 = 64561751654400 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe fi22P_le_R).toEquiv, card_fi22P]
  have hi2 : Nat.card ↥fi22R = 2 * Nat.card N2 := by
    rw [card_fi22R, hN2]
  let x2 : ↥fi22R := ⟨a, haR⟩
  let y2 : ↥fi22R := ⟨b, hbR⟩
  have hr2 : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters, wordProd (img2 x2 y2) r = 1 :=
    fun r hr => Subtype.ext (by rw [wordProd_coe]; exact hrP r hr)
  have hx2 : x2 ≠ 1 := fun h => ha1 (congrArg Subtype.val h)
  obtain ⟨e2, he2, hcl2⟩ := pair_iso hP2 hperf N2 hi2 (hN2.trans hcardP.symm) x2 y2 hr2 hx2
  let χ : ↥(cnGroup v w) ≃* ↥fi22P :=
    (Subgroup.subgroupOfEquivOfLe h1).symm.trans
      ((e1.symm.trans e2).trans (Subgroup.subgroupOfEquivOfLe fi22P_le_R))
  refine ⟨χ, fun u hu => ?_, fun g => ?_⟩
  · have hpu : presHom (TauCeti.Sporadic.fi22Presentation) (img2 x1 y1) hr1
        (wordProd (presGen (TauCeti.Sporadic.fi22Presentation)) u) = wordProd (img2 x1 y1) u :=
      presHom_wordProd _ _ _ u (fun l hl => by rw [hP2]; exact hu l hl)
    have hpu2 : presHom (TauCeti.Sporadic.fi22Presentation) (img2 x2 y2) hr2
        (wordProd (presGen (TauCeti.Sporadic.fi22Presentation)) u) = wordProd (img2 x2 y2) u :=
      presHom_wordProd _ _ _ u (fun l hl => by rw [hP2]; exact hu l hl)
    have a1 : (((e1 (wordProd (presGen (TauCeti.Sporadic.fi22Presentation)) u) : N1) :
        ↥(vStab v ⊓ vStab w)) : Shat) = wordProd (img2 A B) u := by
      rw [he1, hpu, wordProd_coe]
    have a2 : (((e2 (wordProd (presGen (TauCeti.Sporadic.fi22Presentation)) u) : N2) :
        ↥fi22R) : Equiv.Perm (Fin 3510)) = wordProd (img2 a b) u := by
      rw [he2, hpu2, wordProd_coe]
    have m1 : wordProd (img2 A B) u ∈ cnGroup v w := by
      rw [← a1]
      exact Subgroup.mem_subgroupOf.1 (e1 _).2
    have m2 : wordProd (img2 a b) u ∈ fi22P := by
      rw [← a2]
      exact Subgroup.mem_subgroupOf.1 (e2 _).2
    refine ⟨m1, m2, ?_⟩
    have hk : (Subgroup.subgroupOfEquivOfLe h1).symm ⟨wordProd (img2 A B) u, m1⟩ =
        e1 (wordProd (presGen (TauCeti.Sporadic.fi22Presentation)) u) :=
      Subtype.ext (Subtype.ext a1.symm)
    show Subgroup.subgroupOfEquivOfLe fi22P_le_R
      (e2 (e1.symm ((Subgroup.subgroupOfEquivOfLe h1).symm ⟨wordProd (img2 A B) u, m1⟩))) = _
    rw [hk, MulEquiv.symm_apply_apply]
    exact Subtype.ext a2
  · have hg : (⟨(g : Equiv.Perm (Fin 3510)), fi22P_le_R g.2⟩ : ↥fi22R) ∈ fi22P.subgroupOf fi22R :=
      Subgroup.mem_subgroupOf.2 g.2
    have := hcl2 ⟨_, hg⟩
    have h3 := (MonoidHom.map_closure fi22R.subtype ({x2, y2} : Set ↥fi22R)) ▸
      (Subgroup.mem_map_of_mem fi22R.subtype this)
    simpa [Set.image_pair, x2, y2] using h3

theorem wordProd_img2_zero {G : Type*} [Group G] (x y : G) : wordProd (img2 x y) [(0, true)] = x := by
  simp [wordProd, img2]

theorem wordProd_img2_one {G : Type*} [Group G] (x y : G) : wordProd (img2 x y) [(1, true)] = y := by
  simp [wordProd, img2]

/-- `Ψ` (for the identification `χ` pinned by the pair `(A,B)`) sends `X` to `x` as soon as `X` and `x`
conjugate `(A,B)`, `(a,b)` by the same words. -/
theorem pin_of_chi {v w : CVert} (hw : w ∈ sphereThree v) (A B : Shat)
    (a b : Equiv.Perm (Fin 3510))
    (χ : ↥(cnGroup v w) ≃* ↥fi22P)
    (hχw : ∀ u : List (ℕ × Bool), (∀ l ∈ u, l.1 < 2) → ∃ h1 h2,
        χ ⟨wordProd (img2 A B) u, h1⟩ = ⟨wordProd (img2 a b) u, h2⟩)
    (hχc : ∀ g : ↥fi22P, (g : Equiv.Perm (Fin 3510)) ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3510))))
    (Ψ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R)
    (hchar : ∀ (q : ↥(vStab v ⊓ vStab w)) (a' : ↥(cnGroup v w)),
          ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) * (χ a' : Equiv.Perm (Fin 3510)) *
              ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510))⁻¹ =
            (χ ⟨(q : Shat) * a' * (q : Shat)⁻¹, cn_conj_mem hw q a'⟩ : Equiv.Perm (Fin 3510)))
    (X : Shat) (hXQ : X ∈ vStab v ⊓ vStab w) (x : Equiv.Perm (Fin 3510)) (hxR : x ∈ fi22R)
    (uA uB : List (ℕ × Bool)) (huA : ∀ l ∈ uA, l.1 < 2) (huB : ∀ l ∈ uB, l.1 < 2)
    (hXA : X * A * X⁻¹ = wordProd (img2 A B) uA) (hXB : X * B * X⁻¹ = wordProd (img2 A B) uB)
    (hxa : x * a * x⁻¹ = wordProd (img2 a b) uA) (hxb : x * b * x⁻¹ = wordProd (img2 a b) uB) :
    Ψ ⟨X, hXQ⟩ = ⟨x, hxR⟩ := by
  have hAcn : A ∈ cnGroup v w := by
    obtain ⟨m1, -, -⟩ := hχw [(0, true)] (by simp)
    simpa [wordProd_img2_zero] using m1
  have hBcn : B ∈ cnGroup v w := by
    obtain ⟨m1, -, -⟩ := hχw [(1, true)] (by simp)
    simpa [wordProd_img2_one] using m1
  have haP : a ∈ fi22P := by
    obtain ⟨-, m2, -⟩ := hχw [(0, true)] (by simp)
    simpa [wordProd_img2_zero] using m2
  have hbP : b ∈ fi22P := by
    obtain ⟨-, m2, -⟩ := hχw [(1, true)] (by simp)
    simpa [wordProd_img2_one] using m2
  have hχA : χ ⟨A, hAcn⟩ = ⟨a, haP⟩ := by
    obtain ⟨m1, m2, h⟩ := hχw [(0, true)] (by simp)
    have e1 : (⟨A, hAcn⟩ : ↥(cnGroup v w)) = ⟨wordProd (img2 A B) [(0, true)], m1⟩ :=
      Subtype.ext (wordProd_img2_zero A B).symm
    rw [e1, h]; exact Subtype.ext (wordProd_img2_zero a b)
  have hχB : χ ⟨B, hBcn⟩ = ⟨b, hbP⟩ := by
    obtain ⟨m1, m2, h⟩ := hχw [(1, true)] (by simp)
    have e1 : (⟨B, hBcn⟩ : ↥(cnGroup v w)) = ⟨wordProd (img2 A B) [(1, true)], m1⟩ :=
      Subtype.ext (wordProd_img2_one A B).symm
    rw [e1, h]; exact Subtype.ext (wordProd_img2_one a b)
  have hgen : Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3510))) = fi22P := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact haP
      · exact hbP
    · intro g hg
      exact hχc ⟨g, hg⟩
  have key : ∀ (g : Shat) (hg : g ∈ cnGroup v w) (p : Equiv.Perm (Fin 3510)) (hp : p ∈ fi22P),
      χ ⟨g, hg⟩ = ⟨p, hp⟩ → ∀ (Y : ↥(vStab v ⊓ vStab w)),
      ((Ψ Y : ↥fi22R) : Equiv.Perm (Fin 3510)) * p * ((Ψ Y : ↥fi22R) : Equiv.Perm (Fin 3510))⁻¹ =
        (χ ⟨(Y : Shat) * g * (Y : Shat)⁻¹, cn_conj_mem hw Y ⟨g, hg⟩⟩ : Equiv.Perm (Fin 3510)) := by
    intro g hg p hp h Y
    have := hchar Y ⟨g, hg⟩
    rw [h] at this
    exact this
  have step : ∀ (g : Shat) (hg : g ∈ cnGroup v w) (p : Equiv.Perm (Fin 3510)) (hp : p ∈ fi22P),
      χ ⟨g, hg⟩ = ⟨p, hp⟩ → ∀ (u : List (ℕ × Bool)), (∀ l ∈ u, l.1 < 2) →
      X * g * X⁻¹ = wordProd (img2 A B) u → x * p * x⁻¹ = wordProd (img2 a b) u →
      ((Ψ ⟨X, hXQ⟩ : ↥fi22R) : Equiv.Perm (Fin 3510)) * p *
        ((Ψ ⟨X, hXQ⟩ : ↥fi22R) : Equiv.Perm (Fin 3510))⁻¹ = x * p * x⁻¹ := by
    intro g hg p hp h u hu hXg hxp
    have h1 := key g hg p hp h ⟨X, hXQ⟩
    obtain ⟨m1, m2, hχu⟩ := hχw u hu
    have e : (⟨X * g * X⁻¹, by rw [hXg]; exact m1⟩ : ↥(cnGroup v w)) =
        ⟨wordProd (img2 A B) u, m1⟩ := Subtype.ext hXg
    have h2 : χ ⟨X * g * X⁻¹, by rw [hXg]; exact m1⟩ = ⟨wordProd (img2 a b) u, m2⟩ := by
      rw [e]; exact hχu
    calc _ = ((χ ⟨X * g * X⁻¹, by rw [hXg]; exact m1⟩ : ↥fi22P) : Equiv.Perm (Fin 3510)) := h1
      _ = wordProd (img2 a b) u := congrArg Subtype.val h2
      _ = x * p * x⁻¹ := hxp.symm
  exact eq_of_conj_gens hgen _ _
    (step A hAcn a haP hχA uA huA hXA hxa)
    (step B hBcn b hbP hχB uB huB hXB hxb)

end CFSG.HardMathSupport.Dickson.I271
