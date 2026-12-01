module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Adjoint
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FormInv
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.FormInvIsom
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.QuadPieces
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes

/-!
# O2a, quadratic kind: orbits of adjoint-stable conjugates of a fixed centre

`BLUEPRINT-MSForms.md` §3.  For a quadratic form `Q` with nondegenerate polar form `b`, the
`isomQ Q`-orbits of the `GL`-conjugates `C` of a fixed commutative reduced `Z₀` that are stable
under the `b`-adjoint number at most `8 ^ n`.  Proof idea: transport `Q` by `h` to get
`N_GL(Z₀)`-orbits of quadratic forms `Q'` for which `Z₀` is `*`-stable; decompose `V = ⊕ V_i`
along the primitive idempotents of `Z₀`; `*` permutes the `F_i`; for `i ≠ π i` the pieces are
totally isotropic and perfectly paired (unique up to `C_GL(Z₀)`); for `π i = i` the form on `V_i`
is `Tr ∘ h_i`, with ≤ 2 classes (`FormsWitt.quadratic_two_classes`, and
`witt_extension_quad_char_two` in characteristic 2).

## Main results

* `exists_isomQ_of_formInvQ_eq` : two centres in `ctr2a (isomQ Q)` with the same refined invariant
  `formInvQ` are conjugate under `isomQ Q`.
* `isAdj_self_of_tag_ne_zero` : a primitive idempotent of nonzero tag is self-adjoint.
* `exists_quad_formClassReps` : at most `8 ^ n` form classes for a fixed centre type.
* `quad_stable_orbits` : the orbit bound for the quadratic kind (feeds `ctr2a_orbits_quad`).

Orbit count O2a (`BLUEPRINT-MSForms.md` §3); cf. Aschbacher (1984), Kleidman–Liebeck Ch. 4,
Nikolov–Segal, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- **Same refined invariant ⇒ conjugate under `isomQ Q`.** -/
theorem exists_isomQ_of_formInvQ_eq (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {C₁ C₂ : Subalgebra K (Matrix ι ι K)} (h₁ : IsRedComm C₁) (h₂ : IsRedComm C₂)
    (c₁ : C₁ ∈ ctr2a (isomQ Q)) (c₂ : C₂ ∈ ctr2a (isomQ Q))
    (hinv : formInvQ Q C₁ = formInvQ Q C₂) :
    ∃ g ∈ isomQ Q, conjSet g (C₁ : Set (Matrix ι ι K)) = (C₂ : Set (Matrix ι ι K)) := by
  classical
  set B := QuadraticMap.polarBilin Q with hBdef
  have hnd' : KeyThm.T1.ClassNum.NondegOn B ⊤ := fun u _ h => hnd.1 u fun w => h w trivial
  have hB : IsSymmForm B := ⟨1, symmData_polar Q⟩
  have s₁ := quad_isStarStable Q hnd c₁
  have s₂ := quad_isStarStable Q hnd c₂
  obtain ⟨π₁, hπ₁, ha₁⟩ := exists_star_involution hB hnd' h₁ s₁
  obtain ⟨π₂, hπ₂, ha₂⟩ := exists_star_involution hB hnd' h₂ s₂
  obtain ⟨hk₁, hl₁⟩ := label_star hB hnd' h₁ s₁ hπ₁ ha₁
  obtain ⟨hk₂, hl₂⟩ := label_star hB hnd' h₂ s₂ hπ₂ ha₂
  have lab : ∀ (C : Subalgebra K (Matrix ι ι K)) (π : {e // e ∈ primIdems C} → {e // e ∈ primIdems C}),
      (∀ a, π a = a ↔ idemTag B C a.1 ≠ 0) →
      (∀ a, (idemFieldDim C (π a).1, idemMult (π a).1, idemTag B C (π a).1) =
        (idemFieldDim C a.1, idemMult a.1, idemTag B C a.1)) →
      ∀ a, (idemFieldDim C (π a).1, idemMult (π a).1, quadTag Q C (π a).1) =
        (idemFieldDim C a.1, idemMult a.1, quadTag Q C a.1) := by
    intro C π hk hl a
    have h3 := hl a
    simp only [Prod.mk.injEq] at h3
    obtain ⟨hd, hm, ht⟩ := h3
    by_cases h : π a = a
    · rw [h]
    · have h0 : idemTag B C a.1 = 0 := by
        by_contra h'; exact h ((hk a).2 h')
      have h0' : idemTag B C (π a).1 = 0 := ht.trans h0
      have e1 : quadTag Q C a.1 = (0, 0) := by simp [quadTag, ← hBdef, h0]
      have e2 : quadTag Q C (π a).1 = (0, 0) := by simp [quadTag, ← hBdef, h0']
      rw [e1, e2, hd, hm]
  obtain ⟨φ, hφl, hφπ⟩ := exists_equivariant_equiv (fun x : ℕ × ℕ × (ℕ × ℕ) => x.2.2.1 ≠ 0) π₁ π₂
    hπ₁ hπ₂
    (fun a => (idemFieldDim C₁ a.1, idemMult a.1, quadTag Q C₁ a.1))
    (fun b => (idemFieldDim C₂ b.1, idemMult b.1, quadTag Q C₂ b.1))
    (lab C₁ π₁ hk₁ hl₁) (lab C₂ π₂ hk₂ hl₂)
    (fun a => by simpa [quadTag_fst] using hk₁ a) (fun b => by simpa [quadTag_fst] using hk₂ b)
    (by
      have key : ∀ (C : Subalgebra K (Matrix ι ι K)),
          (Finset.univ : Finset {e // e ∈ primIdems C}).val.map
            (fun a => (idemFieldDim C a.1, idemMult a.1, quadTag Q C a.1)) = formInvQ Q C := by
        intro C
        unfold formInvQ
        calc _ = Multiset.map (fun e : Matrix ι ι K => (idemFieldDim C e, idemMult e, quadTag Q C e))
              (Multiset.map Subtype.val (Finset.univ : Finset {e // e ∈ primIdems C}).val) := by
              rw [Multiset.map_map]; rfl
          _ = _ := by rw [Finset.univ_eq_attach, Finset.attach_val, Multiset.attach_map_val]
      rw [key, key]; exact hinv)
  let α := {e // e ∈ primIdems C₁}
  let idx : α → ℕ := fun a => (Fintype.equivFin α a : ℕ)
  have hidx : Function.Injective idx := fun a b h => (Fintype.equivFin α).injective (Fin.ext h)
  have prim₁ : ∀ a : α, IsPrimIdem C₁ a.1 := fun a => mem_primIdems.1 a.2
  have prim₂ : ∀ b : {e // e ∈ primIdems C₂}, IsPrimIdem C₂ b.1 := fun b => mem_primIdems.1 b.2
  have ho₁ : ∀ a b : α, a ≠ b → (fun a : α => a.1) a * (fun a : α => a.1) b = 0 :=
    fun a b hab => IsPrimIdem.mul_eq_zero h₁ (prim₁ a) (prim₁ b) (fun h => hab (Subtype.ext h))
  have ho₂ : ∀ a b : α, a ≠ b → (fun a : α => (φ a).1) a * (fun a : α => (φ a).1) b = 0 :=
    fun a b hab => IsPrimIdem.mul_eq_zero h₂ (prim₂ _) (prim₂ _)
      (fun h => hab (φ.injective (Subtype.ext h)))
  have hsum₁ : ∑ a : α, (fun a : α => a.1) a = 1 := by
    rw [← sum_primIdems h₁]; exact Finset.sum_coe_sort (primIdems C₁) (fun e => e)
  have hsum₂ : ∑ a : α, (fun a : α => (φ a).1) a = 1 := by
    rw [← sum_primIdems h₂, ← Finset.sum_coe_sort (primIdems C₂) (fun e => e)]
    exact Equiv.sum_comp φ (fun b => b.1)
  have hp : ∀ i : {a : α // IsLeader π₁ idx a}, ∃ g, QPieceIso Q C₁ C₂
      (pieceIdem π₁ (fun a : α => a.1) i) (pieceIdem π₁ (fun a : α => (φ a).1) i) g := by
    rintro ⟨a, -⟩
    have lab := hφl a
    simp only [Prod.mk.injEq] at lab
    obtain ⟨hd, hm, ht⟩ := lab
    by_cases h : π₁ a = a
    · have e1 : pieceIdem π₁ (fun a : α => a.1) a = a.1 := by simp [pieceIdem, h]
      have e2 : pieceIdem π₁ (fun a : α => (φ a).1) a = (φ a).1 := by simp [pieceIdem, h]
      have h2 : π₂ (φ a) = φ a := by rw [← hφπ, h]
      have a1 : IsAdj B a.1 a.1 := by simpa [h] using ha₁ a
      have a2 : IsAdj B (φ a).1 (φ a).1 := by simpa [h2] using ha₂ (φ a)
      rw [e1, e2]
      exact exists_qpieceIso_fixed Q hnd h₁ h₂ c₁ c₂ (prim₁ a) (prim₂ (φ a)) a1 a2 hd.symm
        hm.symm ht.symm
    · have e1 : pieceIdem π₁ (fun a : α => a.1) a = a.1 + (π₁ a).1 := by simp [pieceIdem, h]
      have e2 : pieceIdem π₁ (fun a : α => (φ a).1) a = (φ a).1 + (φ (π₁ a)).1 := by
        simp [pieceIdem, h]
      have a2 : IsAdj B (φ a).1 (φ (π₁ a)).1 := by rw [hφπ]; exact ha₂ (φ a)
      rw [e1, e2]
      exact exists_qpieceIso_pair Q hnd h₁ h₂ c₁ c₂ (prim₁ a) (prim₁ (π₁ a)) (prim₂ (φ a))
        (prim₂ (φ (π₁ a))) (ha₁ a) a2 (fun e => h (Subtype.ext e))
        (fun e => h (φ.injective (Subtype.ext e))) hd.symm hm.symm
  choose g hg using hp
  exact exists_isomQ_of_qpieces Q (I := {a : α // IsLeader π₁ idx a}) h₂.1
    (fun i => pieceIdem π₁ (fun a : α => a.1) i)
    (fun i => pieceIdem π₁ (fun a : α => (φ a).1) i) g
    (fun i => pieceIdem_mem (fun a => (prim₁ a).1) i)
    (fun i => pieceIdem_mul_self hπ₁ (fun a => (prim₁ a).2.2.1) ho₁ i)
    (fun i j hij => pieceIdem_orth hπ₁ hidx ho₁ (fun h => hij (Subtype.ext h)) i.2 j.2)
    ((sum_leaders hπ₁ hidx (fun a : α => a.1)).symm.trans hsum₁)
    (fun i => pieceIdem_adj hπ₁ ha₁ i)
    (fun i => pieceIdem_mem (fun a => (prim₂ (φ a)).1) i)
    (fun i => pieceIdem_mul_self hπ₁ (fun a => (prim₂ (φ a)).2.2.1) ho₂ i)
    (fun i j hij => pieceIdem_orth hπ₁ hidx ho₂ (fun h => hij (Subtype.ext h)) i.2 j.2)
    ((sum_leaders hπ₁ hidx (fun a : α => (φ a).1)).symm.trans hsum₂)
    (fun i => pieceIdem_adj hπ₁ (fun a => by rw [hφπ]; exact ha₂ (φ a)) i) hg

/-- Combinatorial lemma: given at most `4` options `A p` per type `p`, the multisets of triples whose
first two components are a fixed list `l` and whose third component lies in `A (t.1, t.2.1)` lie in a
finite set of size at most `4 ^ l.length`. -/
theorem exists_finset_multiset_opts (A : ℕ × ℕ → Finset (ℕ × ℕ)) (hA : ∀ p, (A p).card ≤ 4)
    (l : List (ℕ × ℕ)) :
    ∃ T : Finset (Multiset (ℕ × ℕ × (ℕ × ℕ))), T.card ≤ 4 ^ l.length ∧
      ∀ M : Multiset (ℕ × ℕ × (ℕ × ℕ)), M.map (fun t => (t.1, t.2.1)) = (l : Multiset (ℕ × ℕ)) →
        (∀ t ∈ M, t.2.2 ∈ A (t.1, t.2.1)) → M ∈ T := by
  induction l with
  | nil =>
    refine ⟨{0}, by simp, ?_⟩
    intro M hM _
    simpa using hM
  | cons a l ih =>
    obtain ⟨T', hc, hT'⟩ := ih
    refine ⟨(A a ×ˢ T').image fun p => ((a.1, a.2, p.1) ::ₘ p.2), ?_, ?_⟩
    · calc _ ≤ (A a ×ˢ T').card := Finset.card_image_le
        _ = (A a).card * T'.card := by simp
        _ ≤ 4 * 4 ^ l.length := Nat.mul_le_mul (hA a) hc
        _ = _ := by rw [List.length_cons]; ring
    · intro M hM hopt
      have ha : a ∈ M.map (fun t => (t.1, t.2.1)) := by rw [hM]; simp
      obtain ⟨t, ht, hta⟩ := Multiset.mem_map.1 ha
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ht
      rw [Multiset.map_cons, hta] at hM
      have hM' : M'.map (fun t => (t.1, t.2.1)) = (l : Multiset (ℕ × ℕ)) := by
        rw [← Multiset.cons_coe] at hM
        exact (Multiset.cons_inj_right _).1 hM
      simp only [Finset.mem_image, Finset.mem_product]
      refine ⟨(t.2.2, M'), ⟨?_, hT' M' hM' (fun s hs => hopt s (Multiset.mem_cons_of_mem hs))⟩, ?_⟩
      · have := hopt t (Multiset.mem_cons_self _ _)
        rwa [show (t.1, t.2.1) = a from hta] at this
      · have : t = (a.1, a.2, t.2.2) := by
          obtain ⟨t1, t2, t3⟩ := t
          obtain ⟨a1, a2⟩ := a
          simp only [Prod.mk.injEq] at hta ⊢
          exact ⟨hta.1, hta.2, trivial⟩
        simp only
        rw [← this]

/-- A self-adjoint primitive idempotent in the sense of the polar adjoint when its tag is
nonzero. -/
theorem isAdj_self_of_tag_ne_zero (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) {C : Subalgebra K (Matrix ι ι K)}
    (hC : IsRedComm C) (c : C ∈ ctr2a (isomQ Q)) {e : Matrix ι ι K} (he : IsPrimIdem C e)
    (ht : idemTag (QuadraticMap.polarBilin Q) C e ≠ 0) : IsAdj (QuadraticMap.polarBilin Q) e e := by
  have hnd' : KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ :=
    fun u _ h => hnd.1 u fun w => h w trivial
  have hB : IsSymmForm (QuadraticMap.polarBilin Q) := ⟨1, symmData_polar Q⟩
  obtain ⟨f, hf, haf⟩ := exists_adj_primIdem hB hnd' hC (quad_isStarStable Q hnd c) he
  have := (idemTag_eq_zero_iff hB hnd' hC (quad_isStarStable Q hnd c) he hf haf)
  have hfe : f = e := by by_contra h; exact ht (this.2 h)
  rwa [hfe] at haf

/-- **Form classes for a fixed centre type, quadratic kind.**  Up to isometries of `Q` on the left
and `N_GL(Z₀)` on the right, the `h ∈ GL` with `h Z₀ h⁻¹ ∈ ctr2a (isomQ Q)` form `≤ 8^n` classes.

The hypothesis `C ∈ ctr2a (isomQ Q)` (not just `*`-stability) is essential in characteristic 2.
Proof: the refined invariant `formInvQ` (`(d, m, quadTag)` over the primitive idempotents of `C`,
where the tag-`1` entries also record `quadClassCount`) takes at most `4^len ≤ 8^n` values
(`exists_finset_multiset_opts`, using `quad_fixed_two_values`), and equal `formInvQ` implies
`isomQ Q`-conjugacy (`exists_isomQ_of_formInvQ_eq`, from `exists_qpieceIso_pair`,
`exists_qpieceIso_fixed` and the gluing `exists_isomQ_of_qpieces`).  See `QuadPieces.lean` for the
sketches of the three piece lemmas. -/
theorem exists_quad_formClassReps (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {Z₀ : Subalgebra K (Matrix ι ι K)} (hZ₀ : IsRedComm Z₀) :
    ∃ P : Set (GL ι K), Nat.card P ≤ 8 ^ Fintype.card ι ∧
      ∀ (h : GL ι K) (C : Subalgebra K (Matrix ι ι K)),
        (C : Set (Matrix ι ι K)) = conjSet h Z₀ → C ∈ ctr2a (isomQ Q) →
        ∃ k ∈ P, ∃ g ∈ isomQ Q, ∃ m : GL ι K,
          (Z₀ : Set (Matrix ι ι K)) = conjSet m Z₀ ∧ h = g * k * m := by
  classical
  choose Cof hCof using fun h : GL ι K => exists_subalgebra_conjSet h Z₀
  -- finiteness of the possible refined tags
  choose z₀ z₁ hz using fun p : ℕ × ℕ => quad_fixed_class_two_values Q hnd p.1 p.2
  let A : ℕ × ℕ → Finset (ℕ × ℕ) := fun p => {(0, 0), (2, 0), (1, z₀ p), (1, z₁ p)}
  have hA : ∀ p, (A p).card ≤ 4 := fun p => Finset.card_le_four
  obtain ⟨T, hTc, hT⟩ := exists_finset_multiset_opts A hA (pairInv Z₀).toList
  have hlen : (pairInv Z₀).toList.length ≤ Fintype.card ι := by
    rw [Multiset.length_toList]
    unfold pairInv
    rw [Multiset.card_map]
    exact card_prim_le hZ₀
  have hTmem : ∀ (h : GL ι K) (C : Subalgebra K (Matrix ι ι K)),
      (C : Set (Matrix ι ι K)) = conjSet h Z₀ → C ∈ ctr2a (isomQ Q) → formInvQ Q C ∈ T := by
    intro h C hC hc
    have hCeq : C = Z₀.map (conjAlgHom h) :=
      SetLike.coe_injective (by rw [hC, Subalgebra.coe_map]; rfl)
    have hR : IsRedComm C := IsRedComm.of_conj hZ₀ hC
    apply hT _ _
    · intro t ht
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 ht
      have hpe := mem_primIdems.1 he
      simp only
      by_cases h0 : idemTag (QuadraticMap.polarBilin Q) C e = 0
      · simp [A, quadTag, h0]
      · have hadj := isAdj_self_of_tag_ne_zero Q hnd hR hc hpe h0
        by_cases h1 : idemTag (QuadraticMap.polarBilin Q) C e = 1
        · have := hz (idemFieldDim C e, idemMult e) C hR hc e hpe hadj h1 rfl rfl
          simp only [A, quadTag, h1, if_true, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, true_and]
          tauto
        · have h2 : idemTag (QuadraticMap.polarBilin Q) C e = 2 := by
            have := idemTag_lt (QuadraticMap.polarBilin Q) C e
            omega
          simp [A, quadTag, h2]
    · rw [Multiset.coe_toList, map_formInvQ, hCeq, pairInv_map]
  let S : Set (GL ι K) := {h | Cof h ∈ ctr2a (isomQ Q)}
  let rep : Multiset (ℕ × ℕ × (ℕ × ℕ)) → GL ι K := fun t =>
    if ht : ∃ h ∈ S, formInvQ Q (Cof h) = t then ht.choose else 1
  refine ⟨rep '' (T : Set _), ?_, ?_⟩
  · refine le_trans ?_ (hTc.trans ?_)
    · rw [Nat.card_coe_set_eq]
      exact (Set.ncard_image_le (Finset.finite_toSet T)).trans (by rw [Set.ncard_coe_finset])
    · exact (Nat.pow_le_pow_right (by norm_num) hlen).trans (Nat.pow_le_pow_left (by norm_num) _)
  · intro h C hC hs
    have hCe : C = Cof h := SetLike.coe_injective (hC.trans (hCof h).symm)
    rw [hCe] at hs
    have hex : ∃ h' ∈ S, formInvQ Q (Cof h') = formInvQ Q (Cof h) := ⟨h, hs, rfl⟩
    have hrep : rep (formInvQ Q (Cof h)) ∈ S ∧
        formInvQ Q (Cof (rep (formInvQ Q (Cof h)))) = formInvQ Q (Cof h) := by
      simp only [rep, dif_pos hex]; exact hex.choose_spec
    refine ⟨rep (formInvQ Q (Cof h)), ⟨_, hTmem h _ (hCof h) hs, rfl⟩, ?_⟩
    obtain ⟨hk, hkinv⟩ := hrep
    set k := rep (formInvQ Q (Cof h))
    have hR1 : IsRedComm (Cof k) := IsRedComm.of_conj hZ₀ (hCof k)
    have hR2 : IsRedComm (Cof h) := IsRedComm.of_conj hZ₀ (hCof h)
    obtain ⟨g, hg, hgC⟩ := exists_isomQ_of_formInvQ_eq Q hnd hR1 hR2 hk hs hkinv
    refine ⟨g, hg, (g * k)⁻¹ * h, ?_, by simp [mul_assoc]⟩
    have h1 : conjSet (g * k) (Z₀ : Set (Matrix ι ι K)) = conjSet h Z₀ := by
      rw [conjSet_mul, ← hCof k, hgC, hCof h]
    calc (Z₀ : Set (Matrix ι ι K)) = conjSet ((g * k)⁻¹ * (g * k)) Z₀ := by
          rw [inv_mul_cancel, conjSet_one]
      _ = conjSet ((g * k)⁻¹ * h) Z₀ := by
          rw [conjSet_mul, h1, ← conjSet_mul]

/-- **Orbits of the `GL`-conjugates of a fixed centre lying in `ctr2a (isomQ Q)`, quadratic
kind**: at most `8 ^ n` `isomQ Q`-orbits. -/
theorem quad_stable_orbits (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {Z₀ : Subalgebra K (Matrix ι ι K)} (hZ₀ : IsRedComm Z₀) :
    AlgOrbitBound (isomQ Q) {C ∈ ctr2a (isomQ Q) | GLConj Z₀ C} (8 ^ Fintype.card ι) := by
  classical
  obtain ⟨P, hP, hcl⟩ := exists_quad_formClassReps Q hnd hZ₀
  let f : P → Subalgebra K (Matrix ι ι K) := fun k =>
    if hk : ∃ C' : Subalgebra K (Matrix ι ι K), (C' : Set (Matrix ι ι K)) = conjSet k.1 Z₀
    then hk.choose else ⊥
  refine ⟨Set.range f, ?_, ?_⟩
  · refine le_trans ?_ hP
    rw [Nat.card_coe_set_eq]
    haveI : Finite P := Finite.of_injective (fun k : P => k.1) Subtype.val_injective
    have := Set.ncard_image_le (f := f) (Set.toFinite (Set.univ : Set P))
    rw [← Set.image_univ]
    refine this.trans ?_
    rw [Set.ncard_univ]
  · rintro C ⟨hC, h, hh⟩
    obtain ⟨k, hk, g, hg, m, hm, hgkm⟩ := hcl h _ hh hC
    refine ⟨f ⟨k, hk⟩, ⟨_, rfl⟩, g, hg, ?_⟩
    have hex := exists_subalgebra_conjSet k Z₀
    have hfk : (f ⟨k, hk⟩ : Set (Matrix ι ι K)) = conjSet k Z₀ := by
      simp only [f, dif_pos hex]; exact hex.choose_spec
    rw [hfk, hh, hgkm, conjSet_mul, conjSet_mul, ← hm]
    rfl

end NikolovSegal.MS.Forms
