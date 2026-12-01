module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Gens.fpp.Clifford

/-! # Clifford theory for elementary abelian minimal normal subgroups

Translation of `Clifford.lean` to subgroups of a finite group: an abelian minimal normal subgroup
`N` of exponent `p` is an irreducible `𝔽_p[G]`-module `Vec`, and decompositions of `Vec` into
isotypic components for a normal subgroup `M` give decompositions of `N`. -/

@[expose] public section

namespace NikolovSegal.RelComm.Clifford

universe u

variable {G : Type u} [Group G]

/-- An abelian minimal normal subgroup is of prime exponent. -/
theorem exists_prime_exponent [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hc : ∀ a b : N, a * b = b * a) : ∃ p : ℕ, p.Prime ∧ ∀ x : N, x ^ p = 1 := by
  have hcard : Nat.card N ≠ 1 := fun h => hN (Subgroup.card_eq_one.1 h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpd
  obtain ⟨H, hH⟩ : ∃ H : Subgroup G, ∀ g, g ∈ H ↔ g ∈ N ∧ g ^ p = 1 :=
    ⟨{ carrier := {g | g ∈ N ∧ g ^ p = 1}
       one_mem' := ⟨N.one_mem, one_pow _⟩
       mul_mem' := fun {a b} ha hb => ⟨N.mul_mem ha.1 hb.1, by
         rw [(show Commute a b from by
           have := hc ⟨a, ha.1⟩ ⟨b, hb.1⟩
           exact congrArg Subtype.val this).mul_pow, ha.2, hb.2, one_mul]⟩
       inv_mem' := fun {a} ha => ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ },
     fun g => Iff.rfl⟩
  have hHn : H.Normal := ⟨fun a ha g => by
    rw [hH] at ha ⊢
    refine ⟨Subgroup.Normal.conj_mem inferInstance a ha.1 g, ?_⟩
    rw [conj_pow, ha.2]; simp⟩
  have hxH : (x : G) ∈ H := by
    rw [hH]
    refine ⟨x.2, ?_⟩
    have := pow_orderOf_eq_one x
    rw [hx] at this
    exact congrArg Subtype.val this
  rcases hmin H hHn (fun g hg => ((hH g).1 hg).1) with h | h
  · exfalso
    have : (x : G) = 1 := by simpa [h] using hxH
    have hx1 : x = 1 := Subtype.ext this
    rw [hx1, orderOf_one] at hx
    exact hp.one_lt.ne hx
  · refine ⟨p, hp, fun y => ?_⟩
    have : (y : G) ∈ H := h ▸ y.2
    exact Subtype.ext ((hH _).1 this).2


section Vec

variable (N : Subgroup G) [N.Normal] (p : ℕ) [Fact p.Prime] (hc : ∀ a b : N, a * b = b * a)
  (hp : ∀ x : N, x ^ p = 1)

/-- An abelian normal subgroup of exponent `p`, written additively. -/
def Vec (N : Subgroup G) (p : ℕ) (_hc : ∀ a b : N, a * b = b * a) (_hp : ∀ x : N, x ^ p = 1) :
    Type u := Additive N

instance : AddCommGroup (Vec N p hc hp) :=
  letI : CommGroup N := { (inferInstance : Group N) with mul_comm := hc }
  inferInstanceAs (AddCommGroup (Additive N))

theorem Vec.add_def (a b : Vec N p hc hp) :
    Additive.toMul (a + b) = Additive.toMul a * Additive.toMul b := rfl

instance : Module (ZMod p) (Vec N p hc hp) :=
  AddCommGroup.zmodModule (n := p) fun x => by
    apply Additive.toMul.injective
    change Additive.toMul x ^ p = 1
    exact hp _

/-- Conjugation by `g` on `N`, as an additive map of `Vec`. -/
noncomputable def conjAdd (g : G) : Vec N p hc hp →+ Vec N p hc hp :=
  AddMonoidHom.mk' (fun v => (Additive.ofMul (MulAut.conjNormal g (Additive.toMul v)) :
    Vec N p hc hp)) (fun a b => by
    apply Additive.toMul.injective
    change MulAut.conjNormal g (Additive.toMul a * Additive.toMul b) =
      MulAut.conjNormal g (Additive.toMul a) * MulAut.conjNormal g (Additive.toMul b)
    exact map_mul _ _ _)

/-- The conjugation representation of `G` on `N`. -/
noncomputable def rep : Representation (ZMod p) G (Vec N p hc hp) where
  toFun g := (conjAdd N p hc hp g).toZModLinearMap p
  map_one' := LinearMap.ext fun v => by
    apply Additive.toMul.injective
    change MulAut.conjNormal (1 : G) (Additive.toMul v) = Additive.toMul v
    simp
  map_mul' g h := LinearMap.ext fun v => by
    apply Additive.toMul.injective
    change MulAut.conjNormal (g * h) (Additive.toMul v) =
      MulAut.conjNormal g (MulAut.conjNormal h (Additive.toMul v))
    simp

theorem rep_val (g : G) (v : Vec N p hc hp) :
    ((Additive.toMul (rep N p hc hp g v) : N) : G) = g * ((Additive.toMul v : N) : G) * g⁻¹ :=
  rfl

/-- The subgroup of `G` (inside `N`) corresponding to a subspace of `Vec`. -/
def toSub (W : Submodule (ZMod p) (Vec N p hc hp)) : Subgroup G where
  carrier := {x | ∃ h : x ∈ N, (Additive.ofMul (⟨x, h⟩ : N) : Vec N p hc hp) ∈ W}
  one_mem' := ⟨N.one_mem, W.zero_mem⟩
  mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨N.mul_mem ha hb, W.add_mem ha' hb'⟩
  inv_mem' := fun {a} ⟨ha, ha'⟩ => ⟨N.inv_mem ha, W.neg_mem ha'⟩

variable {N p hc hp}

theorem mem_toSub {W : Submodule (ZMod p) (Vec N p hc hp)} {x : G} :
    x ∈ toSub N p hc hp W ↔ ∃ h : x ∈ N, (Additive.ofMul (⟨x, h⟩ : N) : Vec N p hc hp) ∈ W :=
  Iff.rfl

theorem toSub_le (W : Submodule (ZMod p) (Vec N p hc hp)) : toSub N p hc hp W ≤ N :=
  fun _ hx => hx.1

theorem toSub_ne_bot {W : Submodule (ZMod p) (Vec N p hc hp)} (hW : W ≠ ⊥) :
    toSub N p hc hp W ≠ ⊥ := by
  intro h
  apply hW
  rw [eq_bot_iff]
  intro w hw
  have hx : ((Additive.toMul w : N) : G) ∈ toSub N p hc hp W := ⟨(Additive.toMul w).2, hw⟩
  rw [h, Subgroup.mem_bot] at hx
  have : Additive.toMul w = 1 := Subtype.ext hx
  have : w = 0 := Additive.toMul.injective this
  simp [this]

theorem card_toSub (W : Submodule (ZMod p) (Vec N p hc hp)) :
    Nat.card (toSub N p hc hp W) = Nat.card W :=
  Nat.card_congr
    { toFun := fun x => ⟨Additive.ofMul (⟨x.1, x.2.1⟩ : N), x.2.2⟩
      invFun := fun w => ⟨((Additive.toMul (w : Vec N p hc hp) : N) : G),
        (Additive.toMul (w : Vec N p hc hp)).2, w.2⟩
      left_inv := fun x => rfl
      right_inv := fun w => rfl }

theorem card_vec : Nat.card (Vec N p hc hp) = Nat.card N :=
  (Nat.card_congr (Additive.toMul : Vec N p hc hp ≃ N))

theorem iSup_toSub {ι : Type*} (W : ι → Submodule (ZMod p) (Vec N p hc hp))
    (h : ⨆ i, W i = ⊤) : ⨆ i, toSub N p hc hp (W i) = N := by
  refine le_antisymm (iSup_le fun i => toSub_le _) fun x hx => ?_
  have hmem : (Additive.ofMul (⟨x, hx⟩ : N) : Vec N p hc hp) ∈
      (⨆ i, W i : Submodule (ZMod p) (Vec N p hc hp)) := by
    rw [h]; trivial
  have key : ∀ w : Vec N p hc hp, w ∈ (⨆ i, W i : Submodule (ZMod p) (Vec N p hc hp)) → ((Additive.toMul w : N) : G) ∈ ⨆ i, toSub N p hc hp (W i) := by
    intro w hw
    refine Submodule.iSup_induction W (motive := fun w =>
      ((Additive.toMul w : N) : G) ∈ ⨆ i, toSub N p hc hp (W i)) hw ?_ ?_ ?_
    · intro i w hw
      exact Subgroup.mem_iSup_of_mem i ⟨(Additive.toMul w).2, hw⟩
    · exact one_mem _
    · intro a b ha hb
      exact mul_mem ha hb
  exact key _ hmem

theorem map_conj_toSub (W W' : Submodule (ZMod p) (Vec N p hc hp)) (g : G)
    (h : W.map (rep N p hc hp g) = W') :
    (toSub N p hc hp W).map (MulAut.conj g).toMonoidHom = toSub N p hc hp W' := by
  subst h
  ext y
  constructor
  · rintro ⟨x, ⟨hxN, hxW⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact Subgroup.Normal.conj_mem inferInstance x hxN g
    · exact ⟨_, hxW, rfl⟩
  · rintro ⟨hyN, w, hw, hwy⟩
    refine ⟨g⁻¹ * y * g, ⟨?_, ?_⟩, by simp [MulAut.conj_apply]; group⟩
    · simpa using Subgroup.Normal.conj_mem inferInstance y hyN g⁻¹
    · have hv := congrArg (fun z : Vec N p hc hp => ((Additive.toMul z : N) : G)) hwy
      simp only [rep_val] at hv
      have hw' : w = (Additive.ofMul (⟨g⁻¹ * y * g, by
          simpa using Subgroup.Normal.conj_mem inferInstance y hyN g⁻¹⟩ : N) :
          Vec N p hc hp) := by
        apply Additive.toMul.injective
        apply Subtype.ext
        change ((Additive.toMul w : N) : G) = g⁻¹ * y * g
        simp only [toMul_ofMul] at hv
        rw [← hv]; group
      exact hw' ▸ hw

theorem vec_nontrivial (hN : N ≠ ⊥) : Nontrivial (Vec N p hc hp) := by
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN
  exact ⟨⟨0, Additive.ofMul x, fun h => hx (Additive.ofMul.injective h.symm)⟩⟩

theorem rep_irreducible (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    (rep N p hc hp).IsIrreducible := by
  haveI := vec_nontrivial (hc := hc) (hp := hp) hN
  haveI : Nontrivial (Subrepresentation (rep N p hc hp)) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Vec N p hc hp)
    refine ⟨⟨⊥, ⊤, fun h => hv ?_⟩⟩
    have : v ∈ (⊤ : Subrepresentation (rep N p hc hp)) := trivial
    rw [← h] at this
    exact this
  refine { eq_bot_or_eq_top := fun T => ?_ }
  have hHn : (toSub N p hc hp T.toSubmodule).Normal := ⟨fun a ha g => by
    obtain ⟨haN, haT⟩ := ha
    exact ⟨Subgroup.Normal.conj_mem inferInstance a haN g,
      T.apply_mem_toSubmodule g haT⟩⟩
  rcases hmin _ hHn (toSub_le _) with h | h
  · left
    refine le_bot_iff.1 fun w hw => ?_
    have hx : ((Additive.toMul w : N) : G) ∈ toSub N p hc hp T.toSubmodule :=
      ⟨(Additive.toMul w).2, hw⟩
    rw [h, Subgroup.mem_bot] at hx
    have : w = 0 := Additive.toMul.injective (Subtype.ext hx)
    subst this
    exact Submodule.zero_mem (⊥ : Subrepresentation (rep N p hc hp)).toSubmodule
  · right
    refine eq_top_iff.2 fun w _ => ?_
    have hx : ((Additive.toMul w : N) : G) ∈ toSub N p hc hp T.toSubmodule := by
      rw [h]; exact (Additive.toMul w).2
    exact hx.2

end Vec

/-- **Clifford** (NS12, end of "Primitive modules"), group-theoretic form: `N` an abelian minimal
normal subgroup with no decomposition into `n ≥ 2` conjugate-permuted pieces, `M ⊴ G`, `S ⊴ M`
not centralizing `N`.  Then `C_N(S) = 1`. -/
theorem clifford_core [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hab : ⁅N, N⁆ = ⊥)
    (hprim : ∀ (n : ℕ) (V : Fin n → Subgroup G), 2 ≤ n → ¬ ((∀ i, V i ≤ N) ∧ (∀ i, V i ≠ ⊥) ∧
      (⨆ i, V i) = N ∧ Nat.card N = ∏ i, Nat.card (V i) ∧
      ∀ (x : G) (i : Fin n), ∃ j, (V i).map (MulAut.conj x).toMonoidHom = V j))
    (M S : Subgroup G) [M.Normal] (hSM : S ≤ M) (hS : (S.subgroupOf M).Normal)
    (hSN : ¬ ∀ s ∈ S, ∀ v ∈ N, s * v = v * s) :
    ∀ v ∈ N, (∀ s ∈ S, s * v = v * s) → v = 1 := by
  have hc : ∀ a b : N, a * b = b * a := by
    intro a b
    have h := Subgroup.commutator_mem_commutator a.2 b.2
    rw [hab, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact Subtype.ext h
  obtain ⟨p, hp, hpe⟩ := exists_prime_exponent N hN hmin hc
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Nontrivial (Vec N p hc hpe) := vec_nontrivial hN
  haveI : Finite (Vec N p hc hpe) := inferInstanceAs (Finite (Additive N))
  have hirr := rep_irreducible (hc := hc) (hp := hpe) hN hmin
  haveI := isSemisimpleModule_of_irreducible (rep N p hc hpe) M hirr
  have hsub : ∀ c ∈ comps (rep N p hc hpe) M, ∀ d ∈ comps (rep N p hc hpe) M, c = d := by
    intro c hcc d hd
    by_contra hne
    obtain ⟨n, W, hn, hW0, hWsup, hWcard, hWperm⟩ :=
      exists_decomp (rep N p hc hpe) M ⟨c, hcc, d, hd, hne⟩
    refine hprim n (fun i => toSub N p hc hpe (W i)) hn ⟨fun i => toSub_le _,
      fun i => toSub_ne_bot (hW0 i), iSup_toSub W hWsup, ?_, ?_⟩
    · rw [← card_vec (hc := hc) (hp := hpe), hWcard]
      exact Finset.prod_congr rfl fun i _ => (card_toSub _).symm
    · intro x i
      obtain ⟨j, hj⟩ := hWperm x i
      exact ⟨j, map_conj_toSub _ _ x hj⟩
  intro v hv hvc
  by_contra hv1
  have hv0 : (Additive.ofMul (⟨v, hv⟩ : N) : Vec N p hc hpe) ≠ 0 := fun h =>
    hv1 (congrArg Subtype.val (Additive.ofMul.injective h))
  have key := trivial_of_comps_subsingleton (rep N p hc hpe) M hirr hsub (S.subgroupOf M) hS _ hv0
    (fun s hs => by
      apply Additive.toMul.injective
      apply Subtype.ext
      change (s : G) * v * (s : G)⁻¹ = v
      rw [mul_inv_eq_iff_eq_mul]
      exact hvc s hs)
  apply hSN
  intro s hs v hv
  have := key ⟨s, hSM hs⟩ (by simpa [Subgroup.mem_subgroupOf] using hs)
    (Additive.ofMul ⟨v, hv⟩ : Vec N p hc hpe)
  have h2 := congrArg (fun z : Vec N p hc hpe => ((Additive.toMul z : N) : G)) this
  change s * v * s⁻¹ = v at h2
  rw [mul_inv_eq_iff_eq_mul] at h2
  exact h2


end NikolovSegal.RelComm.Clifford
