module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Basics
public import LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Commutator
import all LeanEval.AbsoluteProfiniteRigidity.NS.Defs
import all LeanEval.AbsoluteProfiniteRigidity.NS.Profinite.Basics

/-!
# Corollary 1.3' of Nikolov–Segal 2012 (node R5)
-/

public section

namespace NikolovSegal

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]


instance profG0_normal : (profG0 G).Normal where
  conj_mem g hg c := by
    simp only [profG0, Subgroup.mem_iInf] at hg ⊢
    intro T hT hA
    obtain ⟨hN, -⟩ := id hA
    exact hN.conj_mem g (hg T hT hA) c

lemma isAlmostSimple_of_mulEquiv {A B : Type u} [Group A] [Group B] (e : A ≃* B)
    (h : IsAlmostSimple A) : IsAlmostSimple B := by
  obtain ⟨S, hS, hSimple, hNC, hC⟩ := h
  refine ⟨S.map e.toMonoidHom, hS.map _ e.surjective, ?_, ?_, ?_⟩
  · have : IsSimpleGroup S := hSimple
    exact (Subgroup.equivMapOfInjective S e.toMonoidHom e.injective).symm.isSimpleGroup
  · intro hc
    apply hNC
    refine ⟨⟨fun a b => ?_⟩⟩
    have := hc.1.comm ⟨e a, Subgroup.mem_map_of_mem _ a.2⟩ ⟨e b, Subgroup.mem_map_of_mem _ b.2⟩
    have h2 : e a * e b = e b * e a := congrArg Subtype.val this
    exact Subtype.ext (e.injective (by simp only [Subgroup.coe_mul, map_mul]; exact h2))
  · rw [eq_bot_iff]
    intro x hx
    have hx' : e.symm x ∈ Subgroup.centralizer (S : Set A) := by
      rw [Subgroup.mem_centralizer_iff]
      intro s hs
      have := (Subgroup.mem_centralizer_iff.1 hx) (e s) (Subgroup.mem_map_of_mem _ hs)
      apply e.injective
      simpa using this
    rw [hC] at hx'
    have : e.symm x = 1 := hx'
    simpa using this

lemma map_profG0_le_finG0 (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G)) :
    (profG0 G).map (QuotientGroup.mk' U) ≤ finG0 (G ⧸ U) := by
  rintro _ ⟨a, ha, rfl⟩
  simp only [finG0, Subgroup.mem_iInf]
  intro T' hT'
  obtain ⟨hn, hA⟩ := hT'
  have hle : U ≤ T'.comap (QuotientGroup.mk' U) := by
    intro u hu
    simp [(QuotientGroup.eq_one_iff u).2 hu, T'.one_mem]
  have hTo : IsOpen ((T'.comap (QuotientGroup.mk' U) : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono hle hU
  have hsurj : Function.Surjective ((QuotientGroup.mk' T').comp (QuotientGroup.mk' U)) :=
    (QuotientGroup.mk'_surjective T').comp (QuotientGroup.mk'_surjective U)
  have hker : ((QuotientGroup.mk' T').comp (QuotientGroup.mk' U)).ker =
      T'.comap (QuotientGroup.mk' U) := by
    ext x; simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have hAS : IsAlmostSimpleQuot (T'.comap (QuotientGroup.mk' U)) := by
    haveI : (T'.comap (QuotientGroup.mk' U)).Normal := Subgroup.normal_comap _
    refine ⟨inferInstance, ?_⟩
    have e := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)
    exact isAlmostSimple_of_mulEquiv (e.symm) hA
  have ha' : a ∈ profG0 G := ha
  have h1 := Subgroup.mem_iInf.1 ha' (T'.comap (QuotientGroup.mk' U))
  have h2 := Subgroup.mem_iInf.1 h1 hTo
  exact Subgroup.mem_iInf.1 h2 hAS

lemma map_mk_eq_top_of_dense (C : Subgroup G) (hC : Dense (C : Set G)) (U : Subgroup G)
    [U.Normal] (hU : IsOpen (U : Set G)) : C.map (QuotientGroup.mk' U) = ⊤ := by
  rw [eq_top_iff]
  rintro q -
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hopen : IsOpen {c : G | g⁻¹ * c ∈ U} :=
    hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨c, hcC, hcU⟩ := hC.exists_mem_open hopen ⟨g, by simp [U.one_mem]⟩
  refine ⟨c, hcC, ?_⟩
  exact (QuotientGroup.eq.2 hcU).symm

lemma map_commutator_top {H : Type*} [Group H] (π : G →* H) (hs : Function.Surjective π) :
    (commutator G).map π = commutator H := by
  rw [commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.2 hs]

private lemma map_prodFin {H : Type*} [Group H] (π : G →* H) {n : ℕ} (x : Fin n → G) :
    π (prodFin x) = prodFin (fun i => π (x i)) := by
  simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The set `X^{*f}` of products of `f` elements of the form `∏ᵢ [hᵢ, yᵢ]`, `hᵢ ∈ G₀`. -/
def relSet (r f : ℕ) (y : Fin r → G) : Set G :=
  {g | ∃ h : Fin f → Fin r → G, (∀ k i, h k i ∈ profG0 G) ∧
     g = prodFin fun k => prodFin fun i => (h k i)⁻¹ * (y i)⁻¹ * h k i * y i}

lemma isClosed_profG0 : IsClosed (profG0 G : Set G) := by
  have : (profG0 G : Set G) = ⋂ (T : Subgroup G) (_ : IsOpen (T : Set G))
      (_ : IsAlmostSimpleQuot T), (T : Set G) := by
    simp [profG0, Subgroup.coe_iInf]
  rw [this]
  exact isClosed_iInter fun T => isClosed_iInter fun hT => isClosed_iInter fun _ =>
    T.isClosed_of_isOpen hT

lemma isClosed_relSet (r f : ℕ) (y : Fin r → G) : IsClosed (relSet r f y) := by
  haveI := t2Space_of_profinite (G := G)
  have hc : IsCompact (profG0 G : Set G) := isClosed_profG0.isCompact
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin f => Set.pi Set.univ fun _ : Fin r =>
      (profG0 G : Set G)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hc
  have hcont : Continuous (fun h : Fin f → Fin r → G =>
      prodFin fun k => prodFin fun i => (h k i)⁻¹ * (y i)⁻¹ * h k i * y i) := by
    refine (continuous_prodFin f).comp (continuous_pi fun k => ?_)
    refine (continuous_prodFin r).comp (continuous_pi fun i => ?_)
    have : Continuous fun h : Fin f → Fin r → G => h k i := by fun_prop
    fun_prop
  have : relSet r f y = (fun h : Fin f → Fin r → G =>
      prodFin fun k => prodFin fun i => (h k i)⁻¹ * (y i)⁻¹ * h k i * y i) ''
      (Set.pi Set.univ fun _ : Fin f => Set.pi Set.univ fun _ : Fin r => (profG0 G : Set G)) := by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, by simp [Set.mem_pi, hh], rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, fun k i => by simpa using hh k (Set.mem_univ k) i (Set.mem_univ i), rfl⟩
  rw [this]
  exact (hcomp.image hcont).isClosed

lemma relSet_subset {r f : ℕ} (y : Fin r → G) (N : Subgroup G) [N.Normal] (hy : ∀ i, y i ∈ N) :
    relSet r f y ⊆ N := by
  rintro _ ⟨h, -, rfl⟩
  refine N.list_prod_mem ?_
  intro z hz
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
  refine N.list_prod_mem ?_
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
  have h1 := (inferInstance : N.Normal).conj_mem _ (N.inv_mem (hy i)) (h k i)⁻¹
  simp only [inv_inv] at h1
  have := N.mul_mem h1 (hy i)
  simpa [mul_assoc] using this


lemma commutator_profG0_le (hC : RelCommBound.{u}) {d : ℕ} (hG : TopFG G d)
    (N : Subgroup G) [N.Normal] (h1 : N ⊔ commutator G = ⊤) (h2 : N ⊔ profG0 G = ⊤) :
    ⁅profG0 G, (⊤ : Subgroup G)⁆ ≤ N := by
  classical
  haveI := t2Space_of_profinite (G := G)
  obtain ⟨S, hS, hSd⟩ := hG
  have hdense : Dense (Subgroup.closure (S : Set G) : Set G) := by
    rw [dense_iff_closure_eq]
    have := congrArg (fun H : Subgroup G => (H : Set G)) hSd
    simpa [Subgroup.topologicalClosure_coe] using this
  have hx1 : ∀ x : G, ∃ n ∈ N, ∃ a ∈ profG0 G, x = n * a := by
    intro x
    have : x ∈ (N ⊔ profG0 G : Subgroup G) := by rw [h2]; trivial
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at this
    obtain ⟨n, hn, a, ha, h⟩ := this
    exact ⟨n, hn, a, ha, h.symm⟩
  have hx2 : ∀ x : G, ∃ n ∈ N, ∃ a ∈ commutator G, x = n * a := by
    intro x
    have : x ∈ (N ⊔ commutator G : Subgroup G) := by rw [h1]; trivial
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at this
    obtain ⟨n, hn, a, ha, h⟩ := this
    exact ⟨n, hn, a, ha, h.symm⟩
  choose n hn a ha hxa using hx1
  choose n' hn' c hc hxc using hx2
  let l : List G := S.toList.flatMap (fun x => [n x, (n x)⁻¹, n' x, (n' x)⁻¹])
  have hlN : ∀ z ∈ l, z ∈ N := by
    intro z hz
    simp only [l, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
    obtain ⟨x, -, rfl | rfl | rfl | rfl⟩ := hz
    · exact hn x
    · exact N.inv_mem (hn x)
    · exact hn' x
    · exact N.inv_mem (hn' x)
  have hlinv : ∀ z ∈ l, z⁻¹ ∈ l := by
    intro z hz
    simp only [l, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    obtain ⟨x, hx, rfl | rfl | rfl | rfl⟩ := hz
    · exact ⟨x, hx, Or.inr (Or.inl rfl)⟩
    · exact ⟨x, hx, Or.inl (inv_inv _)⟩
    · exact ⟨x, hx, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨x, hx, Or.inr (Or.inr (Or.inl (inv_inv _)))⟩
  have hnl : ∀ x ∈ S, n x ∈ l ∧ n' x ∈ l := by
    intro x hx
    simp only [l, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨⟨x, by simpa using hx, Or.inl rfl⟩, ⟨x, by simpa using hx, Or.inr (Or.inr (Or.inl rfl))⟩⟩
  let y : Fin l.length → G := fun i => l.get i
  have hyN : ∀ i, y i ∈ N := fun i => hlN _ (List.get_mem _ _)
  have hysymm : ∀ i, ∃ j, y j = (y i)⁻¹ := by
    intro i
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (hlinv _ (List.get_mem l i))
    exact ⟨j, hj⟩
  have hyrange : ∀ z ∈ l, z ∈ Set.range y := fun z hz => List.mem_iff_get.1 hz
  obtain ⟨f, hf⟩ := hC l.length d
  have key : ∀ g ∈ ⁅profG0 G, (⊤ : Subgroup G)⁆, g ∈ relSet l.length f y := by
    intro g hg
    refine mem_of_forall_openNormal (isClosed_relSet _ _ _) ?_
    intro U hUn hUo
    haveI := hUn
    haveI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
    set π := QuotientGroup.mk' U with hπ
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective U
    have htop : (Subgroup.closure (S : Set G)).map π = ⊤ := map_mk_eq_top_of_dense _ hdense U hUo
    have hgen : Subgroup.closure ((S.image π : Finset (G ⧸ U)) : Set (G ⧸ U)) = ⊤ := by
      rw [Finset.coe_image, ← MonoidHom.map_closure, htop]
    have hmemS : ∀ x ∈ S, ∀ H : Subgroup (G ⧸ U),
        π (n x) ∈ H ⊔ Subgroup.closure (Set.range (fun i => π (y i))) := by
      intro x hx H
      exact Subgroup.mem_sup_right (Subgroup.subset_closure (hyrange _ (hnl x hx).1 |>.elim
        fun i hi => ⟨i, by simp [hi]⟩))
    have hH1 : (profG0 G).map π ⊔ Subgroup.closure (Set.range (fun i => π (y i))) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro _ hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (by simpa using hz)
      rw [hxa x]
      rw [map_mul]
      exact Subgroup.mul_mem _ (hmemS x hx _)
        (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ (ha x)))
    have hH2 : commutator (G ⧸ U) ⊔ Subgroup.closure (Set.range (fun i => π (y i))) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro _ hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (by simpa using hz)
      rw [hxc x, map_mul]
      refine Subgroup.mul_mem _ ?_ (Subgroup.mem_sup_left ?_)
      · obtain ⟨i, hi⟩ := hyrange _ (hnl x hx).2
        exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, by simp [hi]⟩)
      · rw [← map_commutator_top π hsurj]
        exact Subgroup.mem_map_of_mem _ (hc x)
    have hgmem : π g ∈ ⁅(profG0 G).map π, (⊤ : Subgroup (G ⧸ U))⁆ := by
      have : π g ∈ (⁅profG0 G, (⊤ : Subgroup G)⁆).map π := Subgroup.mem_map_of_mem _ hg
      rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hsurj]
        at this
      exact this
    haveI : ((profG0 G).map π).Normal := Subgroup.Normal.map inferInstance π hsurj
    obtain ⟨h, hh⟩ := hf (G ⧸ U) (S.image π) (Finset.card_image_le.trans hS) hgen
      ((profG0 G).map π) inferInstance (map_profG0_le_finG0 U hUo)
      (fun i => π (y i)) (by
        intro i; obtain ⟨j, hj⟩ := hysymm i; exact ⟨j, by simp [hj]⟩) hH1 hH2 (π g) hgmem
    have hlift : ∀ k i, ∃ e ∈ profG0 G, π e = (h k i : G ⧸ U) := by
      intro k i
      exact (Subgroup.mem_map.1 (h k i).2)
    choose e he heq using hlift
    have hx : π (prodFin fun k => prodFin fun i => (e k i)⁻¹ * (y i)⁻¹ * e k i * y i) = π g := by
      rw [hh, map_prodFin]
      congr 1; funext k
      rw [map_prodFin]
      congr 1; funext i
      simp [map_mul, map_inv, heq]
    exact ⟨_, ⟨e, he, rfl⟩, _, QuotientGroup.eq.1 hx, by simp⟩
  intro g hg
  exact relSet_subset y N hyN (key g hg)

/-- **R5.** (2012, Corollary `normal_mod_G_0`.) Given input C: if `N` is a normal subgroup of the
abstract group `G` with `N G' = N G₀ = G`, then `N = G`. -/
theorem eq_top_of_sup_commutator_of_sup_profG0 (hC : RelCommBound.{u}) {d : ℕ} (hG : TopFG G d)
    (N : Subgroup G) [N.Normal] (h1 : N ⊔ commutator G = ⊤) (h2 : N ⊔ profG0 G = ⊤) :
    N = ⊤ := by
  have hle := commutator_profG0_le hC hG N h1 h2
  have hcomm : commutator G ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro p _ q _
    have hp : p ∈ (N ⊔ profG0 G : Subgroup G) := by rw [h2]; trivial
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hp
    obtain ⟨m, hm, a, ha, rfl⟩ := hp
    have hk : a * q * a⁻¹ * q⁻¹ ∈ N := by
      have := hle (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top q))
      rwa [commutatorElement_def] at this
    have e1 : (m : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff m).2 hm
    have e2 := (QuotientGroup.eq_one_iff _).2 hk
    rw [commutatorElement_def]
    refine (QuotientGroup.eq_one_iff _).1 ?_
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1] using e2
  rw [sup_eq_left.2 hcomm] at h1
  exact h1

end NikolovSegal
