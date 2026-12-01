module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Key Theorem (route KT*): basic definitions

Conventions of Nikolov–Segal: `[a,b] = a⁻¹b⁻¹ab` (`pcomm`), `x^y = y⁻¹xy` (`pconj`).
A *KT datum* of shape `(D, L)` is `x x' : Fin D → G` (the "E-block" `∏ [xᵢ,x'ᵢ]`) and three
"main tuples" `(u i, z i) : (Fin L → G)²` with value `∏ⱼ [u i j, z i j]`.
The *direction elements* of a main tuple are `zⱼ^{τⱼ}` with `τⱼ = uⱼ (∏_{l<j} [u_l,z_l])⁻¹`
(NS 2007 I, Lemma 4.4 `Xi'`).  See `BLUEPRINT-keythm.md`.
-/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- `[a,b] = a⁻¹ b⁻¹ a b`. -/
@[expose] def pcomm (a b : G) : G := a⁻¹ * b⁻¹ * a * b

/-- `x^y = y⁻¹ x y`. -/
@[expose] def pconj (x y : G) : G := y⁻¹ * x * y

/-- `∏ⱼ [uⱼ, zⱼ]`. -/
@[expose] def mainProd {L : ℕ} (u z : Fin L → G) : G :=
  prodFin fun j => pcomm (u j) (z j)

/-- `τⱼ = uⱼ · (∏_{l<j} [u_l, z_l])⁻¹`. -/
@[expose] def tau {L : ℕ} (u z : Fin L → G) (j : Fin L) : G :=
  u j * (((List.ofFn fun l => pcomm (u l) (z l)).take j).prod)⁻¹

/-- Direction elements `zⱼ^{τⱼ}`. -/
@[expose] def dirElt {L : ℕ} (u z : Fin L → G) (j : Fin L) : G :=
  pconj (z j) (tau u z j)

/-- A KT datum. -/
structure KTDatum (G : Type u) (D L : ℕ) where
  x : Fin D → G
  x' : Fin D → G
  u : Fin 3 → Fin L → G
  z : Fin 3 → Fin L → G

namespace KTDatum

variable {D L : ℕ}

/-- `∏ᵢ [xᵢ, x'ᵢ] · ∏_{i<3} ∏ⱼ [u i j, z i j]`. -/
@[expose] def val (t : KTDatum G D L) : G :=
  (prodFin fun i => pcomm (t.x i) (t.x' i)) * prodFin fun i => mainProd (t.u i) (t.z i)

/-- The `H`-variables lie in `H` (`z` is free in `G`). -/
@[expose] def InH (t : KTDatum G D L) (H : Subgroup G) : Prop :=
  (∀ i, t.x i ∈ H) ∧ (∀ i, t.x' i ∈ H) ∧ ∀ i j, t.u i j ∈ H

/-- Every main tuple's direction elements generate `G` modulo `K`. -/
@[expose] def GenMod (t : KTDatum G D L) (K : Subgroup G) : Prop :=
  ∀ i, Subgroup.closure (Set.range (dirElt (t.u i) (t.z i))) ⊔ K = ⊤

/-- Image under a homomorphism. -/
@[expose] def map {G' : Type u} [Group G'] (f : G →* G') (t : KTDatum G D L) : KTDatum G' D L :=
  ⟨f ∘ t.x, f ∘ t.x', fun i => f ∘ t.u i, fun i => f ∘ t.z i⟩

end KTDatum

/-! ## Shared identities (node `kt-basic`) -/

theorem prodFin_zero (f : Fin 0 → G) : prodFin f = 1 := by simp [prodFin]

theorem prodFin_succ' {n : ℕ} (f : Fin (n + 1) → G) :
    prodFin f = prodFin (fun i : Fin n => f i.castSucc) * f (Fin.last n) := by
  unfold prodFin
  rw [List.ofFn_succ', List.prod_concat]

theorem prodFin_succ {n : ℕ} (f : Fin (n + 1) → G) :
    prodFin f = f 0 * prodFin (fun i : Fin n => f i.succ) := by
  unfold prodFin
  rw [List.ofFn_succ, List.prod_cons]

theorem map_prodFin {G' : Type u} [Group G'] (f : G →* G') {n : ℕ} (g : Fin n → G) :
    f (prodFin g) = prodFin (fun i => f (g i)) := by
  simp [prodFin, map_list_prod, List.map_ofFn, Function.comp_def]

theorem tau_castSucc {n : ℕ} (u z : Fin (n + 1) → G) (j : Fin n) :
    tau u z j.castSucc = tau (fun i => u i.castSucc) (fun i => z i.castSucc) j := by
  unfold tau
  rw [List.ofFn_succ', List.concat_eq_append, List.take_append_of_le_length (by simp)]
  rfl

theorem tau_last {n : ℕ} (u z : Fin (n + 1) → G) :
    tau u z (Fin.last n) =
      u (Fin.last n) * (prodFin fun i : Fin n => pcomm (u i.castSucc) (z i.castSucc))⁻¹ := by
  unfold tau prodFin
  rw [List.ofFn_succ', List.concat_eq_append]
  simp


/-- NS 2007 I Lemma `Xi'`: left perturbation of the `u`'s. -/
theorem mainProd_mul_left {L : ℕ} (a u z : Fin L → G) :
    mainProd (fun j => a j * u j) z =
      (prodFin fun j => pcomm (pconj (a j) (tau u z j)) (dirElt u z j)) * mainProd u z := by
  induction L with
  | zero => simp [mainProd, prodFin_zero]
  | succ n ih =>
    unfold mainProd at ih ⊢
    rw [prodFin_succ', prodFin_succ' (fun j => pcomm (pconj (a j) (tau u z j)) (dirElt u z j)),
      prodFin_succ' (fun j => pcomm (u j) (z j))]
    have h1 := ih (fun i => a i.castSucc) (fun i => u i.castSucc) (fun i => z i.castSucc)
    simp only [Pi.mul_apply] at h1 ⊢
    rw [h1]
    have h2 : (prodFin fun i : Fin n => pcomm (pconj (a i.castSucc) (tau u z i.castSucc))
        (dirElt u z i.castSucc)) = prodFin fun j : Fin n => pcomm
          (pconj (a j.castSucc) (tau (fun i => u i.castSucc) (fun i => z i.castSucc) j))
          (dirElt (fun i => u i.castSucc) (fun i => z i.castSucc) j) := by
      refine congrArg prodFin (funext fun j => ?_)
      simp only [dirElt, tau_castSucc]
    rw [h2, show dirElt u z (Fin.last n) = pconj (z (Fin.last n)) (tau u z (Fin.last n)) from rfl,
      tau_last]
    generalize (prodFin fun j : Fin n => pcomm
          (pconj (a j.castSucc) (tau (fun i => u i.castSucc) (fun i => z i.castSucc) j))
          (dirElt (fun i => u i.castSucc) (fun i => z i.castSucc) j)) = A
    generalize (prodFin fun i : Fin n => pcomm (u i.castSucc) (z i.castSucc)) = P
    simp only [pcomm, pconj]
    group

/-- `[u, z b] = [u,z] [u^z, b]`, multiplied out along the tuple (`sⱼ` = product of the later
factors). -/
theorem mainProd_mul_right {L : ℕ} (u z b : Fin L → G) :
    mainProd u (fun j => z j * b j) =
      mainProd u z * prodFin fun j =>
        pconj (pcomm (pconj (u j) (z j)) (b j))
          (((List.ofFn fun l => pcomm (u l) (z l)).drop (j + 1)).prod) := by
  induction L with
  | zero => simp [mainProd, prodFin_zero]
  | succ n ih =>
    have h1 := ih (fun i => u i.succ) (fun i => z i.succ) (fun i => b i.succ)
    simp only [mainProd, prodFin_succ] at h1 ⊢
    simp only [List.ofFn_succ, List.drop_succ_cons, List.drop_zero, Fin.val_zero, Fin.val_succ,
      zero_add] at h1 ⊢
    simp only [prodFin] at h1 ⊢
    rw [h1]
    generalize (List.ofFn fun i : Fin n => pconj (pcomm (pconj (u i.succ) (z i.succ)) (b i.succ))
      (List.drop (↑i + 1) (List.ofFn fun i => pcomm (u i.succ) (z i.succ))).prod).prod = D
    generalize (List.ofFn fun i : Fin n => pcomm (u i.succ) (z i.succ)).prod = C
    simp only [pcomm, pconj]
    group

theorem pcomm_map {G' : Type u} [Group G'] (f : G →* G') (a b : G) :
    f (pcomm a b) = pcomm (f a) (f b) := by
  simp [pcomm]

theorem dirElt_map {G' : Type u} [Group G'] {L : ℕ} (f : G →* G') (u z : Fin L → G) (j : Fin L) :
    f (dirElt u z j) = dirElt (f ∘ u) (f ∘ z) j := by
  have h : f ((List.take j (List.ofFn fun l => pcomm (u l) (z l))).prod) =
      (List.take j (List.ofFn fun l => pcomm ((f ∘ u) l) ((f ∘ z) l))).prod := by
    rw [map_list_prod, List.map_take, List.map_ofFn]
    simp [Function.comp_def, pcomm_map]
  simp only [dirElt, tau, pconj, map_mul, map_inv, h]
  rfl

theorem KTDatum.val_map {G' : Type u} [Group G'] {D L : ℕ} (f : G →* G') (t : KTDatum G D L) :
    f t.val = (t.map f).val := by
  have hm : ∀ {L : ℕ} (u z : Fin L → G), f (mainProd u z) = mainProd (f ∘ u) (f ∘ z) := by
    intro L u z
    simp only [mainProd, map_prodFin, pcomm_map]
    rfl
  simp only [KTDatum.val, KTDatum.map, map_mul, map_prodFin, pcomm_map, hm]
  rfl

/-- Transfer from a quotient: a solution in `G ⧸ K` lifts to a solution modulo `K`. -/
theorem KTDatum.lift_of_quotient {D L : ℕ} (K H : Subgroup G) [K.Normal] (hKH : K ≤ H) (h : G)
    (t : KTDatum (G ⧸ K) D L) (htH : t.InH (H.map (QuotientGroup.mk' K)))
    (htg : t.GenMod ⊥) (htv : t.val = (h : G ⧸ K)) :
    ∃ s : KTDatum G D L, s.InH H ∧ s.GenMod K ∧ s.val⁻¹ * h ∈ K := by
  have hsurj : Function.Surjective (QuotientGroup.mk' K) := QuotientGroup.mk'_surjective K
  have hlift : ∀ q : G ⧸ K, q ∈ H.map (QuotientGroup.mk' K) → ∃ g ∈ H, QuotientGroup.mk' K g = q := by
    intro q hq
    obtain ⟨g, hg, rfl⟩ := hq
    exact ⟨g, hg, rfl⟩
  obtain ⟨hx, hx', hu⟩ := htH
  choose x hxH hxe using fun i => hlift _ (hx i)
  choose x' hx'H hx'e using fun i => hlift _ (hx' i)
  choose u huH hue using fun i j => hlift _ (hu i j)
  choose z hze using fun i j => hsurj (t.z i j)
  let s : KTDatum G D L := ⟨x, x', u, z⟩
  have hmap : s.map (QuotientGroup.mk' K) = t := by
    have e1 : QuotientGroup.mk' K ∘ x = t.x := funext hxe
    have e2 : QuotientGroup.mk' K ∘ x' = t.x' := funext hx'e
    have e3 : (fun i => QuotientGroup.mk' K ∘ u i) = t.u := funext fun i => funext (hue i)
    have e4 : (fun i => QuotientGroup.mk' K ∘ z i) = t.z := funext fun i => funext (hze i)
    cases t
    simp only [KTDatum.map, e1, e2, e3, e4, s]
  refine ⟨s, ⟨hxH, hx'H, huH⟩, ?_, ?_⟩
  · intro i
    have hg := htg i
    rw [← hmap] at hg
    simp only [KTDatum.map] at hg
    have hr : Set.range (dirElt (QuotientGroup.mk' K ∘ u i) (QuotientGroup.mk' K ∘ z i)) =
        QuotientGroup.mk' K '' Set.range (dirElt (u i) (z i)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun j => (dirElt_map _ _ _ j).symm)
    rw [sup_bot_eq, hr, ← MonoidHom.map_closure] at hg
    have := congrArg (Subgroup.comap (QuotientGroup.mk' K)) hg
    rw [Subgroup.comap_map_eq, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
    exact this
  · have hv : QuotientGroup.mk' K s.val = QuotientGroup.mk' K h := by
      rw [KTDatum.val_map, hmap, htv]; rfl
    exact QuotientGroup.eq.mp hv

end NikolovSegal.KeyThm
