module

public import LeanEval.FiveTransitive.F4L

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

theorem hirr1 [Fintype F] (Z0 : Subgroup (adjointGroup Tag.F4 F)) (hZ0 : Z0 ≤ (f4D1 F).Z)
    (hne : Z0 ≠ (f4D1 F).Z) (S : Subgroup (adjointGroup Tag.F4 F)) (hS : S ≤ (f4D1 F).E)
    (hSc : ∀ s ∈ S, ∀ s' ∈ S, ⁅s, s'⁆ ∈ Z0)
    (hst : ∀ l ∈ L1 F, HeisCtr.cj l (S ⊔ (f4D1 F).A) = S ⊔ (f4D1 F).A) : S ≤ (f4D1 F).A := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨l, hl, hker⟩ := (f4D1 F).exists_functional (p := 2) Z0 hZ0 hne
  let W : AddSubgroup (Fin 14 → F) :=
    { carrier := {v | ∃ s ∈ S, (f4D1 F).f s = v}
      zero_mem' := ⟨1, S.one_mem, funext (f4D1 F).f_one⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, S.mul_mem ha hb, funext ((f4D1 F).f_mul (hS ha) (hS hb))⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, S.inv_mem ha, funext ((f4D1 F).f_inv (hS ha))⟩ }
  let W' : Subgroup (adjointGroup Tag.F4 F) :=
    { carrier := {x | x ∈ (f4D1 F).E ∧ (f4D1 F).f x ∈ W}
      one_mem' := ⟨(f4D1 F).E.one_mem, by
        rw [show (f4D1 F).f 1 = 0 from funext (f4D1 F).f_one]; exact W.zero_mem⟩
      mul_mem' := fun {x y} hx hy => ⟨(f4D1 F).E.mul_mem hx.1 hy.1, by
        rw [funext ((f4D1 F).f_mul hx.1 hy.1)]; exact W.add_mem hx.2 hy.2⟩
      inv_mem' := fun {x} hx => ⟨(f4D1 F).E.inv_mem hx.1, by
        rw [funext ((f4D1 F).f_inv hx.1)]; exact W.neg_mem hx.2⟩ }
  have hSW : S ≤ W' := fun s hs => ⟨hS hs, s, hs, rfl⟩
  have hAW : (f4D1 F).A ≤ W' := fun a ha => ⟨(f4D1 F).A_le_E ha, by
    rw [show (f4D1 F).f a = 0 from (((f4D1 F).mem_A_iff ((f4D1 F).A_le_E ha)).1 ha)]
    exact W.zero_mem⟩
  have hsupW : S ⊔ (f4D1 F).A ≤ W' := sup_le hSW hAW
  have hmem : ∀ g ∈ L1 F, ∀ s ∈ S, g * s * g⁻¹ ∈ W' := by
    intro g hg s hs
    apply hsupW
    rw [← hst g hg, HeisCtr.mem_cj]
    have e : g⁻¹ * (g * s * g⁻¹) * g = s := by group
    rw [e]; exact (le_sup_left : S ≤ S ⊔ (f4D1 F).A) hs
  -- stability under the three raising operators
  have stab : ∀ (γ : ℕ) (hγ : γ ∈ Lpos) (N : (Fin 14 → F) → (Fin 14 → F))
      (hN : ∀ v w, N (v + w) = N v + N w)
      (hf : ∀ (j : Fin 14) (t a : F), (f4D1 F).f (pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).X j a *
        (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹) =
        (f4D1 F).f ((f4D1 F).X j a) + t • N ((f4D1 F).f ((f4D1 F).X j a))),
      ∀ v ∈ W, ∀ t : F, t • N v ∈ W := by
    intro γ hγ N hN hf v hv t
    obtain ⟨s, hs, rfl⟩ := hv
    have hc := simple_conj hγ (Lpos_hS γ hγ) (Lpos_ne γ hγ) (Lpos_Z γ hγ) N hN hf t s (hS hs)
    have hm := hmem _ (pinF_mem_L1 hγ t) s hs
    have h2 := hm.2
    rw [hc.2] at h2
    have : t • N ((f4D1 F).f s) = Tadd N hN t ((f4D1 F).f s) - (f4D1 F).f s := by
      simp [Tadd]
    rw [this]
    exact W.sub_mem h2 ⟨s, hs, rfl⟩
  have h3 := stab 25 (by decide) N3 N3_add (fun j t a => fconj25 j t a)
  have h2 := stab 27 (by decide) N2 N2_add (fun j t a => fconj27 j t a)
  have h1 := stab 33 (by decide) N1 N1_add (fun j t a => fconj33 j t a)
  have perm : ∀ k : Fin 3, ∀ v ∈ W, (fun i => v (sc k i)) ∈ W := by
    intro k v hv
    obtain ⟨s, hs, rfl⟩ := hv
    have hm := hmem _ (nW_mem_L1 k.2) s hs
    have h := (weyl_conj k s (hS hs)).2
    have h2 := hm.2
    rw [h] at h2
    exact h2
  have hsupp : ∀ v ∈ W, ∀ i : Fin 14, 8 ≤ i.val → v i = 0 := by
    rintro _ ⟨s, hs, rfl⟩ i hi
    apply (f4D1 F).f_central (e := s) _ (hS hs)
    have : ¬ (i.val < 8) := by omega
    simp [f4D1, mkD, this]
  have hiso : ∀ v ∈ W, ∀ w ∈ W, l (Bf v w) = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← Bf_eq]
    apply hker
    have h3 := (f4D1 F).comm_formula (hS ha) (hS hb)
    have h4 := hSc a ha b hb
    rw [h3] at h4
    exact h4
  have e0 : sc (⟨0, by norm_num⟩ : Fin 3) = s1 := by simp [sc]
  have e1 : sc (⟨1, by norm_num⟩ : Fin 3) = s2 := by simp [sc]
  have e2 : sc (⟨2, by norm_num⟩ : Fin 3) = s3 := by simp [sc]
  have hp1 := perm ⟨0, by norm_num⟩
  have hp2 := perm ⟨1, by norm_num⟩
  have hp3 := perm ⟨2, by norm_num⟩
  rw [e0] at hp1
  rw [e1] at hp2
  rw [e2] at hp3
  have hzero := irr8 l hl W hsupp hiso h1 h2 h3 hp1 hp2 hp3
  intro s hs
  exact ((f4D1 F).mem_A_iff (hS hs)).2 (hzero _ ⟨s, hs, rfl⟩)

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
