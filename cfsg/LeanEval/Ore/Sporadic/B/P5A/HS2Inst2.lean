module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Inst

/-!
# `HS2Cover` shape from a cover of `R \ P` (abstract instantiation, main theorem)
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open Subgroup

variable {Q S : Type*} [Group Q] [Group S]

theorem hs2cover_of_cert [Finite Q] [Finite S] (t : Q) (E : Subgroup Q) (ht : orderOf t = 5)
    (hEt : E ≤ centralizer ({t} : Set Q)) (Rg Pg : Subgroup S) (hPR : Pg ≤ Rg)
    (hidx : (Pg.subgroupOf Rg).index = 2) (hPn : (Pg.subgroupOf Rg).Normal)
    (hcent : centralizer (Pg : Set S) = ⊥) (ψ : E ≃* Pg)
    (Φ' : centralizer ({t} : Set Q) →* Rg) (hsurj : Function.Surjective Φ')
    (hker : ∀ c, Φ' c = 1 ↔ (c : Q) ∈ zpowers t)
    (hcompat : ∀ (c : centralizer ({t} : Set Q)) (x y : E), (y : Q) = c * x * (c : Q)⁻¹ →
      (ψ y : S) = (Φ' c : S) * (ψ x : S) * (Φ' c : S)⁻¹)
    (repR : Fin 8 → Rg) (hrepP : ∀ k, (repR k : S) ∉ Pg)
    (hrepo : ∀ k, orderOf (repR k) = ![2, 2, 4, 4, 4, 8, 8, 14] k)
    (hcov : ∀ r : Rg, (r : S) ∉ Pg → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
      ∃ (k : Fin 8) (c : Rg) (n : ℕ), c * r * c⁻¹ = repR k ^ n) :
    ∃ reps : Fin 8 → Q,
      (∀ i, reps i ∈ centralizer ({t} : Set Q) ∧ reps i ∉ zpowers t ⊔ E) ∧
      (∀ i, orderOf (reps i) = ![2, 2, 4, 4, 4, 8, 8, 14] i) ∧
      ∀ g ∈ centralizer ({t} : Set Q), g ∉ zpowers t ⊔ E → t ∈ zpowers g → ¬ 3 ∣ orderOf g →
        ∃ (i : Fin 8) (c : Q) (a n : ℕ), c ∈ centralizer ({t} : Set Q) ∧
          c * g * c⁻¹ = t ^ a * reps i ^ n := by
  classical
  haveI : Finite (centralizer ({t} : Set Q)) := inferInstance
  haveI : Finite Rg := inferInstance
  have htC : t ∈ (centralizer ({t} : Set Q)) := mem_centralizer_iff.mpr fun h hh => by rw [Set.mem_singleton_iff.mp hh]
  set tC : (centralizer ({t} : Set Q)) := ⟨t, htC⟩ with htCdef
  have htc : ∀ c : (centralizer ({t} : Set Q)), tC * c = c * tC := fun c => Subtype.ext ((mem_centralizer_iff.mp c.2) t rfl)
  have hzmem : ∀ c : (centralizer ({t} : Set Q)), c ∈ zpowers tC ↔ (c : Q) ∈ zpowers t := by
    intro c
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp [tC]⟩
    · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext (by simpa [tC] using hk)⟩
  have hker' : ∀ c : (centralizer ({t} : Set Q)), Φ' c = 1 ↔ c ∈ zpowers tC := fun c => (hker c).trans (hzmem c).symm
  have hP2 : ∀ r : Rg, r ∉ Pg.subgroupOf Rg → r ^ 2 ∈ Pg.subgroupOf Rg := by
    intro r _
    have := Subgroup.pow_index_mem (Pg.subgroupOf Rg) r
    rwa [hidx] at this
  have hphi : ∀ e : E, Φ' ⟨e, hEt e.2⟩ = ⟨(ψ e : S), hPR (ψ e).2⟩ := fun e =>
    Subtype.ext (phi_eq_psi t E hEt Rg Pg hPR hcent ψ Φ' hcompat e)
  have hEP : ∀ x ∈ Pg.subgroupOf Rg, ∃ e ∈ E.subgroupOf (centralizer ({t} : Set Q)), Φ' e = x := by
    intro x hx
    obtain ⟨e0, he0⟩ := ψ.surjective ⟨(x : S), hx⟩
    refine ⟨⟨e0, hEt e0.2⟩, Subgroup.mem_subgroupOf.mpr e0.2, ?_⟩
    rw [hphi]; exact Subtype.ext (by simpa using congrArg Subtype.val he0)
  have hEt' : ∀ e ∈ E.subgroupOf (centralizer ({t} : Set Q)), e ∈ zpowers tC → e = 1 := by
    intro e he hz
    have h1 : Φ' e = 1 := (hker' e).mpr hz
    have he' : (e : Q) ∈ E := Subgroup.mem_subgroupOf.mp he
    have h2 := hphi ⟨e, he'⟩
    have h3 : (ψ ⟨e, he'⟩ : S) = 1 := by
      have := congrArg Subtype.val (h2.symm.trans h1)
      simpa using this
    have h4 : ψ ⟨e, he'⟩ = 1 := Subtype.ext h3
    have h5 : (⟨e, he'⟩ : E) = 1 := ψ.injective (h4.trans (map_one ψ).symm)
    have h6 : (e : Q) = 1 := congrArg (fun z : E => (z : Q)) h5
    exact Subtype.ext h6
  obtain ⟨reps, hr1, hr2, hr3⟩ := hs2_transfer Φ' hsurj tC (by rw [htCdef, Subgroup.orderOf_mk]; exact ht)
    htc hker' (Pg.subgroupOf Rg) hP2 (E.subgroupOf (centralizer ({t} : Set Q))) hEP hEt' repR
    (fun k h => hrepP k (Subgroup.mem_subgroupOf.mp h)) hrepo
    (fun r hr h3 h5 => hcov r (fun h => hr (Subgroup.mem_subgroupOf.mpr h)) h3 h5)
  have hKdec : ∀ g : (centralizer ({t} : Set Q)), (g : Q) ∈ zpowers t ⊔ E → Φ' g ∈ Pg.subgroupOf Rg := by
    intro g hg
    obtain ⟨i, k, hk, hgk⟩ := decomp_zpowers_sup t E
      (fun k hk => (mem_centralizer_iff.mp (hEt hk)) t rfl) hg
    have : g = tC ^ i * ⟨k, hEt hk⟩ := Subtype.ext (by simpa [tC] using hgk)
    have h1 : Φ' tC = 1 := (hker' tC).mpr (mem_zpowers tC)
    rw [this, map_mul, map_pow, h1, one_pow, one_mul, hphi ⟨k, hk⟩]
    exact Subgroup.mem_subgroupOf.mpr (ψ ⟨k, hk⟩).2
  refine ⟨fun i => ((reps i : (centralizer ({t} : Set Q))) : Q), fun i => ⟨(reps i).2, fun h => hr1 i (hKdec _ h)⟩,
    fun i => by rw [Subgroup.orderOf_coe]; exact hr2 i, ?_⟩
  intro g hg hgK htg h3
  have hΦg : Φ' ⟨g, hg⟩ ∉ Pg.subgroupOf Rg := by
    intro hP
    obtain ⟨e, he, hΦe⟩ := hEP _ hP
    have hz : (⟨g, hg⟩ : (centralizer ({t} : Set Q))) * e⁻¹ ∈ zpowers tC := by
      rw [← hker', map_mul, map_inv, hΦe, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (hzmem _).mp hz |> fun h => h
    apply hgK
    have he' : (e : Q) ∈ E := Subgroup.mem_subgroupOf.mp he
    have : g = (g * (e : Q)⁻¹) * (e : Q) := by group
    rw [this]
    exact mul_mem (mem_sup_left ((hzmem _).mp hz)) (mem_sup_right he')
  have htgC : tC ∈ zpowers (⟨g, hg⟩ : (centralizer ({t} : Set Q))) := by
    obtain ⟨k, hk⟩ := htg
    exact ⟨k, Subtype.ext (by simpa [tC] using hk)⟩
  have h3C : ¬ 3 ∣ orderOf (⟨g, hg⟩ : (centralizer ({t} : Set Q))) := by
    rw [Subgroup.orderOf_mk]; exact h3
  obtain ⟨i, c, a, n, hcg⟩ := hr3 ⟨g, hg⟩ hΦg htgC h3C
  refine ⟨i, c, a, n, c.2, ?_⟩
  simpa [tC] using congrArg Subtype.val hcg

end CFSG.LeanEval.Ore.P5A
