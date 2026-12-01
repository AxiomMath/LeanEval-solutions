module

public import LeanEval.Ore.Sporadic.BD.P3A.PinMain

/-!
# P3A: the B-side witness conditions for the `Ψ` pinned by the Fi22 pair `(A,B)`

`hB_of_data` produces the existential statement taken by `P3AOuterR_of_exists` (d4e2e94b) from
* a Fi22 pair `(A,B)` in `Q`, a Fi22 pair `(a,b)` of permutations (both satisfying the corpus
  `fi22Presentation` relators),
* elements `C`, `D` of `Q`, permutations `c`, `d` of `fi22R` conjugating `(A,B)`, `(a,b)` by the same
  words,
* words `W i` in `C`, `D` whose permutation images are the witness permutations `wit i`, with the
  commutator and 2B facts on the `Shat` side.
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.Blueprint CFSG.Monster.Existence

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem img2_map {G H : Type*} [Group G] [Group H] (f : G ≃* H) (x y : G) :
    (fun j => f (img2 x y j)) = img2 (f x) (f y) := by
  funext j; unfold img2; split <;> rfl

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000 in
theorem hB_of_data {v w : CVert} (hw : w ∈ sphereThree v) (z : NativeSporadic.B) (A B : Shat)
    (hAQ : A ∈ vStab v ⊓ vStab w) (hBQ : B ∈ vStab v ⊓ vStab w)
    (hrS : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters, wordProd (img2 A B) r = 1)
    (hA1 : A ≠ 1) (a b : Equiv.Perm (Fin 3510)) (haR : a ∈ fi22R) (hbR : b ∈ fi22R)
    (hrP : ∀ r ∈ (TauCeti.Sporadic.fi22Presentation).relatorLetters, wordProd (img2 a b) r = 1)
    (ha1 : a ≠ 1)
    (C D : Shat) (hCQ : C ∈ vStab v ⊓ vStab w) (hDQ : D ∈ vStab v ⊓ vStab w)
    (c d : Equiv.Perm (Fin 3510)) (hcR : c ∈ fi22R) (hdR : d ∈ fi22R)
    (uCA uCB uDA uDB : List (ℕ × Bool))
    (huCA : ∀ l ∈ uCA, l.1 < 2) (huCB : ∀ l ∈ uCB, l.1 < 2)
    (huDA : ∀ l ∈ uDA, l.1 < 2) (huDB : ∀ l ∈ uDB, l.1 < 2)
    (hCA : C * A * C⁻¹ = wordProd (img2 A B) uCA) (hCB : C * B * C⁻¹ = wordProd (img2 A B) uCB)
    (hDA : D * A * D⁻¹ = wordProd (img2 A B) uDA) (hDB : D * B * D⁻¹ = wordProd (img2 A B) uDB)
    (hca : c * a * c⁻¹ = wordProd (img2 a b) uCA) (hcb : c * b * c⁻¹ = wordProd (img2 a b) uCB)
    (hda : d * a * d⁻¹ = wordProd (img2 a b) uDA) (hdb : d * b * d⁻¹ = wordProd (img2 a b) uDB)
    (W : Fin 19 → List (ℕ × Bool)) (wit : Fin 19 → ↥fi22R)
    (hperm : ∀ i, wordProd (img2 c d) (W i) = ((wit i : ↥fi22R) : Equiv.Perm (Fin 3510)))
    (hcomm : ∀ i : Fin 18, clabelS v * clabelS w * wordProd (img2 C D) (W i.castSucc) ∈
      commutatorSet Shat)
    (h16 : IsConj (babyToShat.symm ((wordProd (img2 C D) (W (Fin.last 18))) ^ 8)) z) :
    ∃ Ψ : ↥(vStab v ⊓ vStab w) ≃* ↥fi22R,
      (∀ q : ↥(vStab v ⊓ vStab w),
        ((Ψ q : ↥fi22R) : Equiv.Perm (Fin 3510)) ∈ fi22P ↔ (q : Shat) ∈ cnGroup v w) ∧
      (∀ i : Fin 18, clabelS v * clabelS w *
        ((Ψ.symm (wit i.castSucc) : ↥(vStab v ⊓ vStab w)) : Shat) ∈ commutatorSet Shat) ∧
      IsConj (babyToShat.symm (((Ψ.symm (wit (Fin.last 18)) : ↥(vStab v ⊓ vStab w)) : Shat) ^ 8)) z := by
  obtain ⟨χ, hχw, hχc⟩ := exists_chi_pair hw A B hAQ hBQ hrS hA1 a b haR hbR hrP ha1
  obtain ⟨Ψ, hΨ, hchar⟩ := exists_Psi_of_chi hw χ
  have hΨC := pin_of_chi hw A B a b χ hχw hχc Ψ hchar C hCQ c hcR uCA uCB huCA huCB hCA hCB hca hcb
  have hΨD := pin_of_chi hw A B a b χ hχw hχc Ψ hchar D hDQ d hdR uDA uDB huDA huDB hDA hDB hda hdb
  let xC : ↥(vStab v ⊓ vStab w) := ⟨C, hCQ⟩
  let xD : ↥(vStab v ⊓ vStab w) := ⟨D, hDQ⟩
  have hq : ∀ i, Ψ (wordProd (img2 xC xD) (W i)) = wit i := by
    intro i
    have h1 := map_wordProd Ψ.toMonoidHom (img2 xC xD) (W i)
    have h2 : (fun j => Ψ.toMonoidHom (img2 xC xD j)) = img2 (Ψ xC) (Ψ xD) := img2_map Ψ xC xD
    rw [h2, hΨC, hΨD] at h1
    refine h1.trans ?_
    apply Subtype.ext
    rw [wordProd_coe]
    exact hperm i
  have hsym : ∀ i, Ψ.symm (wit i) = wordProd (img2 xC xD) (W i) := fun i => by
    rw [← hq i, MulEquiv.symm_apply_apply]
  refine ⟨Ψ, hΨ, fun i => ?_, ?_⟩
  · rw [hsym, wordProd_coe]
    exact hcomm i
  · rw [hsym, wordProd_coe]
    exact h16

end CFSG.HardMathSupport.Dickson.I271
