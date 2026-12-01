module

public import LeanEval.Ore.Sporadic.M3B.Normal3.Codes
public import LeanEval.Ore.Sporadic.M3B.Rho

/-!
# M-3B P10′: words in `gen1, gen2, gen3` and their codes

Letters `1, 2, 3` are `gen1, gen2, gen3`, negative letters their inverses; `Wg w` is the product
read left to right and `Wc w` its code.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.N3

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.LeanEval.Ore.Sporadic

abbrev GLt := GL (Fin 12) (ZMod 3)

/-- The identity matrix's code. -/
@[expose] def cId : ℕ := 21430172143725346418968500989855613809354835630347407188443175799597528649923314805474149620310482181806190835250367481459713185777057465239904364478363121394359185319064872479863668113731868518030197624397599708642937080480489472158984644139475262991727803908648782863221888313486097360232629911158785

/-- The code of `-1`. -/
@[expose] def cNeg : ℕ := 42860344287450692837937001979711227618709671260694814376886351599195057299846629610948299240620964363612381670500734962919426371554114930479808728956726242788718370638129744959727336227463737036060395248795199417285874160960978944317969288278950525983455607817297565726443776626972194720465259822317570

/-- Codes of `gen1, gen2, gen3`. -/
@[expose] def cGen : ℕ → ℕ := fun i =>
  ([21765018583471054956764884925736576884481832315389611193687652365586185022733266689090013937245072145757030813807330209963008945307015963120536704617396014056664129419458333439664525936180369085879633506227749107416287214440231115974428463138320818082617592857921224776352872597887101396426726767100034,
    21431480218721361283872124270213570875558228507732137542353441778922314240280576883992765714557664611205377112911868167865476333363770096373918427835083557173759039550311701017248330925794538570048130213372777733593743742039351658632084908639524403642827730975952717678292293600542101128264688026517506,
    167443737744681701224218725859744515918775004901267146442127412976987381833259245489448884575155045118774099577575145169564776159909945866809760200268577397524700229307517234501944880258824700668332643647054607919658424241079194342507094565954293281943204174721436104050371314082345081198066010193922] : List ℕ).getD i 0

/-- Codes of the inverses. -/
@[expose] def cGeni : ℕ → ℕ := fun i =>
  ([21600211431242326417207019111003826786045668505041575859674012477058591225270219458641532641420558956036120056631034932196212187209679770209757165239283362147086897420342128282641403648117556161431476042564314009269510554527622974803321109707103032773697794604248202667271225253537182589073487424389122,
    42861662501305810958166554306264440726835283240559364669331410081913542541668982702186980828366662813921680879901387950364252157471670915343069207981020470377379406610319487873048251902315595022363091269824786286014835324752773421303244519202298577369033235772670128276484368713427778111322249687498880,
    21597605663381598679933812779616539373679490431671906125902462346834840788878739941972312863614410145337977629431424892527459359539821059508561765059150819631015585354854162626626416207230664858630096980182854973139543155909227781687729963633194829842383230025913052344657418809435265295796234692329474] : List ℕ).getD i 0

@[expose] noncomputable def genU : ℕ → GL (Fin 12) (ZMod 3) := fun i =>
  if i = 0 then gen1 else if i = 1 then gen2 else gen3

theorem cGen_ok : ∀ i < 3, cMat ((genU i : GL (Fin 12) (ZMod 3)) : Mat) = cGen i ∧
    cMat (((genU i)⁻¹ : GL (Fin 12) (ZMod 3)) : Mat) = cGeni i := by
  decide +kernel

theorem cId_ok : cMat (1 : Mat) = cId := by decide +kernel

theorem cNeg_ok : cMat (-1 : Mat) = cNeg := by decide +kernel

/-- Code of a letter. -/
@[expose] def lc (l : ℤ) : ℕ :=
  if l > 0 then cGen (l.toNat - 1) else cGeni ((-l).toNat - 1)

/-- The letter as a group element (letters outside `±1, ±2, ±3` are `1`). -/
@[expose] noncomputable def lg (l : ℤ) : GL (Fin 12) (ZMod 3) :=
  if l = 1 ∨ l = 2 ∨ l = 3 then genU (l.toNat - 1) else
  if l = -1 ∨ l = -2 ∨ l = -3 then (genU ((-l).toNat - 1))⁻¹ else 1

@[expose] def Wc (w : List ℤ) : ℕ := w.foldl (fun c l => mm c (lc l)) cId

@[expose] noncomputable def Wg (w : List ℤ) : GL (Fin 12) (ZMod 3) := w.foldl (fun r l => r * lg l) 1

theorem lc_ok (l : ℤ) (h : l ∈ [1, 2, 3, -1, -2, -3]) : cMat ((lg l : GL (Fin 12) (ZMod 3)) : Mat) = lc l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (cGen_ok 0 (by norm_num)).1
  · exact (cGen_ok 1 (by norm_num)).1
  · exact (cGen_ok 2 (by norm_num)).1
  · exact (cGen_ok 0 (by norm_num)).2
  · exact (cGen_ok 1 (by norm_num)).2
  · exact (cGen_ok 2 (by norm_num)).2

theorem Wg_foldl (w : List ℤ) (hw : ∀ l ∈ w, l ∈ [1, 2, 3, -1, -2, -3]) :
    ∀ (r : GL (Fin 12) (ZMod 3)) (c : ℕ), cMat (r : Mat) = c →
      cMat ((w.foldl (fun r l => r * lg l) r : GL (Fin 12) (ZMod 3)) : Mat) =
        w.foldl (fun c l => mm c (lc l)) c := by
  induction w with
  | nil => intro r c h; exact h
  | cons l w ih =>
    intro r c h
    simp only [List.foldl_cons]
    refine ih (fun x hx => hw x (by simp [hx])) _ _ ?_
    rw [Units.val_mul, cMat_mul, h, lc_ok l (hw l (by simp))]

theorem cMat_Wg (w : List ℤ) (hw : ∀ l ∈ w, l ∈ [1, 2, 3, -1, -2, -3]) :
    cMat ((Wg w : GL (Fin 12) (ZMod 3)) : Mat) = Wc w :=
  Wg_foldl w hw 1 cId (by rw [Units.val_one]; exact cId_ok)

theorem Wg_mem (R : Subgroup (GL (Fin 12) (ZMod 3))) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R)
    (h3 : gen3 ∈ R) (w : List ℤ) : Wg w ∈ R := by
  have hG : ∀ i, genU i ∈ R := by
    intro i
    unfold genU
    split_ifs
    exacts [h1, h2, h3]
  have hl : ∀ l, lg l ∈ R := by
    intro l
    unfold lg
    split_ifs
    exacts [hG _, R.inv_mem (hG _), R.one_mem]
  have : ∀ (r) (w : List ℤ), r ∈ R → w.foldl (fun r l => r * lg l) r ∈ R := by
    intro r w
    induction w generalizing r with
    | nil => exact id
    | cons l w ih => intro hr; exact ih _ (R.mul_mem hr (hl l))
  exact this 1 w R.one_mem

end CFSG.LeanEval.Ore.M3B.N3
