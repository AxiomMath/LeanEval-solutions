module

public import LeanEval.Ore.Sporadic.BFive.Fuse25Tab
public import LeanEval.Ore.Sporadic.MFive.Cover
public import Certificates.Certificate13624
public import Certificates.Certificate13625
public import CFSG.RankThree.OddKernel.SporadicKernelRestrictionB

/-!
# Fusion of the order-25 elements of `P` — chunk assembly

Assembles the eight verified chunks `f25Chunk0`–`f25Chunk7` of `Fuse25Tab` into `f25_all`:
the fusion row check holds for every index `i < 15625`.
-/

public section

namespace CFSG.KC.BM.PcFive

/-- Extract one row from a verified fusion chunk. -/
theorem f25_chunk_row {lo n : ℕ} (h : f25Chunk f25Par f25Act f25Dep f25R0 lo n = true) (i : ℕ)
    (h1 : lo ≤ i) (h2 : i < lo + n) : f25Row f25Par f25Act f25Dep f25R0 i = true := by
  have := f25Chunk_spec f25Par f25Act f25Dep f25R0 lo n h (i - lo) (by omega)
  rwa [show lo + (i - lo) = i by omega] at this

/-- The fusion row check holds for every index of the pc model. -/
theorem f25_all : ∀ i < 15625, f25Row f25Par f25Act f25Dep f25R0 i = true := by
  intro i hi
  have hr : i / 2000 = 0 ∨ i / 2000 = 1 ∨ i / 2000 = 2 ∨ i / 2000 = 3 ∨ i / 2000 = 4 ∨
      i / 2000 = 5 ∨ i / 2000 = 6 ∨ i / 2000 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h
  · exact f25_chunk_row f25Chunk0 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk1 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk2 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk3 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk4 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk5 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk6 i (by omega) (by omega)
  · exact f25_chunk_row f25Chunk7 i (by omega) (by omega)

end CFSG.KC.BM.PcFive
