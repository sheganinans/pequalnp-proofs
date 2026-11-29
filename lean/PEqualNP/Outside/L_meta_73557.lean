import Mathlib
import PEqualNP.Defs

-- Share rows 3 and 4 between the tests for columns 1 and 2.
-- Column 0 accepts every row, so its input wire needs no AND gate.
theorem PEqualNP.Outside.L_meta_73557 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620325 (5 * i.val + j.val)) C := by
  refine ⟨⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [2, 10]⟩, ⟨.and, [6, 11]⟩,
    ⟨.or, [0, 10]⟩, ⟨.and, [7, 13]⟩,
    ⟨.or, [1, 2]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [8, 16]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [5, 12]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩
  ], 22⟩, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.Monotone2
    simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
