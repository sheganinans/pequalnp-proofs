import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73259

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Rows 2 and 3 are identical, and their term shares the column 0 or 4 wire
-- with the term for row 4.
def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [0, 12]⟩,
    ⟨.and, [1, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [16, 6]⟩,
    ⟨.and, [15, 17]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [4, 19]⟩,
    ⟨.or, [13, 14]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [21, 22]⟩], 23⟩

-- The finite checks follow b3eb0234c967dd9e2d011ef4bbe511e316cf3fae,
-- lean/PEqualNP/Outside/L_meta_63020.lean, with a different circuit and table.
lemma witness_monotone : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_73259

theorem PEqualNP.Outside.L_meta_73259 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22662671 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73259.witness,
    PEqualNP.Outside.L_meta_73259.witness_monotone, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide
  · decide +kernel
