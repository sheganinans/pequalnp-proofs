import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68444

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  ⟨[⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.and, [15, 6]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [22, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [24, 10]⟩,
    ⟨GateOp.and, [23, 25]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [21, 26]⟩,
    ⟨GateOp.or, [27, 28]⟩,
    ⟨GateOp.or, [29, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_68444

open PEqualNP.Outside.L_meta_68444 in
theorem PEqualNP.Outside.L_meta_68444 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28564608762 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
