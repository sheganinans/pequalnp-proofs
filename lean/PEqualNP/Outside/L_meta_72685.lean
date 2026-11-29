import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72685

-- Wire 5 covers the full first column. The other edges form three row groups.
def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [6, 9]⟩,
    ⟨.and, [0, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 16]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_72685

theorem PEqualNP.Outside.L_meta_72685 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559271 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72685.circuit, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_72685.circuit]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
