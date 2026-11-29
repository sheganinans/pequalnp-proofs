import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75949

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The witness is from lean/PEqualNP/Outside/L_meta_66338.lean at
-- 8e6fb8f5e6a6a867b4e8892e1bca9b0e49355715; its list has only 17 gates.
def witness : Circuit := ⟨[
  ⟨.or, [8, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 12]⟩,
  ⟨.or, [7, 9]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [10, 14]⟩,
  ⟨.or, [13, 15]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [14, 0]⟩,
  ⟨.and, [12, 1]⟩, ⟨.and, [17, 2]⟩, ⟨.and, [16, 3]⟩,
  ⟨.and, [18, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 23]⟩,
  ⟨.or, [24, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

theorem witnessMonotone : Monotone2 witness := by
  intro g hg
  change g ∈ witness.gates at hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_75949

theorem PEqualNP.Outside.L_meta_75949 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29449742630 (6 * i.val + j.val)) C := by
  open PEqualNP.Outside.L_meta_75949 in
  exact ⟨witness, witnessMonotone, by decide, by decide, by decide +kernel⟩
