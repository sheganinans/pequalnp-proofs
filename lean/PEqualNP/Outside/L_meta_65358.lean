import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65358

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.and, [5, 13]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [9, 14]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [1, 18]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [20, 21]⟩], 22⟩

private lemma monotone : PEqualNP.MetaComplexity.Monotone2 circuit := by
  simp [PEqualNP.MetaComplexity.Monotone2, circuit]

private lemma readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 circuit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

private lemma size_bound : circuit.size ≤ 13 := by decide

private lemma represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449315 (5 * i.val + j.val)) circuit := by
  decide +kernel

end PEqualNP.Outside.L_meta_65358

theorem PEqualNP.Outside.L_meta_65358 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19449315 (5 * i.val + j.val)) C :=
  ⟨_, PEqualNP.Outside.L_meta_65358.monotone, PEqualNP.Outside.L_meta_65358.readsBack,
    PEqualNP.Outside.L_meta_65358.size_bound, PEqualNP.Outside.L_meta_65358.represents⟩
