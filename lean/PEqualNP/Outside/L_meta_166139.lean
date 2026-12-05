import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_166139 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (9838124426347416074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  let witness : Circuit :=
    ⟨[⟨.and, [4, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [4]⟩,
      ⟨.and, [7, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [10, 0]⟩], 11⟩
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
