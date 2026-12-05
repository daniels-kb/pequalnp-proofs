import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_147374 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (4557417643119689535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  let circuit : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [4]⟩,
      ⟨.and, [5, 6]⟩,
      ⟨.or, [2, 7]⟩,
      ⟨.and, [1, 8]⟩,
      ⟨.not, [9]⟩], 10⟩
  refine ⟨circuit, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit]
  · decide +kernel
