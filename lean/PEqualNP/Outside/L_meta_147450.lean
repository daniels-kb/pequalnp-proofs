import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147450_aux

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_147450_aux

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_147450 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      (1431635205 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨L_meta_147450_aux.witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, L_meta_147450_aux.witness]
