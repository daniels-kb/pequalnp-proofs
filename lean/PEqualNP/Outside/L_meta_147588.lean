import PEqualNP.Library.Helpers.ReplayColExpr

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Library.Helpers.Replay PEqualNP.Library.Helpers.ReplayColExpr

private def witness : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 1]⟩], 9⟩

theorem PEqualNP.Outside.L_meta_147588 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (4919127337762832448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨witness, fanInTwoB_sound (by decide), by decide, ?_⟩
  exact wire_of_expr 9 4919127337762832448 (by decide) (by decide +kernel) (fun _ => rfl)
