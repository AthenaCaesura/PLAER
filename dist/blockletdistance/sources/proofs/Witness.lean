import BlockletDistance.Statements

theorem BlockletDistance.Proofs.witness : BlockletDistance.witness_statement := by
  unfold BlockletDistance.witness_statement BlockletDistance.PassesProductChecks
    BlockletDistance.FlipsProductLogical
  decide
