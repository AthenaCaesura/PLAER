import Plaer.Check
import BlockletDistance.Statements

theorem BlockletDistance.Proofs.witness : BlockletDistance.witness_statement := by
  unfold BlockletDistance.witness_statement BlockletDistance.PassesProductChecks
    BlockletDistance.FlipsProductLogical
  decide


#plaer_check_proof BlockletDistance.witness_statement BlockletDistance.Proofs.witness
