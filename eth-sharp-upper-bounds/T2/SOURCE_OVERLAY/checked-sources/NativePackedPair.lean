import NativePortFilter
import NativeBlockDecode

/-! Connect the actual CP74 left and right port words to one
polynomial-time compact block decoder using supplied aligned labels
and Pascal table, with explicit invalid-rank response. -/
noncomputable section
namespace SharpETH.Compact.NativePackedPair
open Paper7 NativeDfsControl.Files
open NativePortFilter

structure Job where
  port : LeftPair
  N : Nat
  d : Nat
  limited : d≤N
  width : port.out.length = Nat.clog 2 (N.choose d)

def Job.block (j : Job) : NativeBlockDecode.Job := ⟨j.N,j.d,j.port.out,j.limited,j.width⟩
def Job.frame (j : Job) := pair (tally (j.N+1))
  (pair (PascalFrame.bank j.N) (tally j.d))
def Job.ask (right : Bool) (j : Job) := pair j.frame
  ((if right then LeftPair.rightActual else LeftPair.leftActual) j.port)

theorem paired (right : Bool) : Computes (Job.ask right) (fun j=>j.block.answer) := by
  have source := copy (Job.ask right)
  have P : Prints (Job.ask right) (fun j=>tally (j.N+1)) := source.first.first
  have B : Prints (Job.ask right) (fun j=>PascalFrame.bank j.N) := source.first.second.first
  have D : Prints (Job.ask right) (fun j=>tally j.d) := source.first.second.second
  have W : Prints (Job.ask right) (fun j=>j.port.out) := by
    cases right with
    | false => exact source.second.then_ (actual_left.reindex Job.port)
    | true => exact source.second.then_ (actual_right.reindex Job.port)
  have prep : Prints (Job.ask right) (fun j=>j.block.source) := P.both (B.both (D.both W))
  exact prep.computes.then_ (NativeBlockDecode.decoded.reindex Job.block)

#print axioms paired
end SharpETH.Compact.NativePackedPair
