import Paper7.NativeDfsOriginTableEmpty
import Paper7.NativeDfsOriginTableCost
import Paper7.NativeDfsOriginShiftFile

/-! Pure ordinary postprocessing of the actual parent header and
already written nominal row table. The zero accumulator, exact row
pairs, every update and the final public shift are all internal. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision PermissionCoordinateInput NativeDfsControl NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

structure Problem where
  parent:Parent
  entries:List (Entry parent)

namespace Problem
def source (a:Problem):List Bool:=pair a.parent.source (recordFile a.entries)
def job (a:Problem):Job:=⟨a.parent,a.entries,fun _=>0⟩
def accumulator (a:Problem):ℕ→FinitePrecision.Word (a.parent.B+a.parent.p):=fold a.entries (fun _=>0)
def reply (a:Problem):List Bool:=words (a.parent.B+a.parent.p) a.parent.C a.accumulator
def output (a:Problem):List Bool:=words a.parent.p a.parent.C (fun i=>publicShift a.parent.p a.parent.B (a.accumulator i))
def resumed (a:Problem):List Bool:=pair a.reply a.source
def shiftDims (a:Problem):Fin 3→ℕ:=ShiftFile.params a.parent.B a.parent.p a.parent.C

theorem initialized:Prints source (fun a=>a.job.source):=by
  have raw:Prints source (fun a=>a.parent.source):=(copy source).first
  have zero:=raw.then_ (Parent.initial.reindex Problem.parent)
  exact (copy source).second.both zero

theorem fields (t:Term 7):Prints resumed (fun a=>tally (t.eval a.parent.params)):=
  (copy resumed).second.first.then_ (rawTerm (by decide:7≤252) (fun a:Problem=>a.parent.params) (fun _=>[]) t)

theorem dimensions (j:Fin 3):Prints resumed (fun a=>tally (a.shiftDims j)):=by
  fin_cases j
  · exact (fields Parent.commonT).congr (fun a=>congrArg tally (Parent.common_measured a.parent))
  · exact fields (.var 5)
  · exact fields (.var 6)

theorem finish:Prints resumed output:=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=ShiftFile.ordinary
  have request:=frame resumed (by decide:3≤252) shiftDims reply dimensions (copy resumed).first
  exact request.raw time (fun a=>run_ a.parent.B a.parent.p a.parent.C a.accumulator)

theorem ordinary:∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀a:Problem,
    let P:=C*(a.source.length+1)^e
    ∃u≤P,FileCall.Returns Z o (Fields.word a.source) (Fields.word a.output) u P:=by
  obtain ⟨D,d,A,i,run_⟩:=any
  obtain ⟨Z,o,B,b,join_⟩:=callback initialized finish D d
  obtain ⟨K,k,acc_bound⟩:=Parent.accumulator_bound
  have fee:PolyBound (fun n=>B*(n+K*(n+1)^k+1)^b+A*(2*n+K*(n+1)^k+2)^i):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro a
  let n:=a.source.length
  have parent_size:a.parent.source.length≤n:=by
    change a.parent.source.length≤(pair a.parent.source (recordFile a.entries)).length
    rw [NativeDfsLeaf.Product.pair_size]
    omega
  have records_size:(recordFile a.entries).length≤n:=by
    change (recordFile a.entries).length≤(pair a.parent.source (recordFile a.entries)).length
    rw [NativeDfsLeaf.Product.pair_size]
    omega
  have accsize:a.parent.C*(a.parent.B+a.parent.p)≤K*(n+1)^k:=
    (acc_bound a.parent).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right parent_size 1) k))
  have statesize:a.job.source.length≤2*n+K*(n+1)^k+1:=by
    change (state a.entries (fun _=>0)).length≤_
    rw [state_size]
    omega
  have replysize:a.reply.length≤K*(n+1)^k:=by rw [reply,bytes];exact accsize
  obtain ⟨t,ht,returned⟩:=run_ a.job
  obtain ⟨u,hu,done_⟩:=join_ a t (A*(a.job.source.length+1)^i) returned
  have local_:B*(n+a.reply.length+1)^b≤B*(n+K*(n+1)^k+1)^b:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
  have fold_:A*(a.job.source.length+1)^i≤A*(2*n+K*(n+1)^k+2)^i:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) i)
  have total:B*(n+K*(n+1)^k+1)^b+A*(2*n+K*(n+1)^k+2)^i≤C*(n+1)^e:=pay n
  refine ⟨u,?_,space_mono done_ ?_⟩
  · change u≤C*(n+1)^e
    change u≤B*(n+a.reply.length+1)^b+t at hu
    omega
  · change B*(n+a.reply.length+1)^b+A*(a.job.source.length+1)^i≤C*(n+1)^e
    omega

end Problem
end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.Problem.ordinary
