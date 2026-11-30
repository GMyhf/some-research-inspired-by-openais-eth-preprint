import Paper7.RegionRamPhysicalStack
import Paper7.RegionRamCursor
/-! Single input-independent bit-RAM program. Its outer driver uses
ordinary standard-file machines to initialize the bare file, materialize
a query, start its stack, print its complete output addresses, and
advance the actual cursor. Only the bit RAM persists between entries. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Piece {α:Type} (src out:α→Word) where
  code:Routine
  A:ℕ
  e:ℕ
  runs:∀a,let P:=A*((src a).length+1)^e;∃t≤P,code.takes (src a) (out a) t P

theorem piece {α:Type} {src out:α→Word} (written:Computes src out):Nonempty (Piece src out):=by
  obtain ⟨D,o,A,e,go⟩:=written;exact ⟨⟨⟨D,o⟩,A,e,go⟩⟩

def rowFile (r:Row):Word:=pair r.origin (pair (tally r.name) r.address)
def pile (start:ℕ) (q:Word):Word:=StackFile.current (Demand.Frames.enter start q) []

structure Program where
  boot:Routine
  query:Routine
  start:Routine
  keys:Routine
  next:Routine
  op:Routine
  reader:Routine
  head:Demand.RamEngine.Handler

structure Control (D:Decider) (d:Fin D.k) where
  core:Demand.RamEngine.Core D d
  reader:Demand.RamEngine.Reader core.load
  head:Demand.RamEngine.Handler
  boot:Piece Source.original original
  query:Piece (fun r:Row=>false::r.state) rowFile
  start:Piece (id:Word→Word) (pile core.start)
  emit:Piece Demand.Query.file (fun q=>stream (Ram.keys q))
  advance:Piece (fun c:Cursor=>(clean c).input) (fun c=>(clean c).result)

def Control.program {D:Decider} {d:Fin D.k} (z:Control D d):Program:=
  ⟨z.boot.code,z.query.code,z.start.code,z.emit.code,z.advance.code,z.core.op,z.reader.device,z.head⟩

theorem controller (D:Decider) (d:Fin D.k):Nonempty (Control D d):=by
  obtain ⟨c⟩:=Demand.RamEngine.installed D d
  obtain ⟨r⟩:=Demand.RamEngine.reader c.load;obtain ⟨h⟩:=Demand.RamEngine.handler
  have stack:Prints (id:Word→Word) (pile c.start):=((Demand.Frames.enter_file c.start (copy (id:Word→Word))).both (constant id [])).tag false
  obtain ⟨start⟩:=piece stack.computes
  obtain ⟨boot⟩:=piece begun.computes
  obtain ⟨query⟩:=piece input_query.computes
  obtain ⟨emit⟩:=piece print_keys
  obtain ⟨next⟩:=piece next_file.computes
  exact ⟨⟨c,r,h,boot,query,start,emit,next⟩⟩

def overhead (src q root out wire dst:Word):ℕ:=4*(src.length+q.length+root.length+out.length+wire.length+dst.length+1)
def Visit (z:Program) (C W:ℕ) (src next:Word) (m m':Tables.Memory) (t:ℕ):Prop:=
  src.head?=some false ∧ ∃q root out wire i j k l n,
    z.query.takes src q i W ∧ z.start.takes q root j W ∧
    Demand.RamEngine.Path z.head z.op z.reader m C W root (true::out) k ∧
    z.keys.takes q wire l W ∧ (instructions wire).length=out.length ∧
    (∀addr∈instructions wire,2^addr.length≤C) ∧ m'=writeWire m wire out ∧
    z.next.takes src next n W ∧ t=i+j+k+l+n+transfers wire+overhead src q root out wire next

inductive Loop (z:Program) (C W:ℕ):Word→Tables.Memory→Tables.Memory→ℕ→Prop
  | stopped (src:Word) (m:Tables.Memory) (halt:src.head?=some true):Loop z C W src m m 0
  | step {src next:Word} {m m' final:Tables.Memory} {t u:ℕ}:
      Visit z C W src next m m' t→Loop z C W next m' final u→Loop z C W src m final (t+u)

def Runs (z:Program) (src:Word) (C W:ℕ) (final:Tables.Memory) (t:ℕ):Prop:=
  ∃first v u,z.boot.takes src first v W ∧ Loop z C W first (fun _=>false) final u ∧ t=v+u

theorem Visit.space {z:Program} {C W S t:ℕ} {a b:Word} {m m':Tables.Memory} (act:Visit z C W a b m m' t)
    (le:W≤S):Visit z C S a b m m' t:=by
  obtain ⟨flag,q,root,out,wire,i,j,k,l,n,get,start,play,form,bits,cells,wrote,next_,time⟩:=act
  exact ⟨flag,q,root,out,wire,i,j,k,l,n,space_mono get le,space_mono start le,play.space le,
    space_mono form le,bits,cells,wrote,space_mono next_ le,time⟩

theorem Loop.space {z:Program} {C W S t:ℕ} {src:Word} {m m':Tables.Memory} (go:Loop z C W src m m' t)
    (le:W≤S):Loop z C S src m m' t:=by
  induction go with
  | stopped src m halt=>exact .stopped src m halt
  | step act _ ih=>exact .step (act.space le) ih

theorem Runs.space {z:Program} {C W S t:ℕ} {src:Word} {m:Tables.Memory} (go:Runs z src C W m t)
    (le:W≤S):Runs z src C S m t:=by
  obtain ⟨x,v,u,act,loop,fee⟩:=go;exact ⟨x,v,u,space_mono act le,loop.space le,fee⟩

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.controller
