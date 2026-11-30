import Paper7.NativeDfsGroupFrame
import Paper7.NativeDfsIssuedTicket
import Paper7.NativeDfsActiveTaylor
import Paper7.NativeDfsLeafSeeds
/-! One nonrecursive transition acts on the saved original address
cursor. A yield saves its actual successor, current sum and outer
point/probe data, then starts the group product with its genuine unit. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem advance {α:Type u} (op:Phase) {src dest:α→Word} (p:Prints src dest):
    Prints src (fun i=>(Event.advance (wrap op (dest i))).code):=((wrapped op p).tag false).tag false

theorem NodePoint.ringField (N:ℕ) (i:Fin 5):Prints NodePoint.file
    (fun z=>tally (params z.parent.site.scale (z.sheet 7) z.parent.ell N 0 i)):=by
  fin_cases i
  · exact (copy NodePoint.file).first.then_ ((NativeDfsActive.field 3).reindex NodePoint.parent)
  · exact NodePoint.field 7
  · exact (copy NodePoint.file).first.then_ ((NativeDfsActive.field 7).reindex NodePoint.parent)
  · exact constant _ (tally N)
  · exact constant _ []

theorem NodePoint.ringHead:Prints NodePoint.file (fun z=>head z.parent.site.scale (z.sheet 7) z.parent.ell):=
  emits_header NodePoint.file (by decide:5≤252) _ (NodePoint.ringField 2) 5 le_rfl

theorem NodePoint.seed (b:Bool):Prints NodePoint.file
    (fun z=>block z.parent.site.scale (z.sheet 7) z.parent.ell (if b then 1 else 0)):=by
  have request_:=Files.frame NodePoint.file (by decide:5≤252) _ (fun _=>[]) (NodePoint.ringField 0) (constant _ [])
  obtain ⟨D,o,F,A,d,clk,out⟩:=NativeDfsLeaf.Seed.ordinary b
  exact request_.raw clk (fun z=>out z.parent.site.scale (z.sheet 7) z.parent.ell)

abbrev Visit.algebra (v:Visit):Type:=v.point.algebra
section Record
attribute [local irreducible] NodePoint.algebra
structure CursorState where
  visit:Visit
  index:ℕ
  sum:visit.algebra
  continuation:Word
end Record

abbrev CursorState.v (r:CursorState):=r.visit
abbrev CursorState.c (r:CursorState):=NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk r.v.point.bank r.index
def Visit.word (v:Visit) (x:v.algebra):Word:=block v.q.s.scale v.w v.ell x
def CursorState.dims (r:CursorState):Word:=r.v.q.rootDims
def CursorState.acc (r:CursorState):Word:=r.v.word r.sum
def CursorState.tail (r:CursorState):Word:=Files.pair r.dims r.continuation
def CursorState.payload (r:CursorState) (resume:Word):Word:=Files.pair r.v.file (Files.pair resume (Files.pair r.acc r.tail))
def CursorState.source (r:CursorState):Word:=r.payload r.c.source
def CursorState.pending (r:CursorState):Word:=Files.pair r.v.file (Files.pair (Fields.bits r.c.resume) (Files.pair r.acc r.continuation))
def CursorState.group (r:CursorState):Word:=
  Files.pair (Files.pair r.v.file r.c.words) (Files.pair (r.v.word (1:Element r.v.q.s.scale r.v.w r.v.ell)) (Files.pair r.dims r.pending))
def CursorState.out (r:CursorState):Event:=
  if r.c.halt then .advance (wrap .probeDone (Files.pair r.acc r.tail))
  else if r.c.yielded then .advance (wrap .group r.group)
  else .advance (wrap .cursor (r.payload (Fields.bits r.c.resume)))

attribute [local irreducible] PermissionModulusLift.lifted NodePoint.bank NativeDfsBudget.Masked.Runtime.Cursor.Frame.bytes NativeDfsBudget.Masked.Runtime.Cursor.Frame.after

theorem CursorState.step:Prints CursorState.source (fun r=>r.out.code):=by
  have src:=copy CursorState.source
  have physical:=src.second.first.then_ (NativeDfsBudget.Masked.Runtime.Cursor.ordinary.reindex CursorState.c)
  let tail:=fun r:CursorState=>Files.pair (Fields.bits r.c.resume) r.c.words
  let flagged:=fun r:CursorState=>r.c.yielded::tail r
  have stop_:Prints CursorState.source (fun r=>[r.c.halt]):=
    physical.then_ (MaskFile.takeBit (fun r:CursorState=>r.c.halt) flagged)
  have flags:=physical.then_ (dropOne (fun r:CursorState=>r.c.halt) flagged)
  have emit_:Prints CursorState.source (fun r=>[r.c.yielded]):=flags.then_ (MaskFile.takeBit (fun r:CursorState=>r.c.yielded) tail)
  have next:=flags.then_ (dropOne (fun r:CursorState=>r.c.yielded) tail)
  have finish:=advance .probeDone src.second.second
  have skip_:=advance .cursor (src.first.both (next.first.both src.second.second))
  have saved:Prints CursorState.source CursorState.pending:=
    src.first.both (next.first.both (src.second.second.first.both src.second.second.second.second))
  have one:Prints CursorState.source (fun r=>r.v.word (1:Element r.v.q.s.scale r.v.w r.v.ell)):=
    src.first.first.first.then_ ((NodePoint.seed true).reindex (fun r:CursorState=>r.v.point))
  have start:Prints CursorState.source CursorState.group:=
    (src.first.both next.second).both (one.both (src.second.second.second.first.both saved))
  have begin_:=advance .group start
  have branched:=MaskFile.choose stop_ finish (MaskFile.choose emit_ begin_ skip_)
  apply branched.congr
  intro r;cases h:r.c.halt <;>cases j:r.c.yielded <;>simp only [CursorState.out,h,j,Bool.false_eq_true,if_false,if_true,CursorState.payload]

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.CursorState.step
