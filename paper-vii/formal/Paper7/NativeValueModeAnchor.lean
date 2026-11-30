import Paper7.NativeValueMenuAddress
import Paper7.NativeValueMenuZero
import Paper7.NativeValueModeSum

/-! A tuple query starts with the actual live parent, ordinal, root
dimensions and its initial group limit. Its bare file needs no example
tuple, completed child table, or uncharged list of feasible tuples. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModePool
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsBudget.Masked.Runtime
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes Stage
set_option maxHeartbeats 1000000

structure Anchor where
  h:Direct.Problem
  v:Visit
  positive:0<v.w
  hist:Trace h.g v.q.z.node
  ok:Consistent h.g v.q.z.node hist
  limit:Fin 65
abbrev Anchor.f (a:Anchor):=a.v.point.bank
abbrev Anchor.Guess (a:Anchor):=MenuCodec.Guess a.f
def Anchor.source (a:Anchor):Files.Word:=pair (pair a.v.q.rootDims a.v.file) (tally a.limit.val)
def Anchor.job (a:Anchor) (p:a.f.Pick):GroupProduct.Job:=⟨⟨a.h,⟨a.v,a.positive,p⟩,a.hist,a.ok⟩,a.limit⟩
def Anchor.at_ (a:Anchor) (x:a.Guess):GroupProduct.Job:=a.job (MenuCodec.pick a.f x)
def Anchor.zero (a:Anchor):=a.at_ (MenuCodec.blank a.f)
def Anchor.stored (a:Anchor) (p:a.f.Pick):Files.Word:=(a.job p).z.address

theorem Anchor.address (a:Anchor) (x:{x:a.Guess//MenuCodec.yes a.f x=true}):MenuCodec.rawAddress ⟨a.f,x.val⟩=
    a.stored (MenuCodec.decoded a.f x):=by
  have eq:=MenuCodec.original a.f x
  apply eq.trans;unfold Anchor.stored Anchor.job Ticket.address
  have h:a.f.n+1=a.v.w:=Nat.sub_add_cancel a.positive
  exact congrArg (NativePhysicalSlots.File.addressFile (NativePhysicalSlots.Packing.labels a.v.q.s.tag) a.v.q.d
    (NativeDfsBudget.Original.address (NativePhysicalSlots.symbols (NativePhysicalSlots.Packing.labels a.v.q.s.tag) a.v.q.d) (MenuCodec.decoded a.f x).val)) (congrArg Nat.size h)

variable {α:Type} (base:α→Anchor) (ctx:α→Files.Word)
def src (a:α):Files.Word:=pair (base a).source (ctx a)
abbrev Guesses:=(a:α)×(base a).Guess
def tupleFile (u:Guesses base):Files.Word:=pair (src base ctx u.1) (List.ofFn u.2)
def frame_ (u:Guesses base):MenuCodec.V:=⟨(base u.1).f,u.2⟩
def jobs (u:Guesses base):GroupProduct.Job:=(base u.1).at_ u.2

theorem cursor:Prints (src base ctx) (fun a=>MenuWeights.src (base a).f):=
  (copy (src base ctx)).first.first.second.then_ (Visit.point_.reindex (fun a=>(base a).v)) |>.then_
    (NodePoint.cursor.reindex (fun a=>(base a).v.point))

theorem width:Prints (src base ctx) (fun a=>tally (ChoiceGrid.N MenuCodec.grid (base a).f)):=by
  let f:=fun a=>(base a).f
  exact (cursor base ctx).then_ ((ChoiceGrid.multiply MenuCodec.limits.rows MenuCodec.limits.cols).reindex f)

theorem original_code:Prints (tupleFile base ctx) (fun u=>ChoiceGrid.source MenuCodec.grid (frame_ base u)):=
  ((copy (tupleFile base ctx)).first.then_ ((cursor base ctx).reindex Sigma.fst)).both (copy (tupleFile base ctx)).second

theorem flag:Prints (tupleFile base ctx) (fun u=>[MenuCodec.yes (base u.1).f u.2]):=
  (original_code base ctx).then_ (MenuCodec.checker.reindex (frame_ base))

theorem checked_address:Prints (tupleFile base ctx) (fun u=>((jobs base u).z).address):=by
  let s:=tupleFile base ctx;let f:=fun u:Guesses base=>(base u.1).f
  have input:=original_code base ctx
  have zeros:Prints s (fun u:Guesses base=>List.ofFn (MenuCodec.blank (f u))):=by
    apply ((copy s).second.then_ (substitute _ (fun _=>[false]))).congr;intro u
    rw [←List.map_eq_flatMap,List.map_const',List.length_ofFn,MenuCodec.blank_words,List.ofFn_const]
  have corrected:Prints s (fun u=>List.ofFn (MenuCodec.screened (f u) u.2).val):=by
    apply (MaskFile.choose (flag base ctx) (copy s).second zeros).congr;intro u
    change (if MenuCodec.yes (f u) u.2=true then List.ofFn u.2 else List.ofFn (MenuCodec.blank (f u)))=List.ofFn (MenuCodec.screened (f u) u.2).val
    unfold MenuCodec.screened
    by_cases h:MenuCodec.yes (f u) u.2=true
    · rw [if_pos h,dif_pos h]
    · rw [if_neg h,dif_neg h]
  let chosen:=fun u:Guesses base=>MenuCodec.screened (f u) u.2
  have wires:= (input.first.both corrected).then_ (MenuCodec.bytes.reindex (fun u:Guesses base=>⟨f u,(chosen u).val⟩))
  exact wires.congr (fun u=>(base u.1).address (chosen u))

theorem ticket:Prints (tupleFile base ctx) (GroupProduct.raw (jobs base)):=by
  let s:=tupleFile base ctx;let a:Prints s (fun u=>(base u.1).source):=(copy s).first.first
  exact (a.first.first.both (a.first.second.both (checked_address base ctx))).both a.second

end Paper7.NativeValueOracle.ModePool
#print axioms Paper7.NativeValueOracle.ModePool.ticket
