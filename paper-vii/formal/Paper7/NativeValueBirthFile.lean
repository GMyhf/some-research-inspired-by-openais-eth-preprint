import Paper7.NativeValueOriginalSource
import Paper7.NativeValueCreatedPacket
import Paper7.NativeDfsArchiveDispatch

/-! One canonical O1 oracle on the original stored creation record,
its actual identifier and compressed incident bits. The complete
returned word equals the ordinary recursion's frozen local reply. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.PacketPorts NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
attribute [local irreducible] Prints Relative
set_option maxHeartbeats 1400000

def Later.result (a:Later):Files.Word:=
  PermissionCoordinateInput.xBlock a.w a.c.ell (a.c.n+1)
    (PermissionJetRingRegisters.array a.c.f a.c.hm a.c.deg
      (FrozenInput.canonical a.c.f a.c.hm a.c.deg a.w a.c.entry))

theorem Later.actual (a:Later):a.request.value=a.result:=by
  let c:=a.c
  change (List.range (c.ell*(c.n+1))).flatMap _=(List.range (c.ell*(c.n+1))).flatMap _
  apply List.flatMap_congr
  intro j hj
  have hit:j<c.ell*(c.n+1):=List.mem_range.mp hj
  let u:Fin c.ell:=⟨j/(c.n+1),(Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).2 hit⟩
  let v:Fin (c.n+1):=⟨j%(c.n+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  apply congrArg (NativeBinary.encode a.w)
  exact NativeDfsActive.Placed.creation c.f c.hm c.deg c.w a.w c.ell (placed c).entry u v

theorem original (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    Relative (CountBits.oracle O) Later.source Later.result:=by
  have run_:Relative (CountBits.oracle O) (fun a:Later=>a.request.file) (fun a=>a.request.value):=
    (packet O standard).reindex Later.request
  exact (Relative.before lifted_file run_).congr Later.actual

structure Named where
  b:NativeDfsActive.Birth
  pins:Files.Word
  w:ℕ
  fit:b.z.w≤w
  ordered:pins.length=b.ports.length

def Named.job (a:Named):LocalCall.CreatedEntry:=a.b.meta a.pins a.w a.fit
def Named.later (a:Named):Later:=⟨a.b.create a.pins,a.w,a.fit⟩
def Named.file (a:Named):Files.Word:=a.job.metadata.file true

theorem named_file:Prints Named.file (fun a=>a.later.source):=by
  let data:=fun a:Named=>a.job.metadata
  have body:Prints Named.file (fun a=>pair (data a).record (data a).fields):=
    dropOne (fun _:Named=>true) (fun a=>pair (data a).record (data a).fields)
  have wid:Prints Named.file (fun a=>tally a.w):=body.second.first.first
  have req:Prints Named.file (fun a=>(data a).request):=(LocalCall.prepared true).reindex data
  have chosen:Prints Named.file (fun a=>(a.b.create a.pins).req.source):=
    req.congr (fun a=>a.b.request a.pins a.w a.fit a.ordered)
  exact wid.both chosen

theorem birth (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    Relative (CountBits.oracle O) Named.file (fun a=>a.job.result):=by
  have act:=Relative.before named_file ((original O standard).reindex Named.later)
  exact act.congr (fun _=>rfl)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.original
#print axioms Paper7.NativeValueOracle.birth
