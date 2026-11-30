import Paper7.NativeValuePacketSource
import Paper7.NativeValuePrecision

/-! A single O1 machine returns a requested native coordinate of the
immutable integral representative on every later call, including its
creation call. All original geometry and width fields are read. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files NativePhysicalSlots.File
attribute [local irreducible] Prints Relative
set_option maxHeartbeats 1500000
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages

def Packet.later (b:Packet) (w:ℕ):PermissionJetRingRegisters.AlgebraWord b.f w b.ell:=
  NativeDfsActive.Placed.reduceAt b.f w b.ell
    ((NativeOrder.numericOrder b.monic (by rw [b.degree];omega) b.ell).chosen b.p b.entry)

def Packet.array (b:Packet) (w:ℕ):ℕ→ℕ→FinitePrecision.Word w:=
  PermissionJetRingRegisters.array b.f b.monic b.degree (b.later w)

theorem Packet.later_coord (b:Packet) (w:ℕ) (q:Fin b.ell) (i:Fin (b.n+1)):
    b.array w q i=((b.coord q i).val:FinitePrecision.Word w):=by
  change PermissionJetRingRegisters.array _ _ _ (NativeDfsActive.Placed.reduceAt _ _ _ _) _ _=_
  rw [NativeDfsActive.Placed.creation,NativeDfsLeaf.FrozenInput.coordinate,PermissionJetRingRegisters.component,
    NativeWordJet.original_coordinate]
  rfl

structure Request where
  b:Packet
  w:ℕ
  le_:b.p≤w

def Request.source (r:Request) (q i:ℕ):Files.Word:=
  pair (tally r.w) (Fields.bits (r.b.raw q i))

structure Cell extends Request where
  q:Fin b.ell
  i:Fin (b.n+1)
def Cell.file (x:Cell):Files.Word:=x.toRequest.source x.q x.i
def Cell.value (x:Cell):Files.Word:=NativeBinary.encode x.w (x.b.array x.w x.q x.i)

theorem p_field {α:Type} (b:α→Packet) (q i:α→ℕ):
    Prints (fun a=>Fields.bits ((b a).raw (q a) (i a))) (fun a=>tally (b a).p):=
  rawTerm (by decide:13≤252) (fun a=>(b a).dims (q a) (i a)) (fun a=>(b a).payload) (.var 0)

theorem requested (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    Relative (CountBits.oracle O) Cell.file Cell.value:=by
  obtain ⟨C,e,count_⟩:=correct_query O standard
  have raw:Prints Cell.file (fun x=>Fields.bits (x.b.raw x.q x.i)):= (copy Cell.file).second
  have low:Prints Cell.file (fun x=>tally x.b.p):=raw.then_ (p_field (fun x:Cell=>x.b) (fun x=>x.q.val) (fun x=>x.i.val))
  have high:Prints Cell.file (fun x=>tally x.w):=(copy Cell.file).first
  have query:=raw.then_ (count_compiled C e (fun x:Cell=>x.b) (fun x=>x.q.val) (fun x=>x.i.val))
  apply (coordinate (x:=fun a:Cell=>a.b.coord a.q a.i) O query low high
    (fun a=>(Nat.zero_le _).trans_lt a.b.budget) (fun x=>x.le_) (fun a=>count_ a.b a.q a.i)).congr
  intro a
  exact congrArg (NativeBinary.encode a.w) (a.b.later_coord a.w a.q a.i).symm

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.requested
