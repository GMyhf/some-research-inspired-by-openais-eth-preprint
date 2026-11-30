import Paper7.NativeDfsPacketSpinOrder
import Paper7.NativeDfsEdgeSpinFile
import Paper7.NativeDfsBoundedId
import Paper7.NativeDfsParameterTuple
/-! The saved creation frame contains the unmodified parent graph,
its public algebra/address bytes and its common dimensions. The
packet index and compressed spin word arrive in the leaf request. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphLabels NativeGraphTrial NativeGraphQuery
open Scan PortWords NativeDfsControl NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Request where
  E:ℕ
  V:ℕ
  H:ℕ
  a:ℕ
  w:ℕ
  ell:ℕ
  n:ℕ
  K:ℕ
  t:ℕ
  x:Fin E→Fin V
  y:Fin E→Fin H
  oldY:Fin E→Bool
  oldX:Fin E→Bool
  d:Fin a
  g:Fin 64
  p:Fin (packets (graphTag x y a))
  B:ℕ
  fits:p.val≤B
  words_:W a≤E+1
  privateBits:List Bool
  σ:Fin (edges x y d g)→Bool

def Request.common (a:Request):Fin 14→ℕ:=given a.E a.V a.H a.a a.w a.ell a.n a.d.val a.K 0 a.g.val a.t 0 0
def Request.values (a:Request):Fin 14→ℕ:=given a.E a.V a.H a.a a.w a.ell a.n a.d.val a.K a.p.val a.g.val a.t 0 0
def Request.base (a:Request):List Bool:=rawEdges a.x a.y a.oldY a.oldX
def Request.descriptor (a:Request):List Bool:=pair (tuple a.common) (pair a.base a.privateBits)
def Request.portword (a:Request):List Bool:=word (owner a.x a.y a.d a.g) a.p a.σ
def Request.id (a:Request):List Bool:=CircuitEncoding.Code.field a.B a.p.val
def Request.source (a:Request):List Bool:=pair a.descriptor (pair a.id a.portword)
def Request.state (a:Request):Scatter.Input:=query a.x a.y a.d a.g a.p a.σ
def Request.Y (a:Request) (i:Fin a.E):Bool:=a.state.positions (Fin.castAdd a.E i)
def Request.X (a:Request) (i:Fin a.E):Bool:=a.state.positions (Fin.natAdd a.E i)
def Request.out (a:Request):Input:=RawFamily.binarySource (by decide:14≤252) a.values (rawEdges a.x a.y a.Y a.X++a.privateBits)

theorem commonField (j:Fin 14):Prints Request.source (fun a=>tally (a.common j)):=
  (copy Request.source).first.first.then_ (tuple_field Request.common j)

theorem packetIndex:Prints Request.source (fun a=>tally a.p.val):=
  (copy Request.source).second.first.then_ (BoundedId.decoded Request.B (fun a=>a.p.val) Request.fits)

end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.packetIndex
