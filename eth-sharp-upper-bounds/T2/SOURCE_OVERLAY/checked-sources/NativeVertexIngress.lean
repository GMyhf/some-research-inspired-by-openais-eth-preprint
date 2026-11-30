import NativeSharpAdapter
import Paper7.NativeDfsArchiveIndex
import Paper7.NativeDfsFileOperations

/-! The actual CP74 root local query carries the original static
descriptor, original combined vertex ID, and original port word.
Read the selected static packet by that same physical ID, and
splice the actual port word into the grouped callback format. -/
noncomputable section
namespace SharpETH.Compact.NativeVertexIngress
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive
open NativeDfsLeaf NativeDfsActive CircuitEncoding.Code

structure Packet where
  side : Bool
  groups : Nat
  bank : List Bool
  config : List Bool

def Packet.bytes (a : Packet) := pair [a.side]
  (pair (tally a.groups) (pair a.bank a.config))
def Packet.request (a : Packet) (ports : List Bool) :=
  pair (pair (tally a.groups) (pair a.bank ports)) a.config

def payload (g : OriginalGraph) (table : Fin (g.V+g.H)→Packet) (j : Nat) : List Bool :=
  if h : j<g.V+g.H then (table ⟨j,h⟩).bytes else []

def book_for (g : OriginalGraph) (table : Fin (g.V+g.H)→Packet) :=
  book (frames g.width (g.V+g.H) (payload g table))

structure Job where
  g : OriginalGraph
  table : Fin (g.V+g.H)→Packet
  vertex : Fin (g.V+g.H)
  ports : List Bool
  sealed : g.descriptor=book_for g table

def Job.src (j : Job) :=
  pair j.g.descriptor (pair (field j.g.width j.vertex.val) j.ports)
def Job.ask (j : Job) := (j.table j.vertex).side::(j.table j.vertex).request j.ports

theorem width_covers (g : OriginalGraph) : g.V+g.H≤2^g.width := by
  have w : g.V+g.H≤g.width := by
    change g.V+g.H≤7*(g.V+g.H)+24*g.E+1
    omega
  exact (Nat.lt_two_pow_self (n:=g.V+g.H)).le.trans
    (Nat.pow_le_pow_right (by decide) w)

theorem retrieve : Prints Job.src (fun j=>(j.table j.vertex).bytes) := by
  let raw := copy Job.src
  let q := fun j : Job=>frames j.g.width (j.g.V+j.g.H) (payload j.g j.table)
  let k := fun j : Job=>FiniteThreshold.digits j.g.width j.vertex.val
  have ready : Prints Job.src (fun j=>pair (List.ofFn (k j)) (book (q j))) := by
    apply (raw.second.first.both raw.first).congr
    intro j
    change pair (field j.g.width j.vertex.val) j.g.descriptor = _
    rw [j.sealed]
    rfl
  apply (ready.then_ (read_book (fun j : Job=>j.g.width) k q)).congr
  intro j
  change read_ (FiniteThreshold.digits j.g.width j.vertex.val)
    (frames j.g.width (j.g.V+j.g.H) (payload j.g j.table)) = _
  rw [slot _ _ _ _ j.vertex.isLt (width_covers j.g)]
  unfold payload
  rw [dif_pos j.vertex.isLt]

theorem prepared : Prints Job.src Job.ask := by
  let row := retrieve
  let ports := (copy Job.src).second.second
  let flag := row.first
  let n := row.second.first
  let b := row.second.second.first
  let cfg := row.second.second.second
  exact flag.append ((n.both (b.both ports)).both cfg)

theorem query_abi (j : Job) (f : Fin (j.g.V+j.g.H)→List Bool→Jet j.g.p j.g.ell) :
    (localJob j.g f).ask j.vertex j.ports = j.src := rfl

#print axioms width_covers
#print axioms retrieve
#print axioms prepared
#print axioms query_abi
end SharpETH.Compact.NativeVertexIngress
