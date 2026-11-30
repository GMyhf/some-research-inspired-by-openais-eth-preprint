import SharpFixedIncidenceBank
import SharpFixedRowKinds
import SharpFixedRawFields
import SharpFixedNativeLookup
import Paper7.NativeDfsOriginalIncidences
import Paper7.NativeDfsLeafPorts
import Paper7.NativeDfsOriginArity

/- Native CP74 binding; do not report compilation until replay succeeds. -/
noncomputable section
namespace SharpETH.Fixed.NativeIncidence
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsActive
open Paper7.NativeDfsActive.History
open Paper7.NativeDfsLeaf
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

section
variable {L R n : ℕ}

/-- Edge index is the position in the globally emitted row stream.
One additional unary neutral edge is appended for each declared bit. -/
structure Input where
  live : List (Incidence.Occurrence L R)
  nonempty : 0 < (Incidence.packed [] live).length + n

def edges (q : Input (L:=L) (R:=R) (n:=n)) := (Incidence.packed [] q.live).length+n
def leftEnd (q : Input (L:=L) (R:=R) (n:=n)) : Fin (edges q) → Fin (L+n) :=
  Fin.addCases (fun j=>Fin.castAdd n (Incidence.left q.live j)) (Fin.natAdd L)
def rightEnd (q : Input (L:=L) (R:=R) (n:=n)) : Fin (edges q) → Fin (R+n) :=
  Fin.addCases (fun j=>Fin.castAdd n (Incidence.right q.live j)) (Fin.natAdd R)

def rawBank (q : Input (L:=L) (R:=R) (n:=n)) : List Bool :=
  NativeGraphTrial.rawEdges (leftEnd q) (rightEnd q) (fun _=>false) (fun _=>false)

theorem serialized_matches_native (q : Input (L:=L) (R:=R) (n:=n)) :
    rawBank q = Incidence.rawFields (leftEnd q) (rightEnd q) (fun _=>false) (fun _=>false) := by
  unfold rawBank NativeGraphTrial.rawEdges NativePhysicalSlots.File.geometry
    NativeMoment.blocks Incidence.rawFields
  rw [←List.map_coe_finRange (edges q),List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  have inside := j.isLt
  simp only [NativePhysicalSlots.File.edgeRow, NativePhysicalSlots.File.edgeIndex,
    NativePhysicalSlots.File.bitAt, dif_pos inside, Bool.false_eq_true, if_false, if_true,
    NativeGraphTrial.endpoints]
  have digits (w m : ℕ) : FiniteThreshold.digits w m = Incidence.nativeDigits w m := by
    induction w generalizing m with
    | zero => rfl
    | succ v ih => simp [FiniteThreshold.digits,Incidence.nativeDigits,ih]
  unfold CircuitEncoding.Code.field Incidence.rawRow Incidence.nativeField
  rw [digits,digits]
theorem raw_bank_length (q : Input (L:=L) (R:=R) (n:=n)) :
    (rawBank q).length = (edges q) * ((L+n).size+(R+n).size+2) :=
  NativeGraphTrial.raw_size _ _ _ _

def graphBase (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool) : OriginalGraph :=
  ⟨edges q,L+n,R+n,leftEnd q,rightEnd q,(fun _=>false),(fun _=>false),edges q,0,n+1,1,desc⟩

def graph (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool) : OriginalGraph :=
  let g:=graphBase q desc
  {g with delta:=maximum g}

theorem graph_bank (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool) :
    (graph q desc).graph.raw=rawBank q := rfl

theorem graph_degree (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool) :
    (graph q desc).delta=maximum (graph q desc) := rfl

/-- Typed raw input of the actual CP74 machine. This function does not
supply validity of the local evaluator; that is a separate proved premise. -/
def job (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (entry : Fin ((L+n)+(R+n)) → List Bool → ℕ → FinitePrecision.Word (n+1)) :
    History.Raw.Input :=
  ⟨⟨graph q desc,entry⟩,q.nonempty,rfl,graph_degree q desc⟩

/-- The instantiated scalar callbacks are clause/equality computations at
physical byte offsets. Neutral left vertices fix false, right vertices are
free. Every local polynomial has exactly its constant coefficient. -/
def localPred (kind : Fin L → Incidence.RowKind) :
    Fin ((L+n)+(R+n)) → List Bool → Bool :=
  Fin.addCases
    (Fin.addCases (fun i=>Incidence.rowEval (kind i)) (fun _=>Incidence.fixedZero))
    (Fin.addCases (fun _=>Incidence.rowEval .equal) (fun _ _=>true))

def localEntry (kind : Fin L → Incidence.RowKind)
    (i : Fin ((L+n)+(R+n))) (bits : List Bool) (j : ℕ) :
    FinitePrecision.Word (n+1) :=
  if j=0 ∧ localPred kind i bits=true then 1 else 0

def countingJob (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (kind : Fin L → Incidence.RowKind) : History.Raw.Input :=
  job q desc (localEntry kind)
theorem left_real_ports (q : Input (L:=L) (R:=R) (n:=n)) (a : Fin (edges q)→Bool) (i : Fin (L+n)) :
    NativeDfsLeaf.selected false (leftEnd q) (rightEnd q) i.val a =
      Incidence.localWord (leftEnd q) i a := by
  rw [NativeDfsLeaf.left_ports]
  rfl

theorem right_real_ports (q : Input (L:=L) (R:=R) (n:=n)) (a : Fin (edges q)→Bool) (i : Fin (R+n)) :
    NativeDfsLeaf.selected true (leftEnd q) (rightEnd q) i.val a =
      Incidence.localWord (rightEnd q) i a := by
  rw [NativeDfsLeaf.right_ports]
  rfl

theorem raw_parts (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (entry : Fin ((L+n)+(R+n)) → List Bool → ℕ → FinitePrecision.Word (n+1)) :
    (job q desc entry).payload = Files.pair (rawBank q) desc := rfl

theorem raw_payload_length (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (entry : Fin ((L+n)+(R+n)) → List Bool → ℕ → FinitePrecision.Word (n+1)) :
    (job q desc entry).payload.length =
      2*((edges q)*((L+n).size+(R+n).size+2))+1+desc.length := by
  rw [raw_parts,Product.pair_size,raw_bank_length]
  omega

theorem raw_source_length (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (entry : Fin ((L+n)+(R+n)) → List Bool → ℕ → FinitePrecision.Word (n+1)) :
    (job q desc entry).source.length =
      2*(tuple (job q desc entry).numbers).length+1+
      (2*((edges q)*((L+n).size+(R+n).size+2))+1+desc.length) := by
  unfold History.Raw.Input.source
  rw [Product.pair_size,raw_payload_length]
  omega
theorem left_callback_key (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (entry : Fin ((L+n)+(R+n)) → List Bool → ℕ → FinitePrecision.Word (n+1))
    (a : Fin (edges q) → Bool) (i : Fin (L+n)) (B : ℕ) :
    let h := (job q desc entry).job
    let j := Fin.castAdd (R+n) i
    let name := CircuitEncoding.Code.field h.g.width j.val
    Incidence.localKey B name (NativeLookup.requestBits h a j) =
      Incidence.localKey B name (Incidence.localWord (leftEnd q) i a) := by
  intro h j name
  exact congrArg (Incidence.localKey B name) (History.left_bits h.geom a i)

theorem right_callback_key (q : Input (L:=L) (R:=R) (n:=n)) (desc : List Bool)
    (entry : Fin ((L+n)+(R+n)) → List Bool → ℕ → FinitePrecision.Word (n+1))
    (a : Fin (edges q) → Bool) (i : Fin (R+n)) (B : ℕ) :
    let h := (job q desc entry).job
    let j := Fin.natAdd (L+n) i
    let name := CircuitEncoding.Code.field h.g.width j.val
    Incidence.localKey B name (NativeLookup.requestBits h a j) =
      Incidence.localKey B name (Incidence.localWord (rightEnd q) i a) := by
  intro h j name
  exact congrArg (Incidence.localKey B name) (History.right_bits h.geom a i)

#print axioms serialized_matches_native
#print axioms raw_bank_length
#print axioms raw_payload_length
#print axioms raw_source_length
#print axioms left_callback_key
#print axioms right_callback_key
end
end SharpETH.Fixed.NativeIncidence

