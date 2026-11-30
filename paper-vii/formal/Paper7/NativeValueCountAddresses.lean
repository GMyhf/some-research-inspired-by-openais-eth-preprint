import Paper7.NativeDfsNumberedField
import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsPolynomialBatch
import Paper7.NativePublicNumberFiles
import Paper7.CountingBitAddress

/-! Physical word-by-word construction of the canonical bit questions
for a creation-width residue. Later high bits are zero by construction.
The one fixed batch program takes the precision from its input. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages
attribute [local irreducible] Prints

theorem field_width (n:ℕ) (nz:n≠0):Nat.clog 2 (n+1)=Fields.width n:=by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.succ_le_of_lt (Fields.width_pos n))
  · change n.log2+1≤Nat.clog 2 (n+1)
    apply (Nat.lt_clog_iff_pow_lt (by decide:1<2)).2
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_succ_of_le (Nat.pow_log_le_self _ nz)

theorem numbered {α:Type} {src:α→Files.Word} {n:α→ℕ} (val:Prints src (fun a=>tally (n a))):
    Prints src (fun a=>Fields.natField (n a)):=by
  have log_:=NativePublicNumbers.logarithm_from src (fun a=>n a+1) (fun _=>Nat.zero_lt_succ _) val.successor
  have w:Prints src (fun a=>tally (Fields.width (n a))):=by
    apply (val.ifEmpty (constant src [true]) log_).congr
    intro a
    simp only [tally,List.length_replicate]
    split_ifs with z
    · rw [z];rfl
    · rw [field_width _ z]
  exact (w.append (constant src [false])).append (binaryId src (fun a=>Fields.width (n a)) n w val (fun _=>Fields.width_pos _))

theorem tagged_address {α:Type} {src:α→Files.Word} {x:α→Input} {j:α→ℕ}
    (arg:Prints src (fun a=>Fields.bits (x a))) (idx:Prints src (fun a=>tally (j a))):
    Prints src (fun a=>CountBits.address (x a) (j a)):=by
  let pay:=fun a=>Fields.natField (j a)++Fields.bits (x a)
  have bytes:Prints src pay:=(numbered idx).append arg
  exact (((bytes.length_.append (constant src [false])).append bytes).tag true)

theorem as_record {α:Type} {src out:α→Files.Word} (p:Prints src out):
    Prints src (fun a=>Scratch.Map.record (out a)):=
  (p.then_ (substitute out (fun b=>[true,b]))).append (constant _ [false])

def queries (input:Input) (p w:ℕ):List Files.Word:=
  (List.range p).map (CountBits.address input)++List.replicate (w-p) []

theorem empty_records (n:ℕ):Scratch.Map.records (List.replicate n [])=List.replicate n false:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.replicate_succ,Scratch.Map.records,List.flatMap_cons]
    change false::Scratch.Map.records (List.replicate n [])=_
    rw [ih,List.replicate_succ]

theorem menu {α:Type} {src:α→Files.Word} {input:α→Input} {p w:α→ℕ}
    (arg:Prints src (fun a=>Fields.bits (input a))) (low:Prints src (fun a=>tally (p a)))
    (high:Prints src (fun a=>tally (w a))) (pos:∀a,0<p a):
    Computes src (fun a=>Scratch.Map.records (queries (input a) (p a) (w a))):=by
  let ctx:=fun a=>Fields.bits (input a)
  let chunk:=fun a i=>Scratch.Map.record (CountBits.address (input a) i)
  let left:=fun q:Σa,Fin (p a)=>ctx q.1
  let right:=fun q:Σa,Fin (p a)=>tally q.2.val
  have each:Computes (fun q:Σa,Fin (p a)=>pair (ctx q.1) (tally q.2.val)) (fun q=>chunk q.1 q.2.val):=
    (as_record (tagged_address (x:=fun q:Σa,Fin (p a)=>input q.1) (fst_ left right) (snd_ left right))).computes
  have body:Computes src (fun a=>NativeDfsBatch.collected (chunk a) (p a)):=
    (arg.both low).computes.then_ (Computes.batch ctx p chunk pos each)
  have measures:Prints src (fun a=>tally (w a-p a)):=by
    apply ((high.both low).then_ (difference _ _)).congr
    intro a;simp only [tally,List.length_replicate]
  have tail_:Prints src (fun a=>List.replicate (w a-p a) false):=by
    apply (measures.then_ (substitute _ (fun _=>[false]))).congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate]
  apply (body.append tail_.computes).congr
  intro a
  simp only [queries,Scratch.Map.records,List.flatMap_append,List.flatMap_map,NativeDfsBatch.collected,chunk]
  exact congrArg (List.append _) (empty_records (w a-p a)).symm

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.menu
