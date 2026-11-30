import Paper7.RegionRamMemory
import Paper7.NativeDfsPolynomialBatch
/-! The ordinary head writes the complete sequence of compact bit
addresses. The RAM adapter consumes the self-delimiting sequence in
order, issuing one bit instruction for every emitted address. -/
noncomputable section
set_option maxHeartbeats 1200000
namespace Paper7.RegionHierarchy.Deployment.Ram
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def split (n:ℕ):Word→Word×Word
  | []=>([],[])
  | true::bs=>split (n+1) bs
  | false::bs=>(bs.take n,bs.drop n)

theorem split_header (n k:ℕ) (bs:Word):split n (Fields.unary k++bs)=(bs.take (n+k),bs.drop (n+k)):=by
  induction k generalizing n with
  | zero=>simp [Fields.unary,split]
  | succ k ih=>
    change split n (List.replicate (k+1) true++[false]++bs)=_
    rw [List.replicate_succ];change split (n+1) (Fields.unary k++bs)=_
    rw [ih,show n+1+k=n+(k+1) by omega]

theorem split_pair (a b:Word):split 0 (pair a b)=(a,b):=by
  change split 0 (Fields.unary a.length++(a++b))=_
  rw [split_header];simp

theorem pair_unique {a b c d:Word} (h:pair a b=pair c d):a=c ∧ b=d:=by
  have z:=congrArg (split 0) h;rw [split_pair,split_pair] at z;exact Prod.mk.inj z

def decode : ℕ→Word→List Word
  | 0,_=>[]
  | n+1,w=>if w=[] then [] else let p:=split 0 w;p.1::decode n p.2

def stream (ks:List Word):Word:=ks.flatMap (fun k=>pair k [])
theorem stream_cons (k:Word) (ks:List Word):stream (k::ks)=pair k (stream ks):=by
  change (Fields.unary k.length++(k++[]))++stream ks=Fields.unary k.length++(k++stream ks)
  simp only [List.append_nil,List.append_assoc]
theorem stream_length (ks:List Word):ks.length≤(stream ks).length:=by
  induction ks with
  | nil=>rfl
  | cons k ks ih=>rw [stream_cons,Product.pair_size,List.length_cons];omega

theorem decoded (ks:List Word) (n:ℕ) (room:ks.length≤n):decode n (stream ks)=ks:=by
  induction ks generalizing n with
  | nil=>cases n <;>rfl
  | cons k ks ih=>
    cases n with
    | zero=>simp at room
    | succ n=>
      have live:pair k (stream ks)≠[]:=fun h=>by have:=congrArg List.length h;rw [Product.pair_size,List.length_nil] at this;omega
      rw [stream_cons,decode,if_neg live,split_pair];exact congrArg (k::·) (ih n (Nat.le_of_succ_le_succ room))

def keys (q:Demand.Query):List Word:=
  (List.range (width q.x ⟨q.v,q.live⟩)).map (fun j=>byte q.x.limit q.v j q.pins)

def outputTerm:Term 1:=
  let a:=(Term.var 0).plus (.constant 2);let b:=((Term.constant 16).times (a.times a)).plus (.constant 1)
  (((b.times b).plus (.constant 1)).plus (.constant 1))

theorem output_width:Computes Demand.Query.file (fun q=>tally (width q.x ⟨q.v,q.live⟩)):=by
  let fields:=fun r:Row=>(![r.region.budget]:Fin 1→ℕ)
  have w:=term Row.state (by decide:1≤252) fields (fun i=>Fin.cases (Row.field 1) (fun i=>i.elim0) i) outputTerm
  apply Demand.prepared.then_ (((w.computes).reindex Demand.Query.row).congr _)
  intro q
  simp only [fields,outputTerm,Term.plus,Term.eval,Bin.eval,Term.times_value,Matrix.cons_val_zero,width,NativeIntegerCRT.width,
    NormalBarrier.Isolation.cap,pow_two,Function.comp_apply,Demand.Query.row]

abbrev Offset:=Σq:Demand.Query,Fin (width q.x ⟨q.v,q.live⟩)
def Offset.file (p:Offset):Word:=pair p.1.file (tally p.2.val)
def Offset.key (p:Offset):Word:=byte p.1.x.limit p.1.v p.2.val p.1.pins

attribute [local irreducible] Files.Prints Files.Computes NativeIntegerCRT.width
theorem one_key:Prints Offset.file Offset.key:=by
  let body:=fun (p:Offset)=>p.1.file
  let nr:=fun p:Offset=>tally p.2.val
  have query:Prints Offset.file body:=fst_ body nr
  have index_:Prints Offset.file nr:=snd_ body nr
  let src:=fun p:Offset=>p.1.x.original
  let suffix:=fun p:Offset=>pair (tally p.1.v) p.1.pins
  have source_:Prints Offset.file src:=query.then_ (fst_ src suffix)
  have tagged:Prints Offset.file suffix:=query.then_ (snd_ src suffix)
  have u:Prints Offset.file (fun p=>tally p.1.x.limit):=source_.length_.successor.successor
  have vid:Prints Offset.file (fun p=>tally p.1.v):=tagged.then_ (fst_ (fun p:Offset=>tally p.1.v) (fun p=>p.1.pins))
  have pins:Prints Offset.file (fun p=>p.1.pins):=tagged.then_ (snd_ (fun p:Offset=>tally p.1.v) (fun p=>p.1.pins))
  exact byte_file (fun p:Offset=>p.1.x.limit) (fun p=>p.1.v) (fun p=>p.2.val) (fun p=>p.1.pins)
    (fun p=>name_bound p.1.x _ p.1.live) (fun p=>p.2.isLt.le.trans (width_le p.1.x _)) u vid index_ pins

theorem print_keys:Computes Demand.Query.file (fun q=>stream (keys q)):=by
  let sz:=fun q:Demand.Query=>width q.x ⟨q.v,q.live⟩
  let one:=fun (q:Demand.Query) j=>pair (byte q.x.limit q.v j q.pins) []
  have calls:Computes Offset.file (fun p=>one p.1 p.2.val):=(one_key.both (constant Offset.file [])).computes
  have loop:=Computes.batch Demand.Query.file sz one (fun q=>Nat.succ_pos _) calls
  have pre:Computes Demand.Query.file (fun q=>pair q.file (tally (sz q))):=(copy Demand.Query.file).computes.both output_width
  apply pre.then_ (loop.congr _)
  intro q;simp only [stream,keys,List.flatMap_map,NativeDfsBatch.collected,one,sz]

def readWire (m:Tables.Memory) (w:Word):Word:=(decode w.length w).map m
theorem read_wire (m:Tables.Memory) (q:Demand.Query):
    readWire m (stream (keys q))=(read m q.x.limit q.v q.pins (width q.x ⟨q.v,q.live⟩)).1:=by
  rw [readWire,decoded _ _ (stream_length _),read,Tables.read_bits,keys,List.map_map]
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_ofFn])
  intro i hi hj;simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply,Nat.zero_add]

end Paper7.RegionHierarchy.Deployment.Ram
#print axioms Paper7.RegionHierarchy.Deployment.Ram.print_keys
#print axioms Paper7.RegionHierarchy.Deployment.Ram.read_wire
