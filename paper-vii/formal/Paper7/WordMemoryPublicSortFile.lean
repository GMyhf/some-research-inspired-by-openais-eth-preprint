import Paper7.WordMemoryPublicBinary
import Paper7.DNNFOriginalBitWriter
import Paper7.WordMultiTapeEmitterPhysical

/-! A width-independent binary format for the actual public Batcher
schedule. A length-prefixed file preserves stage order and both
backward/forward wire coordinates; each coordinate is a shortest
self-delimiting binary numeral. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open BitStream MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
namespace File
def fields : Event→Bool×ℕ×ℕ
  | .exchange a b=>(false,a,b) | .reverse a b=>(true,a,b)
def entry (e : Event):List Bool:=let p:=fields e;p.1::(header.bits p.2.1++header.bits p.2.2)
def encode (es : List Event):=header.bits es.length++es.flatMap entry

def readOne : List Bool→Option (Event×List Bool)
  | []=>none
  | tag::xs=>do
    let (a,xs)←header.parse xs
    let (b,tail)←header.parse xs
    return (if tag then .reverse a b else .exchange a b,tail)

theorem read_single (e : Event) (tail : List Bool):readOne (entry e++tail)=some (e,tail):=by
  cases e <;>simp only [entry,fields,List.cons_append,List.append_assoc,readOne] <;>
    rw [DNNF.OrdinaryFile.Writer.header_append,Codec.parse_put] <;>simp [DNNF.OrdinaryFile.Writer.header_append,Codec.parse_put]

def readEntries : ℕ→List Bool→Option (List Event×List Bool)
  | 0,xs=>some ([],xs)
  | n+1,xs=>do
    let (e,xs)←readOne xs
    let (l,xs)←readEntries n xs
    return (e::l,xs)

def parse (xs : List Bool):=do let (n,more)←header.parse xs;readEntries n more

theorem read_entries (es : List Event) (tail : List Bool):readEntries es.length (es.flatMap entry++tail)=some (es,tail):=by
  induction es with
  | nil=>rfl
  | cons e l ih=>simp only [List.length_cons,List.flatMap_cons,List.append_assoc,readEntries,read_single];simp [ih]
theorem parses (es : List Event) (tail : List Bool):parse (encode es++tail)=some (es,tail):=by
  rw [encode,List.append_assoc,parse,DNNF.OrdinaryFile.Writer.header_append,Codec.parse_put];exact read_entries es tail

def send (zero one : Z) (tag : Bool) (a b : Term k):Printer Z k:=
  append (letter (if tag then one else zero)) (append (headerWord zero one a) (headerWord zero one b))
def writer (zero one : Z):Writer Z:=⟨send zero one false,send zero one true⟩
theorem written (zero one : Z):Meaning (writer zero one) (fun e=>(entry e).map (fun b=>if b then one else zero)):=by
  constructor <;>intro k a b v <;>
    change [_]++((headerWord zero one a).text v++(headerWord zero one b).text v)=_ <;>
    rw [header_text,header_text] <;>simp [entry,fields]
def oneWriter:Writer Unit:=⟨fun _ _=>letter (),fun _ _=>letter ()⟩
theorem all_once:Meaning oneWriter (fun _=>[()]):=⟨fun _ _ _=>rfl,fun _ _ _=>rfl⟩
def output (zero one : Z) (clock : Term k):Printer Z k:=
  Counted.withLength (clockProgram oneWriter clock)
    (append (headerWord zero one index) (clockProgram (writer zero one) clock.up))

theorem measured_text (A : Printer X k) (B : Printer Z (k+1)) (v : Fin k→ℕ):
    (Counted.withLength A B).text v=B.text (extend v (A.text v).length):=rfl
theorem seq_text (A B : Printer Z k) (v : Fin k→ℕ):(append A B).text v=A.text v++B.text v:=rfl
theorem file_text (zero one : Z) (clock : Term k) (v : Fin k→ℕ):
    (output zero one clock).text v=(encode (trace (sort (PackedLog.depth (clock.eval v))) 0)).map (fun b=>if b then one else zero):=by
  let es:=trace (sort (PackedLog.depth (clock.eval v))) 0
  have len:((clockProgram oneWriter clock).text v).length=es.length:=by
    rw [clock_written all_once];simp [es,List.length_flatMap]
  rw [output,measured_text,len,seq_text]
  rw [header_text,index_value,clock_written (written zero one),Term.lifted]
  simp only [encode,List.map_append,List.map_flatMap,es]

end File
end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.File.file_text
