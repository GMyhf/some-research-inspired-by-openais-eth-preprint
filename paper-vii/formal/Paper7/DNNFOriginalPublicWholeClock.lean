import Paper7.DNNFOriginalPublicWholeWriter
import Paper7.WordMultiTapeCounterGuardedHome

/-! A fixed polynomial pays for both input scans, their actual program
text, the whole guarded evaluator, and the occupied output's rewind.
The source parameter is the binary file length plus the 2^w mask rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Fold Emitter Interpreter
open BitStream OrdinarySource DefinitionalCNF SourceTape SourceTape.BagSource LocalScanner ClauseScan GateSource.Output
open CircuitLanguages.Preparation

def binarySymbol : Streaming.Alphabet (Option Bool) 8 where
  put x i:=if i.val=0 then x.getD false else if i.val=1 then x.isSome else false
  get v:=if v 1 then some (v 0) else none
  exact:=by intro x;cases x with | none=>rfl | some b=>rfl

def codeBits (f : Bool→Stmt Z k):=Nat.clog 2 ((f false).size+(f true).size+1)
theorem fits_code (f : Bool→Stmt Z k) (b : Bool):(f b).size<2^codeBits f:=by
  have cap:(f false).size+(f true).size+1≤2^codeBits f:=Nat.le_pow_clog (by decide) _
  cases b <;> omega

def totalFee (P : Printer RecordSource.Sym 6):Fee:=
  .add (.mul (.fixed 16) (.add (.add bill P.fee) (.mul (.fixed 1000) (.mul (.add .input (.fixed 2)) (.add .input (.fixed 2)))))) (.fixed 44)

theorem paid (P : Printer RecordSource.Sym 6) (L a av w B : ℕ) (av_le:av≤a) (size:B≤L+4*a+w+6)
    (source:h+j≤filePrice P L a av w B) (used:t≤16*(h+B+j+2)+44):t≤(totalFee P).eval (box L a w):=by
  let N:=box L a w
  obtain ⟨hl,ha,hw,_⟩:=box_limits L a w
  change L≤N at hl;change a≤N at ha;change w≤N at hw
  have Bs:B≤6*(N+1):=by omega
  have seed:B*(10*B+18)≤6*(N+1)*(10*(6*(N+1))+18):=Nat.mul_le_mul Bs (by omega)
  have base:=bill_covers L a w
  change 17*(firstCost L a w+nextCost L a w)+(a+w+L)+19≤bill.eval N at base
  have old:firstCost L a w+nextCost L a w≤bill.eval N:=by omega
  change h+j≤firstCost L a w+30*a+4*av+3*w+4*L+40+B*(10*B+18)+(nextCost L a w+30*a+4*av+3*w+4*L+40)+4*B+P.fee.eval N at source
  change t≤16*(bill.eval N+P.fee.eval N+1000*((N+2)*(N+2)))+44
  have grow:(6*(N+1)*(10*(6*(N+1))+18))+60*N+8*N+6*N+8*N+80+5*(6*(N+1))+2≤1000*((N+2)*(N+2)):=by ring_nf;omega
  omega

def ordinary (P : Printer RecordSource.Sym 6):=Replay.homeBuilder (codeBits (writerFirst P)) (codeBits (writerLast P)) binarySymbol (writerFirst P) (writerLast P)
def begin_ (P : Printer RecordSource.Sym 6) (xs : List Bool):=Replay.homeSeed (codeBits (writerFirst P)) (codeBits (writerLast P)) (writerCount P) binarySymbol xs
def outPort (P : Printer RecordSource.Sym 6):=Replay.homePort (writerCount P)

set_option maxRecDepth 8192 in
theorem ordinary_file (A : Family 6) (slots : FamilyFile.Selection 6):∃C e : ℕ,∀{m n : ℕ}
    (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ) (b : Bool),
    let P:=FamilyFile.text A slots;let v:=geometry6 (m:=m) (n:=n) s F w;let xs:=ProjectionHeader.put ⟨m,n,w,b⟩ (bitsOf s F)
    let output:=FamilyFile.result A slots v (SourceTape.input xs)
    ∃t,t≤C*(xs.length+2^w+1)^e ∧ let R:=run (ordinary P) (begin_ P xs) t
      (ordinary P).table.get (MultiTape.code (MultiTape.read R))=none ∧ R.head (outPort P)=0 ∧
        ∀z j,R.tape (outPort P) z j=CircuitLanguages.Relativized.RawWriter.sourceCell (CircuitLanguages.Fields.word output) z j:=by
  let P:=FamilyFile.text A slots
  obtain ⟨C,e,growth⟩:=(totalFee P).polynomial
  refine ⟨C,e,?_⟩;intro m n s F w b
  let v:=geometry6 (m:=m) (n:=n) s F w
  let a:=addressWidth (m+n)
  let av:=addressWidth m
  let ys:=bitsOf s F
  let L:=ys.length
  let xs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys
  let rs:=Raw.seeds 0 xs++A.rows v
  let ps:=slots.pairs v
  obtain ⟨h,j,mid,last,price,one,two,bytes⟩:=generated_file (m:=m) (n:=n) A slots s F w b
  obtain ⟨t,fee,halt,head,printed⟩:=Replay.home_run (codeBits (writerFirst P)) (codeBits (writerLast P)) binarySymbol _ _ (fits_code _) (fits_code _) xs rs ps one two bytes
  have len:xs.length=3*a+av+w+6+L:=ProjectionHeader.bits ..
  have small:av≤a:=BitStream.width_mono (Nat.le_add_right m n)
  have cost:=paid P L a av w xs.length small (by omega) price fee
  have clock:box L a w+1≤xs.length+2^w+1:=by unfold box;omega
  have same:rows 0 (fun _=>false) rs=rows 0 (SourceTape.input xs) (A.rows v):=by rw [show rs=Raw.seeds 0 xs++A.rows v from rfl,Flat.rows_append,Raw.seed_input]
  change ∀z j,(run (ordinary P) (begin_ P xs) t).tape (outPort P) z j=CircuitLanguages.Relativized.RawWriter.sourceCell (CircuitLanguages.Fields.word (Guarded.fields (rows 0 (fun _=>false) rs) 0 ps)) z j at printed
  rw [same] at printed
  exact ⟨t,(cost.trans (growth _)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left clock e)),halt,head,printed⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.ordinary_file
