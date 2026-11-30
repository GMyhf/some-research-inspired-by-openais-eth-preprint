import Paper7.DNNFOriginalPublicNameDirectory
import Paper7.WordMultiTapeUnaryProgram
import Paper7.WordMultiTapeRecordMemory

/-! The public hardware comparison reads two actual name fields in the
same original instance. Its independently fixed ordinary description
generator starts on finite unary coordinate words with all heads zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open OrdinarySource OrdinaryFile.Writer DefinitionalCNF BitStream

def emitter := UnaryLoader.fromUnary generate RecordSource.Printer.symbol blank
def zeroStart (x y t a : ℕ) := UnaryLoader.input (b := 6) generate (cold x y t a []).reg

theorem record_output (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) :
    let out:=file (program x y t a)
    ∃u,u≤t+bound t a+2 ∧
      let R:=MultiTape.run emitter (zeroStart x y t a) u
      R.head 8=out.length ∧ (∀z j,R.tape 8 z (Fin.castSucc j)=RecordSource.Printer.symbol (Streaming.sym blank out z) j) ∧
        emitter.table[MultiTape.code (MultiTape.read R)]=none := by
  let ns:=(cold x y t a []).reg
  have cap (i : Fin 8) : ns i≤t:=by fin_cases i <;> simp [ns,cold] <;> omega
  have nil_ : RecordSource.Printer.symbol blank=fun _=>false:=by funext i;fin_cases i <;> rfl
  obtain ⟨n,hn,h⟩:=counted x y t a hx hy []
  obtain ⟨u,hu,_,head,data,stop⟩:=UnaryLoader.ordinary RecordSource.Printer.symbol blank nil_ ns t cap h
  refine ⟨u,by omega,head,?_,stop⟩
  intro z j
  exact data z j

theorem count (x y t a : ℕ) : (program x y t a).length=4*a+1:=by
  induction a with
  | zero=>rfl
  | succ n ih=>simp only [program,List.length_append,ih];change 4*n+1+4=4*(n+1)+1;omega

theorem bounded (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) : Flat.Inside (t+3) (program x y t a) := by
  induction a with
  | zero=>intro r h;simp only [program,List.mem_singleton] at h;subst r;simp [gate]
  | succ a ih=>
    intro r h
    rcases List.mem_append.mp h with old|new_
    · exact ih (by omega) (by omega) r old
    · simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at new_
      rcases new_ with rfl|rfl|rfl|rfl <;> simp [gate] <;> omega

theorem evaluator_cost (x y t a : ℕ) (hx : x+a≤t) (hy : y+a≤t) :
    Flat.phases ((program x y t a).flatMap RecordSource.gate)≤6*((4*a+1)*(6*(t+3)+3)) := by
  have h:=Flat.phase_bound ((program x y t a).flatMap RecordSource.gate)
  have g:=Flat.line_fee _ _ (bounded x y t a hx hy)
  rw [Flat.accesses,List.length_map] at h
  rw [count] at g
  exact h.trans (Nat.mul_le_mul_left 6 g)

def assignments {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (left right : NameField s F) : PairPort (addressWidth m)→Bool :=
  fun p=>match p with
    | .inl .present|.inr .present=>true
    | .inl (.bit j)=>sourcePins s F (left.pins _ j)
    | .inr (.bit j)=>sourcePins s F (right.pins _ j)

theorem actual_fields {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (left right : NameField s F) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let L:=src.length
    ∃x y,x+a≤L ∧ y+a≤L ∧
      let rs:=program x y L a
      let jobs:=rs.flatMap RecordSource.gate
      let out:=RecordSource.file jobs
      (∃u,u≤L+bound L a+2 ∧
        let R:=MultiTape.run emitter (zeroStart x y L a) u
        R.head 8=out.length ∧ (∀z j,R.tape 8 z (Fin.castSucc j)=RecordSource.Printer.symbol (Streaming.sym blank out z) j) ∧
          emitter.table[MultiTape.code (MultiTape.read R)]=none) ∧
      Flat.phases jobs≤6*((4*a+1)*(6*(L+3)+3)) ∧
      (Flat.compiledRun jobs (input src)).tape 1 L 0=(rawLess a false).run (assignments s F left right) () := by
  obtain ⟨x,hx,lft,_⟩:=left.located s F
  obtain ⟨y,hy,rgt,_⟩:=right.located s F
  refine ⟨x,y,hx,hy,record_output x y _ _ hx hy,evaluator_cost x y _ _ hx hy,?_⟩
  rw [Flat.row_memory]
  exact source_comparison _ x y _ _ hx hy _ (fun j=>(lft j).symm) (fun j=>(rgt j).symm)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Compare.actual_fields
