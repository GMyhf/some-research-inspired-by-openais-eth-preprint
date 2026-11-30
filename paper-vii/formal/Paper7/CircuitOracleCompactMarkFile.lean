import Paper7.CircuitOracleCompactMarkTable

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Gates

def start (N : ℕ):Bank:=⟨0,N,0,0⟩
def frontCode:=((unary .width).thenDo reserve).thenDo ((field .literal .literal).thenDo (field .literal .literal))
def frontTime (B : ℕ):=7*B+1+5+1+(7*B+2+1+(3*B+1))+1+(14*B+9+1+(14*B+9))
def header (B w g : ℕ):=Fields.unary B++(CircuitEncoding.Code.field B w++CircuitEncoding.Code.field B g)
theorem plain (xs : Word):fieldMarks .literal .literal xs=marked .literal xs:=by cases xs <;>rfl
theorem header_run (N B w g : ℕ) (bp:0<B):Reads frontCode (header B w g) (start N) ⟨B,N-(4*B+1),0,0⟩
    (marked .literal (header B w g)) (frontTime B):=by
  let i:=start N
  let r:=((Counted.width.bump i B).consume 1)
  let u:=r.consume r.width
  let a:=CircuitEncoding.Code.field B w
  let b:=CircuitEncoding.Code.field B g
  have first:=unary_run .width B i
  have save:=reserved r rfl
  have wordWidth:u.width=B:=by simp [u,r,i,start,Counted.bump,Bank.consume]
  have fa:=field_run .literal .literal a u ((CircuitEncoding.Code.field_length ..).trans wordWidth.symm) (wordWidth.symm ▸ bp) rfl
  have fb:=field_run .literal .literal b (u.consume a.length) ((CircuitEncoding.Code.field_length ..).trans wordWidth.symm) (wordWidth.symm ▸ bp) rfl
  have path:=join (join first save) (join fa fb)
  have end_:(u.consume a.length).consume b.length=⟨B,N-(4*B+1),0,0⟩:=by
    simp only [u,r,i,start,Counted.bump,Bank.consume,a,b,CircuitEncoding.Code.field_length,Nat.zero_add,Nat.sub_sub]
    congr 1;omega
  rw [end_] at path
  simpa only [frontCode,header,frontTime,a,b,u,r,i,start,Counted.bump,Bank.consume,Nat.zero_add,marked,List.flatMap_append,
    List.append_nil,List.nil_append,plain] using path

def markedFile (c : Circuit w):=let B:=CircuitEncoding.Code.width w c.gates
  marked .literal (header B w c.gates)++(marks (CompactFile.groups B c.table).flatten++fieldMarks .live .rest (CircuitEncoding.Code.field B (CircuitEncoding.Code.address c.output)))
def pass:=frontCode.thenDo (table.thenDo (field .live .rest))
def scanner:=CountBank.measureInput.thenDo pass
def time (N B g : ℕ):=2*N+1+1+(frontTime B+1+(g*(gateFee N+2)+1+(14*B+9)))

theorem scanned_file (C : Circuit w) (A : Word→Bool):let xs:=File.write C;let B:=CircuitEncoding.Code.width w C.gates
    ∃s : Data 13,Runs scanner (Fields.word xs) A Data.empty s (time xs.length B C.gates) ∧ s.word=markedFile C:=by
  let N:=(File.write C).length
  let B:=CircuitEncoding.Code.width w C.gates
  let z:=CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)
  let rs:=File.records B C.table
  have bpos:0<B:=Nat.succ_pos _
  have hw:B≤N:=CircuitPad.header_fits C
  have eqN:N=4*B+1+rs.length:=by
    unfold N File.write
    simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length,B,rs];omega
  let u:Bank:=⟨B,N-(4*B+1),0,0⟩
  let ex:Bank:={u with remaining:=0}
  have in_:=header_run N B w C.gates bpos
  have body:=table_run C.table u N bpos hw (by change N-(4*B+1)=rs.length;omega) (Nat.sub_le ..) rfl rfl
  have out_:=field_run .live .rest z ex (by exact CircuitEncoding.Code.field_length ..) bpos rfl
  have p:=join in_ (join body out_)
  have full:header B w C.gates++(rs++z)=File.write C:=by simp only [header,rs,z,File.write,B,List.append_assoc]
  change Reads pass (header B w C.gates++(rs++z)) _ _ (markedFile C) _ at p
  rw [full] at p
  have trace:=p [] [] [] A
  simp only [List.nil_append,List.append_nil] at trace
  have init:=Suffix.counted [] (File.write C) A 0
  simp only [List.nil_append,List.length_nil] at init
  have blank:Suffix.boundary 0 0 0 0=Data.empty:=by
    change (⟨0,_,[]⟩:Data 13)=⟨0,_,[]⟩
    congr 1;funext i;fin_cases i <;>rfl
  have seed:Suffix.boundary 0 N 0 0=state [] [] (start N):=by
    change (⟨0,_,[]⟩:Data 13)=⟨0,_,[]⟩
    congr 1;funext i;fin_cases i <;>rfl
  change Runs _ _ _ (Suffix.boundary 0 0 0 0) (Suffix.boundary 0 N 0 0) _ at init
  rw [blank,seed] at init
  exact ⟨_,run_join init trace,rfl⟩

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.scanned_file

