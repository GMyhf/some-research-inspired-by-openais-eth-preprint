import Paper7.CircuitOracleCompactMarkFile
import Paper7.CircuitLanguagePreparedTape

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Gates Preparation ReductionLanguages WordSimulation.MultiTape

abbrev Entry:=Mark×Bool
def pack (xs : List Entry):Word:=xs.flatMap (fun e=>cell e.1 e.2)
def plainCells (m : Mark) (xs : Word):List Entry:=xs.map (Prod.mk m)
def fieldCells (m : Mark):Word→List Entry | []=>[] | b::bs=>(m,b)::plainCells .rest bs
def tokenCells:CompactFile.Token→List Entry
  | .literal bs=>plainCells .literal bs
  | .pointer bs=>fieldCells .live bs
  | .unused bs=>fieldCells .dummy bs
def entries (C : Circuit w):=let B:=CircuitEncoding.Code.width w C.gates
  plainCells .literal (header B w C.gates)++((CompactFile.groups B C.table).flatten.flatMap tokenCells++
    fieldCells .live (CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)))

theorem pack_plain (m : Mark) (xs : Word):pack (plainCells m xs)=marked m xs:=by simp [pack,plainCells,marked,List.flatMap_map]
theorem pack_field (m : Mark) (xs : Word):pack (fieldCells m xs)=fieldMarks m .rest xs:=by
  cases xs with
  | nil=>rfl
  | cons b bs=>change cell m b++pack (plainCells .rest bs)=_;rw [pack_plain];rfl
theorem pack_token (t : CompactFile.Token):pack (tokenCells t)=TokenMarks t:=by cases t <;>first | exact pack_plain .. | exact pack_field ..
theorem pack_append (a b : List Entry):pack (a++b)=pack a++pack b:=by simp only [pack,List.flatMap_append]
theorem pack_tokens (ts : List CompactFile.Token):pack (ts.flatMap tokenCells)=marks ts:=by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>change pack (tokenCells t++ts.flatMap tokenCells)=TokenMarks t++marks ts;rw [pack_append,pack_token,ih]
theorem packed (C : Circuit w):pack (entries C)=markedFile C:=by
  simp only [entries,markedFile,pack_append,pack_plain,pack_tokens,pack_field]

theorem cells_plain (m : Mark) (xs : Word):(plainCells m xs).map Prod.snd=xs:=by simp [plainCells,Function.comp_def]
theorem cells_field (m : Mark) (xs : Word):(fieldCells m xs).map Prod.snd=xs:=by cases xs <;>simp [fieldCells,cells_plain]
theorem token_bytes (t : CompactFile.Token):(tokenCells t).map Prod.snd=t.bytes:=by cases t <;>first | exact cells_plain .. | exact cells_field ..
theorem original_bytes (C : Circuit w):(entries C).map Prod.snd=File.write C:=by
  unfold entries File.write
  simp only [List.map_append,cells_plain,cells_field,List.map_flatMap,token_bytes,CompactFile.table_bytes,header,List.append_assoc]

theorem pack_size (xs : List Entry):(pack xs).length=3*xs.length:=by
  induction xs with
  | nil=>rfl
  | cons e es ih=>
    change (cell e.1 e.2++pack es).length=3*(es.length+1)
    have len:(cell e.1 e.2).length=3:=by cases e with | mk m _=>cases m <;>rfl
    rw [List.length_append,len,ih];omega
theorem full_size (C : Circuit w):(markedFile C).length=3*(File.write C).length:=by
  rw [←packed,pack_size,←original_bytes C,List.length_map]
theorem printed:∃K D : ℕ,∀{w : ℕ} (C : Circuit w),let x:=Fields.word (File.write C);let M:=warm scanner
    ∃t≤K*(x.1+1)^D,let T:=run M.machine (M.initial x) t;M.stopped T ∧ T.head (port 13)=0 ∧
      ∀z b,T.tape (port 13) z b=RawWriter.sourceCell (Fields.word (markedFile C)) z b:=by
  have poly:PolyBound (fun N=>time N N N+3*N+4):=by
    unfold time frontTime gateFee
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
  obtain ⟨K,D,kd⟩:=poly
  refine ⟨K,D,?_⟩
  intro w C
  let s:=(File.write C).length
  have bw:=CircuitPad.header_fits C
  have gw:=File.count_fit C
  obtain ⟨m,path,real_⟩:=scanned_file C (fun _=>false)
  obtain ⟨t,tt,stop,home,file⟩:=warmed path
  rw [real_,full_size] at tt
  rw [real_] at file
  refine ⟨t,tt.trans (le_trans ?_ (kd s)),stop,home,file⟩
  change time s (CircuitEncoding.Code.width w C.gates) C.gates+3*s+4≤time s s s+3*s+4
  unfold time frontTime;gcongr

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.printed

