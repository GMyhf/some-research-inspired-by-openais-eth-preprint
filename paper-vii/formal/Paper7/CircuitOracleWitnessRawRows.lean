import Paper7.CircuitOracleWitnessGateBytes
import Paper7.CircuitOracleWitnessWiden
import Paper7.CircuitOracleCompactParameters

namespace Paper7.CircuitLanguages.Relativized.WitnessPlan
open Gates Counter.MarkScan CompactWords WitnessSearch CircuitEncoding.Code

def oldWidth (c : Circuit w):=CircuitEncoding.Code.width w c.gates
def first (c : Circuit w):=plainCells .literal (Counter.MarkScan.header (oldWidth c) w c.gates)
def body (c : Circuit w):=(CompactFile.groups (oldWidth c) c.table).flatten.flatMap tokenCells
def rootField (c : Circuit w):=CircuitEncoding.Code.field (oldWidth c) (address c.output)
def last (c : Circuit w):=fieldCells .live (rootField c)

theorem pieces (c : Circuit w):entries c=first c++(body c++last c):=rfl
theorem sizes (c : Circuit w):let B:=oldWidth c;let S:=(File.write c).length
    (first c).length=3*B+1 ∧ (last c).length=B ∧ S=(first c).length+(body c).length+B:=by
  let B:=oldWidth c
  have a:(first c).length=3*B+1:=by simp [first,plainCells,Counter.MarkScan.header,Fields.unary,CircuitEncoding.Code.field_length,B];omega
  have b:(last c).length=B:=by
    have eq:=congrArg List.length (cells_field .live (rootField c))
    simpa only [List.length_map,rootField,CircuitEncoding.Code.field_length] using eq
  have total: (File.write c).length=(entries c).length:=by rw [←original_bytes c,List.length_map]
  rw [pieces,List.length_append,List.length_append,b] at total
  exact ⟨a,b,by omega⟩

theorem tail (c : Circuit w):let B:=oldWidth c;let S:=(File.write c).length
    (((entries c).drop (S-B)).take B).map Prod.snd=rootField c:=by
  have s:=sizes c
  have pos:(File.write c).length-oldWidth c=(first c++body c).length:=by simp only [List.length_append];omega
  dsimp only
  rw [pieces,←List.append_assoc,pos,List.drop_left,←s.2.1,List.take_length]
  exact cells_field .. 

theorem body_cell (c : Circuit w) (i : ℕ) (h:i<(body c).length):
    ∃valid:(first c).length+i<(entries c).length,(entries c)[(first c).length+i]=(body c)[i]:=by
  refine ⟨by rw [pieces,List.length_append,List.length_append];omega,?_⟩
  simp only [pieces,List.getElem_append_right (show (first c).length≤(first c).length+i by omega),Nat.add_sub_cancel_left,
    List.getElem_append_left h]

def rows (c : Circuit w):List Word:=
  let B:=oldWidth c+1
  [Counter.MarkScan.header B w (w+2*c.gates+2)]++((List.finRange w).map (fun i=>testBytes B w i.val none)++
    (List.replicate (c.gates+1) (copyBytes B w)++([copyBytes B (address c.output)]++
      ((body c).map widen++[CircuitEncoding.Code.field B w]))))

theorem complete (c : Circuit w):(rows c).flatten=File.write (restricted c (fun _=>none)):=by
  let B:=oldWidth c
  have room:w+c.gates≤2^B:=by have:=CircuitEncoding.Code.room w c.gates;change _≤2^(CircuitEncoding.Code.width w c.gates);omega
  have widened:(body c).flatMap widen=File.records (B+1) c.table:=records B c.table (by dsimp [B,oldWidth,CircuitEncoding.Code.width];omega) room
  rw [WitnessSearch.file]
  simp only [rows,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
    ←List.flatMap_def,widened,middle,Counter.MarkScan.header,List.append_assoc,B,oldWidth]

theorem row_length (c : Circuit w):(rows c).length≤3*(3*(File.write c).length+w+1)+6:=by
  have S:=sizes c
  have gc:=File.count_fit c
  simp only [rows,List.length_append,List.length_map,List.length_finRange,List.length_replicate,List.length_singleton]
  omega

theorem byte_length (c : Circuit w) (s : Word) (h:s∈rows c):s.length≤8*(3*(File.write c).length+w+1)+18:=by
  let B:=oldWidth c+1
  have width_:oldWidth c≤(File.write c).length:=Counter.CircuitPad.header_fits c
  simp only [rows,List.mem_append,List.mem_singleton,List.mem_map,List.mem_replicate] at h
  rcases h with rfl|⟨i,_,rfl⟩|⟨_,rfl⟩|rfl|⟨⟨a,b⟩,_,rfl⟩|rfl
  · simp only [Counter.MarkScan.header,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length];omega
  · rw [test_size];omega
  · simp only [copyBytes,List.length_append,List.length_cons,List.length_nil,CircuitEncoding.Code.field_length];omega
  · simp only [copyBytes,List.length_append,List.length_cons,List.length_nil,CircuitEncoding.Code.field_length];omega
  · cases a <;>simp [widen]
  · rw [CircuitEncoding.Code.field_length];omega

end Paper7.CircuitLanguages.Relativized.WitnessPlan
#print axioms Paper7.CircuitLanguages.Relativized.WitnessPlan.complete



