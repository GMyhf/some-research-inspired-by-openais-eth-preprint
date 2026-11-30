import Paper7.QuadraticVerifierPhysicalReplayAccess

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode

def gateTicks (r : Row):ℕ:=2*(r.first+r.second+r.dst)+9
def ticks (rs : List Row):ℕ:=(rs.map gateTicks).sum
def text (rs : List Row):List Sym:=file (rs.flatMap gate)

theorem gate_time (r : Row):gateTicks r≤2*(file (gate r)).length:=by
  simp only [gateTicks,gate,file,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,record_len];omega

theorem text_cons (r : Row) (rs : List Row):text (r::rs)=file (gate r)++text rs:=by simp [text,file]

theorem time_bound (rs : List Row):ticks rs≤2*(text rs).length:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rw [text_cons,List.length_append,Nat.mul_add];exact Nat.add_le_add (gate_time r) ih

theorem one_row (f : ℤ→Sym) (p : ℤ) (r : Row) (a b : Bool) (m : ℤ→Bool) (loaded:Printer.Loaded f p (file (gate r))):
    Travel f (at_ .head p 0 a b m) (at_ .head (p+(file (gate r)).length) 0 (m r.first) (m r.second) (writeRow 0 m r)) (gateTicks r):=by
  let first:Fetch:=⟨r.first,.plain .loadA⟩;let second:Fetch:=⟨r.second,.plain .loadB⟩;let dest:Fetch:=⟨r.dst,.plain (.write r.lut)⟩
  have frm:file (gate r)=record first++(record second++record dest):=by simp [gate,file,first,second,dest]
  rw [frm] at loaded
  obtain ⟨l,tail⟩:=Printer.loaded_parts f p (record first) _ loaded
  obtain ⟨k,h⟩:=Printer.loaded_parts f (p+(record first).length) (record second) _ tail
  have e1:=fetch f .loadA r.first p a b m l
  have e2:=fetch f .loadB r.second (p+(record first).length) (m r.first) b m k
  have e3:=fetch f (.write r.lut) r.dst (p+(record first).length+(record second).length) (m r.first) (m r.second) m h
  simp only [regA,regB,store,if_true,reduceCtorEq,if_false] at e1 e2 e3
  simp only [record_len,first,second] at e2 e3
  have m_:Function.update m r.dst (truth r.lut (m r.first) (m r.second))=writeRow 0 m r:=by simp [writeRow]
  rw [m_] at e3
  have path:=trans (trans e1 e2) e3
  have pos:p+(r.first+2:ℕ)+(r.second+2:ℕ)+(r.dst+2:ℕ)=p+(file (gate r)).length:=by rw [frm];simp [first,second,dest,record_len];omega
  have price:2*r.first+3+(2*r.second+3)+(2*r.dst+3)=gateTicks r:=by unfold gateTicks;omega
  rw [pos,price] at path;exact path

theorem pass (f : ℤ→Sym) (rs : List Row) (p : ℤ) (a b : Bool) (m : ℤ→Bool) (loaded:Printer.Loaded f p (text rs)):
    ∃x y,Travel f (at_ .head p 0 a b m) (at_ .head (p+(text rs).length) 0 x y (rows 0 m rs)) (ticks rs):=by
  induction rs generalizing p a b m with
  | nil=>exact ⟨a,b,by simp [Travel,ticks,text,file,rows,run]⟩
  | cons r rs ih=>
    rw [text_cons] at loaded
    obtain ⟨left,right⟩:=Printer.loaded_parts f p (file (gate r)) (text rs) loaded
    obtain ⟨x,y,tail⟩:=ih (p+(file (gate r)).length) _ _ (writeRow 0 m r) right
    have path:=trans (one_row f p r a b m left) tail
    refine ⟨x,y,?_⟩
    simpa only [text_cons,List.length_append,Nat.cast_add,add_assoc,ticks,List.map_cons,List.sum_cons,rows] using path

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.pass

