import Paper7.CircuitLanguageExactWidthCNFGate

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit ExplicitGate BitStream Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory WitnessFields CompactOutput QuerySegments

def xAt (base : Term k):=base.plus (.constant 6)
def yAt (base B : Term k):=(xAt base).plus B
theorem operand_regions (seg:Segment xs a (literalRow B o)):
    Segment xs (a+6) (Code.field B o.x) ∧ Segment xs (a+6+B) (Code.field B o.y):=by
  exact ⟨segment_right (segment_left seg),by simpa only [List.length_append,Code.field_length,Nat.add_assoc] using segment_right seg⟩

def withOperands (s : Shape k) (i start j : Term k):Slot k:=
  selectAt s.N (xAt start) s.B (selectAt s.N.up (yAt start s.B).up s.B.up
    (gate s.up.up i.up.up start.up.up (last k).up (last (k+1)) j.up.up))

theorem operands_value (c : Circuit (Fin w)) (s : Shape k) (i start j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (H:Known c s v m)
    (o : Record) (ri:i.eval v<c.gates) (seg:Segment (source c) (start.eval v) (literalRow (s.B.eval v) o))
    (xm:o.x≤w+c.gates) (ym:o.y≤w+c.gates):
    (withOperands s i start j).see v m=((group w (i.eval v) o).flatMap (clauseCode w c.gates))[j.eval v]?:=by
  obtain ⟨b,mem⟩:=H.memory_
  have sz:=source_size c;rw [←H.size_] at sz
  have capacity:=Code.room w c.gates
  have xfit:o.x<2^(s.B.eval v):=by rw [H.width_];omega
  have yfit:o.y<2^(s.B.eval v):=by rw [H.width_];omega
  have Bfit:s.B.eval v≤s.N.eval v:=by rw [H.width_];omega
  obtain ⟨sx,sy⟩:=operand_regions seg
  let V:=extend v o.x
  have a:=H.lift o.x
  have mem':Ready (NativeBinary.memory (source c)) m (s.N.up.eval V) b:=by simpa only [V,Term.lifted] using mem
  rw [withOperands,selected_at s.N (xAt start) s.B _ v m mem H.size_ sx xfit (by omega) Bfit]
  rw [selected_at s.N.up (yAt start s.B).up s.B.up _ V m mem' (by simpa only [V,Term.lifted] using H.size_)
    (by simpa only [V,Term.lifted,yAt,xAt,Term.plus,Term.eval,Bin.eval] using sy)
    (by simpa only [V,Term.lifted] using yfit) (by rw [Term.lifted];omega) (by simpa only [V,Term.lifted] using Bfit)]
  have good:=gate_value c s.up.up i.up.up start.up.up (last k).up (last (k+1)) j.up.up (extend V o.y) m
    (a.lift o.y) o (by simpa only [V,Term.lifted] using ri) (by simpa only [Shape.up,V,Term.lifted] using seg)
    (by simp only [V,Term.lifted,last_at]) (last_at ..) xm ym
  simpa only [V,Term.lifted] using good

def originalGate (s : Shape k) (i j : Term k):Slot k:=withOperands s i (record_ s.w s.B i) j
theorem original_gate (c : Circuit (Fin w)) (s : Shape k) (i j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (H:Known c s v m)
    (bound:i.eval v<c.gates):
    let o:=(records c.table)[i.eval v]'(by rwa [record_count])
    (originalGate s i j).see v m=((group w (i.eval v) o).flatMap (clauseCode w c.gates))[j.eval v]?:=by
  let o:=(records c.table)[i.eval v]'(by rwa [record_count])
  have ptr:=pointers c.table o (List.getElem_mem ..)
  apply operands_value c _ _ _ _ _ _ H o bound _ ptr.1 ptr.2
  simp only [position_value,H.prim,H.width_];exact record_region c _ bound

def unitField (s : Shape k) (q : Term k):WitnessFields.Field k:=
  let a:=routedField s.N s.w s.pw s.gw (.constant 0) q
  append (append (lit [true]) (litField (a,.fixed true))) (lit [false])
theorem unit_value (c : Circuit (Fin w)) (s : Shape k) (q : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (h:Known c s v m)
    (value:q.eval v=Code.address c.output):
    Fits (unitField s q) v m (clauseCode w c.gates [(route w 0 (Code.address c.output),true)]):=by
  obtain ⟨b,mem⟩:=h.memory_;have sz:=source_size c;rw [←h.size_] at sz
  have pw:=width_small w;have gw:=width_small c.gates;have out:=Code.address_lt c.output
  have var:=route_fits s.N s.w s.pw s.gw (.constant 0) q v m _ mem (h.prim ▸ h.inputBits) h.gateBits
    (by rw [value];omega) (by change 0≤_;omega) (by rw [h.inputBits];omega) (by rw [h.gateBits];omega)
  rw [h.prim,value] at var
  have z:=appended (appended (literal [true] v m) (appended (appended (literal [true] v m) var) (bit_fits (.fixed true) v m))) (literal [false] v m)
  simpa only [clauseCode,List.flatMap_cons,List.flatMap_nil,List.append_nil,literalCode] using z

def outputClause (s : Shape k) (j : Term k):Slot k:=selectAt s.N (record_ s.w s.B s.g) s.B (WitnessRows.slot (unitField s.up (last k)) j.up)
theorem output_value (c : Circuit (Fin w)) (s : Shape k) (j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (H:Known c s v m):
    (outputClause s j).see v m=(clauseCode w c.gates [(route w 0 (Code.address c.output),true)])[j.eval v]?:=by
  obtain ⟨b,mem⟩:=H.memory_
  have sz:=source_size c;rw [←H.size_] at sz
  have cap:=Code.room w c.gates;have less:=Code.address_lt c.output
  have seg:= (regions c).2.2.2.2
  rw [outputClause,selected_at s.N (record_ s.w s.B s.g) s.B _ v m mem H.size_
    (by simpa only [position_value,H.prim,H.width_,H.gates] using seg)
    (by rw [H.width_];omega) (by omega) (by rw [H.width_];omega)]
  simpa only [Term.lifted] using WitnessRows.slot_value _ _ _ _ (unit_value c s.up (last k) (extend v (Code.address c.output)) m
    (H.lift _) (last_at ..)) j.up

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.original_gate
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.output_value

