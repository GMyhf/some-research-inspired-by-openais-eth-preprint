import Paper7.CircuitLanguageExactWidthCNFPrintFields
import Paper7.CircuitLanguageExactWidthCNFRead
import Paper7.CircuitLanguageExactWidthCNFPackets

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open DefinitionalCNF CircuitEncoding SharedCircuit ExplicitGate BitStream Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open CompactWords CompactMemory WitnessFields CompactOutput

structure Shape (k : ℕ) where
  N : Term k
  w : Term k
  g : Term k
  B : Term k
  pw : Term k
  gw : Term k
def Shape.up (s : Shape k):Shape (k+1):=⟨s.N.up,s.w.up,s.g.up,s.B.up,s.pw.up,s.gw.up⟩
structure Known (c : Circuit (Fin w)) (s : Shape k) (v : Fin k→ℕ) (m : ℤ→Bool):Prop where
  memory_:∃b,Ready (NativeBinary.memory (source c)) m (s.N.eval v) b
  size_:s.N.eval v=(source c).length
  prim:s.w.eval v=w
  gates:s.g.eval v=c.gates
  width_:s.B.eval v=Code.width w c.gates
  inputBits:s.pw.eval v=addressWidth w
  gateBits:s.gw.eval v=addressWidth c.gates

theorem Known.lift (h:Known c s v m) (i : ℕ):Known c s.up (extend v i) m:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>simp only [Shape.up,Term.lifted]
  exacts [h.memory_,h.size_,h.prim,h.gates,h.width_,h.inputBits,h.gateBits]

def header_ (w B : Term k):=(w.plus (.constant 1)).plus (B.plus (.constant 1))
def table_ (w B : Term k):=((header_ w B).plus B).plus B
def record_ (w B i : Term k):=(table_ w B).plus (i.times ((Term.constant 6).plus (B.times (.constant 2))))
theorem position_value (w B i : Term k) (v : Fin k→ℕ):
    (record_ w B i).eval v=recStart (w.eval v) (B.eval v) (i.eval v):=by
  simp only [record_,table_,header_,Term.plus,Term.eval,Bin.eval,Term.times_value,recStart,tableStart,headerEnd,Nat.mul_comm (B.eval v) 2]

def packet0:Pattern:=[[ (.out,.truth 0) ]]
def packet1:Pattern:=[[ (.left,.literal true),(.out,.truth 0) ],[(.left,.literal false),(.out,.truth 1)]]
def packet2:Pattern:=[[ (.left,.literal true),(.right,.literal true),(.out,.truth 0) ],
  [(.left,.literal true),(.right,.literal false),(.out,.truth 1)],
  [(.left,.literal false),(.right,.literal true),(.out,.truth 2)],
  [(.left,.literal false),(.right,.literal false),(.out,.truth 3)]]
def portValue (w i : ℕ) (o : Record):Port→Name
  | .left=>route w (i+1) o.x | .right=>route w (i+1) o.y | .out=>.inr i
def signValue (o : Record):Sign→Bool
  | .literal b=>b | .truth j=>[o.a,o.b,o.c,o.d][j.val]'(by exact j.isLt)
theorem semantics (w i : ℕ) (o : Record):
    described (portValue w i o) (signValue o) (if o.t then packet2 else if o.u then packet1 else packet0)=group w i o:=by
  obtain ⟨t,u,a,b,c,d,x,y⟩:=o;cases t <;>cases u <;>rfl

def portField (s : Shape k) (i x y : Term k):Port→WitnessFields.Field k
  | .left=>routedField s.N s.w s.pw s.gw (i.plus (.constant 1)) x
  | .right=>routedField s.N s.w s.pw s.gw (i.plus (.constant 1)) y
  | .out=>variableField s.N s.gw i true
def signField (start : Term k):Sign→Formula k
  | .literal b=>.fixed b | .truth j=>.bit (start.plus (.constant (2+j.val)))
def gate (s : Shape k) (i start x y j : Term k):Slot k:=
  let emit:=fun pat=>WitnessRows.slot (formulaField (portField s i x y) (signField start) pat) j
  CompactOutput.choose (.bit start) (emit packet2) (CompactOutput.choose (.bit (start.plus (.constant 1))) (emit packet1) (emit packet0))

set_option maxHeartbeats 700000 in
theorem gate_value (c : Circuit (Fin w)) (s : Shape k) (i start x y j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (H:Known c s v m)
    (o : Record) (ri:i.eval v<c.gates) (seg:Segment (source c) (start.eval v) (literalRow (s.B.eval v) o))
    (xval:x.eval v=o.x) (yval:y.eval v=o.y) (xm:o.x≤w+c.gates) (ym:o.y≤w+c.gates):
    (gate s i start x y j).see v m=((group w (i.eval v) o).flatMap (clauseCode w c.gates))[j.eval v]?:=by
  obtain ⟨b,mem⟩:=H.memory_
  have sz:=source_size c;rw [←H.size_] at sz
  have pw:=width_small w;have gw:=width_small c.gates
  have tags:=segment_left (segment_left seg)
  have memory:Ready (NativeBinary.memory (source c)) m (source c).length b:=H.size_ ▸ mem
  have bit (n : ℕ) (bound:n<6):m (start.eval v+n:ℕ)=[o.t,o.u,o.a,o.b,o.c,o.d][n]:=segment_on tags memory n bound
  have vars (p : Port):Fits (portField s i x y p) v m (varCode w c.gates (portValue w (i.eval v) o p)):=by
    cases p with
    | left=>simpa only [portField,portValue,H.prim,xval,Term.plus,Term.eval,Bin.eval] using (route_fits s.N s.w s.pw s.gw (i.plus (.constant 1)) x v m _ mem (H.prim ▸ H.inputBits) H.gateBits
          (by rw [xval];omega) (by change i.eval v+1≤_;omega) (by rw [H.inputBits];omega) (by rw [H.gateBits];omega))
    | right=>simpa only [portField,portValue,H.prim,yval,Term.plus,Term.eval,Bin.eval] using (route_fits s.N s.w s.pw s.gw (i.plus (.constant 1)) y v m _ mem (H.prim ▸ H.inputBits) H.gateBits
          (by rw [yval];omega) (by change i.eval v+1≤_;omega) (by rw [H.inputBits];omega) (by rw [H.gateBits];omega))
    | out=>simpa only [portField,portValue,varCode,H.gateBits] using (variable_fits s.N s.gw i true v m _ mem
        (by unfold bits;omega) (by rw [H.gateBits];unfold bits;omega))
  have truth (q : Sign):(signField start q).value v m=signValue o q:=by
    cases q with
    | literal=>rfl
    | truth t=>
      change m (start.eval v+(2+t.val):ℕ)=_
      have z:=bit (2+t.val) (by have :=t.isLt;omega)
      exact z.trans (by fin_cases t <;>rfl)
  have ok (F : Pattern):=WitnessRows.slot_value _ _ _ _ (formula_fits w c.gates (portField s i x y) (signField start)
    (portValue w (i.eval v) o) (signValue o) F v m vars truth) j
  have a:m (start.eval v)=o.t:=by simpa only [Nat.add_zero,List.getElem_cons_zero] using bit 0 (by decide)
  have u:m (start.eval v+1:ℕ)=o.u:=bit 1 (by decide)
  rw [←semantics,gate,see_choose,see_choose,UniformTableau.bit_value,UniformTableau.bit_value,a]
  change (if o.t then _ else if m (start.eval v+1:ℕ) then _ else _)=_
  rw [u,ok packet2,ok packet1,ok packet0];cases o.t <;>cases o.u <;>rfl

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.gate_value

