import Paper7.PermissionFixedRecordGate
import Paper7.CircuitLanguageExactWidthCNFAddressed

/-! Starting from the bare named DAG, locate every input record and its
two raw MSB fields. A trailing payload is preserved verbatim. -/
namespace Paper7.PermissionFixedRecordBytes
open CircuitEncoding SharedCircuit CircuitLanguages.Preparation CountCompiler.GateCNF ExplicitGate
open PermissionFixedRecordGate NativeBinary
def at_ (B i:ℕ):=3*B+1+i*(6+2*B)
def input (c:Circuit (Fin w)) (pins:List Bool):=Code.write c++pins
def region (c:Circuit (Fin w)) (pins:List Bool):
    Segment (input c pins) (3*Code.width w c.gates+1) ((records c.table).flatMap (literalRow (Code.width w c.gates))):=by
  let B:=Code.width w c.gates
  refine ⟨List.replicate B true++[false]++Code.field B w++Code.field B c.gates,Code.field B (Code.address c.output)++pins,?_,?_⟩
  · simp only [B,input,Code.write,record_source,List.append_assoc]
  · simp only [List.length_append,List.length_replicate,List.length_singleton,Code.field_length];omega
theorem original (c:Circuit (Fin w)) (pins:List Bool) (i:ℕ) (hi:i<c.gates):
    let B:=Code.width w c.gates;Segment (input c pins) (at_ B i) (literalRow B ((records c.table)[i]'(by rwa [record_count]))):=by
  exact segment_shift (region c pins) (segment_flat (records c.table) _ (6+2*Code.width w c.gates) (fun z _=>literal_size _ z) i (by rwa [record_count]))
theorem selectedOut (c:Circuit (Fin w)) (pins:List Bool):
    let B:=Code.width w c.gates;Segment (input c pins) (at_ B c.gates) (Code.field B (Code.address c.output)):=by
  let B:=Code.width w c.gates
  refine ⟨List.replicate B true++[false]++Code.field B w++Code.field B c.gates++Code.block B c.table,pins,?_,?_⟩
  · simp only [B,input,Code.write,List.append_assoc]
  · simp only [List.length_append,List.length_replicate,List.length_singleton,Code.field_length,Code.block_length,at_,B];omega
theorem slice {xs:List Bool} {a:ℕ} {ys:List Bool} (h:Segment xs a ys):view (memory xs) a ys.length=ys:=by
  rw [view_ofFn];apply List.ext_getElem (by simp)
  intro i hi hj;simp only [List.getElem_ofFn];exact segment_bit h i hj
theorem typed {w n:ℕ} (p:Program (Op (Fin w)) n) (o:Record) (mem:o∈records p):¬(o.t=true ∧ o.u=true):=by
  induction p with
  | empty=>simp [records] at mem
  | push p g ih=>
    rcases List.mem_cons.mp mem with eq|h
    · subst o;cases g <;>simp [describe]
    · exact ih h
theorem rawTag (o:Record) (valid:¬(o.t=true ∧ o.u=true)):[o.t,o.u]=Code.field 2 (tag o):=by
  obtain ⟨t,u,a,b,c,d,x,y⟩:=o;cases t <;>cases u
  · exact (by decide:[false,false]=Code.field 2 0)
  · exact (by decide:[false,true]=Code.field 2 1)
  · exact (by decide:[true,false]=Code.field 2 2)
  · exact False.elim (valid ⟨rfl,rfl⟩)
structure Data (m:ℤ→Bool) (N base B:ℕ) (o:Record):Prop where
  within:base+(6+2*B)≤N
  first:view m (base+6) B=Code.field B o.x
  second:view m (base+6+B) B=Code.field B o.y
  arity:view m base 2=Code.field 2 (tag o)
  truth_:∀j:Fin 4,m (base+2+j.val:ℕ)=value_ o j
theorem fields {xs:List Bool} {base B:ℕ} {o:Record} (h:Segment xs base (literalRow B o))
    (valid:¬(o.t=true ∧ o.u=true)):Data (memory xs) xs.length base B o:=by
  have head_:=segment_left (segment_left h)
  obtain ⟨aa,bb⟩:=operand_regions h
  have two:Segment xs base [o.t,o.u]:=segment_left (ys:=[o.t,o.u]) (zs:=[o.a,o.b,o.c,o.d]) head_
  refine ⟨(literal_size B o) ▸ segment_bound h,?_,?_,?_,?_⟩
  · simpa only [Code.field_length] using slice aa
  · simpa only [Code.field_length] using slice bb
  · exact (slice two).trans (rawTag o valid)
  · intro j;have at_:=segment_bit head_ (2+j.val) (by change 2+j.val<6;have:=j.isLt;omega)
    rw [←Nat.add_assoc] at at_;apply at_.trans;fin_cases j <;> rfl
#print axioms fields
end Paper7.PermissionFixedRecordBytes
