import Paper7.CircuitLanguageExactWidthCNFRows
import Paper7.CircuitLanguageExactWidthEnumerateMemory

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open CircuitEncoding SharedCircuit Relativized WordSimulation.MultiTape CompactMemory

def Segment (xs : Word) (a : ℕ) (ys : Word):Prop:=∃pre rest,xs=pre++(ys++rest) ∧ pre.length=a

theorem segment_bound (h:Segment xs a ys):a+ys.length≤xs.length:=by
  obtain ⟨pre,rest,rfl,rfl⟩:=h;simp
theorem segment_bit (h:Segment xs a ys) (j : ℕ) (inside:j<ys.length):
    NativeBinary.memory xs (a+j:ℕ)=ys[j]:=by
  obtain ⟨pre,rest,rfl,rfl⟩:=h
  rw [NativeBinary.memory,WitnessShape.digit,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left inside,List.getElem?_eq_getElem inside];rfl
theorem segment_on (h:Segment xs a ys) (H:Ready (NativeBinary.memory xs) m xs.length b) (j : ℕ) (inside:j<ys.length):
    m (a+j:ℕ)=ys[j]:=by
  have bound:=segment_bound h
  rw [H.prefix_ _ (by unfold flagBase;omega)];exact segment_bit h j inside
theorem segment_self (xs : Word):Segment xs 0 xs:=⟨[],[],by simp,rfl⟩
theorem segment_left (h:Segment xs a (ys++zs)):Segment xs a ys:=by
  obtain ⟨p,t,rfl,rfl⟩:=h;exact ⟨p,zs++t,by simp [List.append_assoc],rfl⟩
theorem segment_right (h:Segment xs a (ys++zs)):Segment xs (a+ys.length) zs:=by
  obtain ⟨p,t,rfl,rfl⟩:=h;exact ⟨p++ys,t,by simp [List.append_assoc],List.length_append⟩
theorem segment_shift (h:Segment xs a ys) (h':Segment ys i zs):Segment xs (a+i) zs:=by
  obtain ⟨p,t,rfl,rfl⟩:=h;obtain ⟨q,s,rfl,rfl⟩:=h'
  exact ⟨p++q,s++t,by simp [List.append_assoc],List.length_append⟩
theorem segment_flat {α : Type} (xs : List α) (f : α→Word) (R : ℕ) (len:∀z∈xs,(f z).length=R) (i : ℕ) (hi:i<xs.length):
    Segment (xs.flatMap f) (i*R) (f xs[i]):=by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons x xs ih=>
    rw [List.flatMap_cons]
    cases i with
    | zero=>simpa only [Nat.zero_mul,List.getElem_cons_zero] using (segment_left (ys:=f x) (zs:=xs.flatMap f) (segment_self _))
    | succ i=>
      obtain ⟨p,t,eq,l⟩:=ih (fun z hz=>len z (List.mem_cons_of_mem _ hz)) i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨f x++p,t,by rw [eq];simp [List.append_assoc],by rw [List.length_append,len _ (List.mem_cons_self ..),l,Nat.succ_mul];omega⟩

def headerEnd (w B : ℕ):=w+1+(B+1)
def tableStart (w B : ℕ):=headerEnd w B+B+B
def recStart (w B i : ℕ):=tableStart w B+i*(6+2*B)
def source (c : Circuit (Fin w)):=ExplicitFile.word c

theorem spelled (c : Circuit (Fin w)):
    let B:=Code.width w c.gates
    source c=Fields.unary w++(Fields.unary B++(Code.field B w++(Code.field B c.gates++
      ((records c.table).flatMap (literalRow B)++Code.field B (Code.address c.output))))) :=by
  simp only [source,ExplicitFile.word,Code.write,Fields.unary,record_source,List.append_assoc]

theorem regions (c : Circuit (Fin w)):
    let B:=Code.width w c.gates;let xs:=source c
    Segment xs 0 (Fields.unary w) ∧ Segment xs (w+1) (Fields.unary B) ∧
    Segment xs (headerEnd w B+B) (Code.field B c.gates) ∧
    Segment xs (tableStart w B) ((records c.table).flatMap (literalRow B)) ∧
    Segment xs (recStart w B c.gates) (Code.field B (Code.address c.output)):=by
  let B:=Code.width w c.gates
  have all:=segment_self (source c)
  conv at all=>arg 3;rw [spelled]
  have hw:=segment_left all
  have ab:=segment_right all
  have hb:=segment_left ab
  have aw:=segment_right ab
  have ag:=segment_right aw
  have hg:=segment_left ag
  have at_:=segment_right ag
  have ht:=segment_left at_
  have ho:=segment_right at_
  have bl:((records c.table).flatMap (literalRow B)).length=c.gates*(6+2*B):=by rw [←record_source,Code.block_length]
  simp only [Fields.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,
    Code.field_length] at hw hb hg ht ho
  dsimp only [B] at bl;rw [bl] at ho
  exact ⟨hw,hb,hg,ht,ho⟩

theorem record_region (c : Circuit (Fin w)) (i : ℕ) (hi:i<c.gates):
    let B:=Code.width w c.gates
    Segment (source c) (recStart w B i) (literalRow B ((records c.table)[i]'(by rwa [record_count]))):=by
  let B:=Code.width w c.gates
  exact segment_shift (regions c).2.2.2.1
    (segment_flat (records c.table) (literalRow B) (6+2*B) (fun z _=>literal_size B z) i (by rwa [record_count]))

theorem heading_at (seg:Segment xs a (Fields.unary u)) (H:Ready (NativeBinary.memory xs) m xs.length b):
    ResidueHeaders.Header m a u:=by
  have inside:=segment_bound seg
  have h:=seg
  obtain ⟨p,t,eq,l⟩:=h
  have raw:ResidueHeaders.Header (NativeBinary.memory xs) a u:=by
    rw [eq,←l];exact WitnessShape.header_key p t u
  exact Exhaust.lift_header H (by simp only [Fields.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at inside;unfold flagBase;omega) raw

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.regions
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.record_region

