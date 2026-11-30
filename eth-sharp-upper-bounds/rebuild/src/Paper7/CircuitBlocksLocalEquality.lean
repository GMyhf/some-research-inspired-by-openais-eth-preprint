import Paper7.CircuitBlocksLocalOriginal

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativePhysicalSlots.Stream PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def equality (xs:List Bool):Bool:=!(xs.contains true && xs.contains false)
theorem equal_to (xs:List Bool) (b:Bool) (present:b∈xs):equality xs=true ↔ ∀y∈xs,y=b:=by
  cases b with
  | false=>
    have tag:xs.contains false=true:=List.contains_iff_mem.mpr present
    simp only [equality,tag,Bool.and_true,Bool.not_eq_true']
    constructor
    · intro h y hy;cases y with | false=>rfl | true=>rw [List.contains_iff_mem.mpr hy] at h;contradiction
    · intro h;apply Bool.eq_false_iff.mpr;intro bad;exact Bool.noConfusion (h true (List.contains_iff_mem.mp bad))
  | true=>
    have tag:xs.contains true=true:=List.contains_iff_mem.mpr present
    simp only [equality,tag,Bool.true_and,Bool.not_eq_true']
    constructor
    · intro h y hy;cases y with | true=>rfl | false=>rw [List.contains_iff_mem.mpr hy] at h;contradiction
    · intro h;apply Bool.eq_false_iff.mpr;intro bad;exact Bool.noConfusion (h false (List.contains_iff_mem.mp bad))

def equalTest (N:Term k):Rel k:=.not (.and (.ex N (.read index)) (.ex N (.not (.read index))))
def equalPlan (N:Term k):Plan k:=.seq (literal [true,false]) (put (equalTest N))
theorem detects (N:Term k) (v:Fin k→ℕ) (xs:List Bool) (size:N.eval v=xs.length) (C:ℕ) (cap:xs.length≤C):
    (equalTest N).holds v (memory xs) C↔equality xs=true:=by
  classical
  have seen (b:Bool):(∃i<xs.length,memory xs (i:ℕ)=b)↔b∈xs:=by
    constructor
    · rintro ⟨i,hi,h⟩;rw [memory_at xs ⟨i,hi⟩] at h;rw [←h];exact List.get_mem xs ⟨i,hi⟩
    · intro h;let i:=xs.idxOf b;have lt:i<xs.length:=List.idxOf_lt_length_iff.mpr h
      exact ⟨i,lt,(memory_at xs ⟨i,lt⟩).trans (List.getElem_idxOf lt)⟩
  have pos:(∃i<xs.length,i<C ∧ memory xs (i:ℕ)=true)↔true∈xs:=by
    rw [←seen];constructor
    · rintro ⟨i,hi,_,hb⟩;exact ⟨i,hi,hb⟩
    · rintro ⟨i,hi,hb⟩;exact ⟨i,hi,by omega,hb⟩
  have neg:(∃i<xs.length,¬(i<C ∧ memory xs (i:ℕ)=true))↔false∈xs:=by
    rw [←seen];constructor
    · rintro ⟨i,hi,no⟩;exact ⟨i,hi,Bool.eq_false_iff.mpr (fun b=>no ⟨by omega,b⟩)⟩
    · rintro ⟨i,hi,b⟩;exact ⟨i,hi,fun h=>Bool.noConfusion (h.2.symm.trans b)⟩
  have logical:(equalTest N).holds v (memory xs) C ↔ ¬(true∈xs ∧ false∈xs):=by
    simp only [equalTest,Rel.holds,index_value,size]
    exact not_congr (and_congr pos neg)
  apply logical.trans
  simp only [equality,Bool.not_eq_true',Bool.eq_false_iff]
  apply not_congr
  simp only [Bool.and_eq_true,List.contains_iff_mem]

theorem equality_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀xs:List Bool,f (Fields.word xs)=Fields.word [true,false,equality xs]:=by
  classical
  let N:Term 1:=.var 0
  obtain ⟨D,o,f,C,e,run_,write⟩:=Emit.plain_plan .empty (equalPlan N) (Emit.succT N) N
  refine ⟨D,o,f,C,e,run_,?_⟩;intro xs;let v:=fun _:Fin 1=>xs.length
  have emitted:=write (Fields.word xs) (Nat.zero_lt_succ xs.length)
  rw [Fields.bits_word] at emitted
  change Fields.bits (f (Fields.word xs))=text_ (xs.length+1) (memory xs) xs.length (equalPlan N) v at emitted
  rw [equalPlan,text_,literal_,one_] at emitted
  have tag:=determined (equality xs) _ (detects N v xs rfl xs.length le_rfl)
  rw [tag] at emitted
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word emitted)

def packet (mask:Fin n→Bool) (x:Fin n→Bool):List Bool:=(NativePhysicalSlots.slots mask).map x
theorem packet_member (f:Fin n→Bool) (X:Fin n→Bool) (bit:Bool):bit∈packet f X↔∃i,f i=true ∧ X i=bit:=by
  simp only [packet,List.mem_map,NativePhysicalSlots.member]

theorem packet_eq (f:Fin n→Bool) (X:Fin n→Bool) (e:Fin n) (on_:f e=true):
    equality (packet f X)=true ↔ ∀i,f i=true→X i=X e:=by
  rw [equal_to _ (X e) ((packet_member ..).2 ⟨e,on_,rfl⟩)]
  constructor
  · intro h i hi;exact h (X i) ((packet_member ..).2 ⟨i,hi,rfl⟩)
  · intro h bit hit;obtain ⟨i,hi,rfl⟩:=(packet_member ..).1 hit;exact h i hi

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.equality_file
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.packet_eq

