import Paper7.CircuitOracleThinCountMachine

/-! All original branching paths are counted on one real output tape.
The leading zeroes and the presence track remain part of the result. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open ReductionLanguages Preparation

theorem digits_value (m : Payload.Program) (r : Raw→Bool) (x : Input) (w : ℕ→ℕ) :
    let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
    let T:=Payload.clock m x.1
    let v:=m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
    ((digits m x.1).map (answered w m x)).map A=BinaryCounter.serial v (T+1) := by
  let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
  let T:=Payload.clock m x.1
  let v:=m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
  have bit (i : ℕ) : A (answered w m x i)=v.testBit i := by
    have original : Fields.word (sourceWord x)=x:=Fields.word_bits x
    simpa only [original,show (sourceWord x).length=x.1 from List.length_ofFn] using
      Payload.original (Stage.Thin.growth w) r m (some i) (sourceWord x)
  change ((indices T (T+1)).map (answered w m x)).map A=BinaryCounter.serial v (T+1)
  rw [BinaryCounter.serial_eq,indices,List.map_ofFn,List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i=>by simp only [Function.comp_apply,bit,Nat.add_sub_cancel]))

theorem complete (H : WidthMachine.Computes w) (m : Payload.Program) (r : Raw→Bool) (x : Input) :
    let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
    let T:=Payload.clock m x.1
    let v:=m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
    let M:=counter H m
    ∃t≤total H m x.1,let C:=M.execute A 0 (M.initial x) t
      M.command C=.halt ∧ C.head (binaryPort H m)=T+1 ∧
      (∀z b,C.tape (binaryPort H m) z b=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (T+1) v)) z b) ∧
      CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>C.tape (binaryPort H m) (i.val:ℤ) 0))=some (v,[]) := by
  let A:=(Payload.scheme (Stage.Thin.growth w)).oracle r
  let T:=Payload.clock m x.1
  let v:=m.2.2.1.count A 0 (m.2.2.1.main.initial x) T
  let s:=CircuitEncoding.Code.field (T+1) v
  have cap : v<2^(T+1) := by
    have h : v≤2^T:=m.2.2.1.count_bound ..
    rw [pow_succ];have pos:=Nat.two_pow_pos T;omega
  obtain ⟨t,le,stop,head,tape⟩:=physical H m x A
  have word:=digits_value m r x w
  change ((digits m x.1).map (answered w m x)).map A=BinaryCounter.serial v (T+1) at word
  rw [BinaryCounter.field v (T+1) cap] at word
  rw [word] at tape
  have size : s.length=T+1:=CircuitEncoding.Code.field_length ..
  have received : List.ofFn (fun i : Fin (T+1)=>RawWriter.sourceCell (Fields.word s) (i.val:ℤ) 0)=s := by
    have read:=Counter.reverse_output s.reverse
    simpa only [List.length_reverse,size,List.reverse_reverse,output_cells] using read
  refine ⟨t,le,stop,?_,tape,?_⟩
  · simpa only [List.length_map,digits,indices,List.length_ofFn,Nat.cast_add,Nat.cast_one,T] using head
  · change CircuitEncoding.Code.readNumber (T+1) (List.ofFn (fun i : Fin (T+1)=>(counter H m).execute A 0 ((counter H m).initial x) t |>.tape (binaryPort H m) (i.val:ℤ) 0))=_
    rw [show (List.ofFn (fun i : Fin (T+1)=>(counter H m).execute A 0 ((counter H m).initial x) t |>.tape (binaryPort H m) (i.val:ℤ) 0))=s from (congrArg List.ofFn (funext fun i=>tape (i.val:ℤ) 0)).trans received]
    simpa only [List.append_nil,s] using CircuitEncoding.Code.read_field (T+1) v cap []

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.complete
