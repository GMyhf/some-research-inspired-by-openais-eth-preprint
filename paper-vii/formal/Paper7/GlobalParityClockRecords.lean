import Paper7.GlobalParityMatchingRecords

/-! Original clock generation uses the declared source bits, low-to-high
ripple carries, high-to-low equality tests, and the genuine guard. The
rows store all shared predecessor references, including the overflow test. -/
namespace Paper7.GlobalParityClockRecords
open SharedCircuit TruthCNF TruthComposition GlobalParityTruthRecords
variable {I:Type}
def loads:(k:ℕ)→(Fin k→I)→List (Row I)
  | 0,_=>[]
  | k+1,a=>loads k (fun j=>a j.succ)++[.input (a 0)]
theorem loaded (a:Fin k→I):file (ClockIncrement.load k a)=loads k a:=by
  induction k with | zero=>rfl | succ k ih=>change file (ClockIncrement.load k _)++[_]=_;rw [ih];rfl
theorem inc_ids (p:Program (Gate I) n) (b:Fin k→Fin n):
    (∀i,((ClockIncrement.build k p b).old i).val=i.val+2*k+1) ∧
    (∀j,((ClockIncrement.build k p b).bits j).val=2*j.val+1) ∧ (ClockIncrement.build k p b).carry.val=0:=by
  induction k with
  | zero=>exact ⟨fun _=>rfl,fun j=>Fin.elim0 j,rfl⟩
  | succ k ih=>
    obtain ⟨old_,bits_,_⟩:=ih (fun j=>b j.succ)
    refine ⟨fun i=>?_,fun j=>Fin.cases rfl (fun a=>?_) j,rfl⟩
    · change ((ClockIncrement.build k p (fun j=>b j.succ)).old i).val+1+1=_;rw [old_];omega
    · change ((ClockIncrement.build k p (fun j=>b j.succ)).bits a).val+1+1=2*(a.val+1)+1;rw [bits_];omega
def increments:(k:ℕ)→(Fin k→ℕ)→List (Row I)
  | 0,_=>[.constant true]
  | k+1,b=>let a:=b 0+2*k+1
    increments k (fun i=>b i.succ)++[.binary Bool.xor a 0,.binary (· && ·) (a+1) 1]
theorem incremented (p:Program (Gate I) n) (b:Fin k→Fin n):
    file (ClockIncrement.build k p b).body=file p++increments k (fun i=>(b i).val):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    obtain ⟨old_,_,c⟩:=inc_ids p (fun j:Fin k=>b j.succ)
    simp only [ClockIncrement.build,file,row,Fin.val_succ,ih,old_,c,increments,List.append_assoc,List.cons_append,List.nil_append]
def comparisons:(k:ℕ)→(Fin k→ℕ)→(Fin k→I)→ℕ→List (Row I)
  | 0,_,_,_=>[]
  | k+1,b,f,a=>[.input (f 0),.binary (· == ·) (b 0+1) 0,.binary (· && ·) (a+2) 0]++
    comparisons k (fun j=>b j.succ+3) (fun j=>f j.succ) 0
theorem compared (p:Program (Gate I) n) (b:Fin k→Fin n) (f:Fin k→I) (a:Fin n):
    file (ClockTest.equal k p b f a).body=file p++comparisons k (fun i=>(b i).val) f a.val ∧
    (ClockTest.equal k p b f a).output.val=if k=0 then a.val else 0:=by
  induction k generalizing n with
  | zero=>exact ⟨by simp [ClockTest.equal,comparisons],rfl⟩
  | succ k ih=>
    let q:=Program.push (Program.push (Program.push p (.input (f 0))) (.binary (· == ·) (b 0).succ 0))
      (.binary (· && ·) a.succ.succ 0)
    obtain ⟨r,out⟩:=ih q (fun j=>(b j.succ).succ.succ.succ) (fun j=>f j.succ) 0
    refine ⟨?_,?_⟩
    · change file (ClockTest.equal k q _ _ _).body=_;rw [r]
      simp only [q,file,row,Fin.val_succ,Fin.val_zero,comparisons,List.append_assoc,List.cons_append,List.nil_append]
    · change (ClockTest.equal k q _ _ _).output.val=0;rw [out];split <;>rfl
def clock (k:ℕ) (a b:Fin k→I):List (Row I):=loads k a++increments k Fin.val++
  [.binary (fun z _=>!z) 0 0]++comparisons k (fun i=>2*i.val+2) b 0
theorem original (a b:Fin k→I):file (ClockTest.compile k a b).body=clock k a b ∧ (ClockTest.compile k a b).output.val=0:=by
  let p:=ClockIncrement.load k a
  let t:=ClockIncrement.build k p id
  let q:=Program.push t.body (Gate.binary (fun (c _:Bool)=>!c) t.carry t.carry)
  have early:=inc_ids p (k:=k) id
  obtain ⟨r,out⟩:=compared q (fun i=>(t.bits i).succ) b 0
  refine ⟨?_,?_⟩
  · change file (ClockTest.equal k q _ _ _).body=_;rw [r]
    simp only [q,t,file,row,early.2.2,Fin.val_succ,early.2.1,Fin.val_zero,incremented,p,loaded,clock];rfl
  · change (ClockTest.equal k q _ _ _).output.val=0;rw [out];split <;>rfl
theorem guarded (a b:Fin k→I) (e:I):file (ClockTest.guarded k a b e).body=clock k a b++[.input e,.binary (fun selected ok=>!selected || ok) 0 1]:=by
  simp only [ClockTest.guarded,file,row,(original a b).1,Fin.val_zero,Fin.val_succ,(original a b).2,List.append_assoc];rfl
#print axioms guarded
end Paper7.GlobalParityClockRecords
