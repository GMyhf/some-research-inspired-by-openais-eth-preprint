import Paper7.GlobalParityTruthRecords

/-! Matching checks keep the original two-register recurrence. Edge
lists are consumed from the end and the actual conjunction combiner
retains each intermediate reference. -/
namespace Paper7.GlobalParityMatchingRecords
open SharedCircuit TruthCNF TruthComposition GlobalParityTruthRecords
variable {I:Type}
def step (a:ℕ) (i:I):List (Row I):=[.input i,.binary (fun p q=>p && !q) (a+1) 0,
  .binary (fun p q=>p && !q) 2 1,.binary (· && ·) (a+3) 2,.binary (· || ·) 1 0]
def zero_ (xs:List I):ℕ:=if xs.isEmpty then 1 else 3
def ones:List I→List (Row I)
  | []=>[.constant true,.constant false]
  | i::xs=>ones xs++step (zero_ xs) i
theorem state_ (xs:List I):((ExactOneCircuit.build xs).zero).val=zero_ xs ∧ ((ExactOneCircuit.build xs).one).val=0:=by
  cases xs <;> exact ⟨rfl,rfl⟩
theorem scan (xs:List I):file (ExactOneCircuit.build xs).body=ones xs:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    have a:=(state_ xs).1;have b:=(state_ xs).2
    simp only [ExactOneCircuit.build,file,row,Fin.val_succ,Fin.val_zero,ih,a,b,ones,step,List.append_assoc]
    rfl
theorem exact_ [DecidableEq I] (xs:List I):file (ExactOneCircuit.compile xs).body=ones xs.dedup:=scan _
theorem output [DecidableEq I] (xs:List I):(ExactOneCircuit.compile xs).output.val=0:=(state_ _).2
def join (p q:List (Row I)):=p++q++[.binary (· && ·) q.length 0]
def conjunction:List (List (Row I))→List (Row I)
  | []=>[.constant true]
  | p::ps=>join p (conjunction ps)
theorem allOutput (cs:List (Circuit I)):(all cs).output.val=0:=by cases cs <;>rfl
theorem all_ (cs:List (Circuit I)) (hz:∀c∈cs,c.output.val=0):
    file (all cs).body=conjunction (cs.map (fun c=>file c.body)):=by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>
    have h:=hz c (List.mem_cons_self ..)
    have rec_:=ih (fun a ha=>hz a (List.mem_cons_of_mem _ ha))
    change file (combine (· && ·) c (all cs)).body=join _ _
    rw [combine_,h,allOutput,Nat.zero_add,rec_,join]
    rw [←rec_,size]
def single [DecidableEq I] (out incoming:Fin N→List I) (v:Fin N):=
  join (ones (out v).dedup) (ones (incoming v).dedup)
theorem local_ [DecidableEq I] (out incoming:Fin N→List I) (v:Fin N):
    file (MatchingCircuit.localCheck out incoming v).body=single out incoming v:=by
  rw [MatchingCircuit.localCheck,combine_,output,output,Nat.zero_add,single,join,←exact_,←exact_,size]
theorem original [DecidableEq I] (out incoming:Fin N→List I):
    file (MatchingCircuit.compile out incoming).body=conjunction (List.ofFn (single out incoming)):=by
  rw [MatchingCircuit.compile,all_]
  · simp only [List.map_ofFn,Function.comp_def,local_]
  · intro c hc;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hc;rfl
#print axioms original
end Paper7.GlobalParityMatchingRecords
