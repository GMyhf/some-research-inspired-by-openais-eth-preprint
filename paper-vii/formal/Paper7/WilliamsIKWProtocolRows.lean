import Paper7.WilliamsIKWProtocolTerminal

/-! The verifier compares adjacent claims, including the initial zero and
the final direct evaluation. Every formula below is computed on the fixed
input tape and a unary row address. -/
noncomputable section
namespace Paper7.WilliamsIKW.Deployment.Run
open WilliamsHierarchy CircuitLanguages ReductionLanguages
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch SumCheck NativeBinary
variable {L:Language} {P:Plan L}
abbrev Slot (P:Plan L) := Item (fun u:Run P=>u.R+1)
def slotFile (v:Slot P) := Files.pair v.1.tape (tally v.2.val)
def prev (v:Slot P) : Fin v.1.R := ⟨v.2.val-1,by have h:v.2.val<v.1.R+1:=v.2.isLt;have p:0<v.1.R:=P.positive v.1.a.x.1;omega⟩
def here (v:Slot P) : Fin v.1.R := ⟨v.2.val%v.1.R,Nat.mod_lt _ (P.positive v.1.a.x.1)⟩
def leftValue (v:Slot P) : ℤ := if 0<v.2.val then line_ v.1 (prev v) (v.1.r (prev v)).val else 0
def rightValue (v:Slot P) : ℤ := if v.2.val<v.1.R then line_ v.1 (here v) 0+line_ v.1 (here v) 1 else v.1.finalValue

theorem left_stage (v:Slot P) : leftValue v=Stages.left v.1.a_ [] v.1.path 0 v.2.val := by
  obtain ⟨u,⟨i,h⟩⟩:=v
  cases i with
  | zero=>rfl
  | succ i=>
    change i+1<u.R+1 at h
    let j:Fin u.R:=⟨i,by omega⟩
    have z:=u.path_bit j
    unfold leftValue
    simp only [Nat.zero_lt_succ,if_true]
    change line_ u j (u.r j).val=(u.a_ (u.path.length-(i+1)) (Stages.before [] u.path i)).eval (u.path[i]?.getD 0)
    rw [u.path_length,z];simp only [Stages.before,List.nil_append,a_,Responses.strategy,Grid.evaluation]
    rfl
theorem right_stage (v:Slot P) : rightValue v=Stages.right v.1.e v.1.a_ [] v.1.path v.2.val := by
  unfold Stages.right rightValue
  rw [path_length]
  by_cases inside:v.2.val<v.1.R
  · simp only [if_pos inside,Stages.before,List.nil_append,a_,Responses.strategy,Grid.evaluation,line_,here,Nat.mod_eq_of_lt inside]
  · simp only [if_neg inside,List.nil_append];rfl

theorem left_fit (v:Slot P) : Precision.Fits (leftValue v) v.1.H := by
  unfold leftValue;split
  · exact (line_fit _ _ _ (Registers.coordinate_ ..)).more ((Nat.le_succ _).trans (Registers.evaluation_room _ _))
  · exact Precision.zero_ _
theorem right_fit (v:Slot P) : Precision.Fits (rightValue v) v.1.H := by
  unfold rightValue;split
  · exact (Precision.add_ (line_fit _ _ _ (Precision.zero_ _)) (line_fit _ _ _ (Precision.one_ _))).more (Registers.evaluation_room _ _)
  · exact terminal_fit _

theorem earlier : Computes (slotFile (P:=P)) (tape∘Sigma.fst) := (copy _).computes.first
theorem ordinal_ : N (slotFile (P:=P)) (fun v=>v.2.val) := (copy _).computes.second
theorem prev_file : N (slotFile (P:=P)) (fun v=>(prev v).val) := minus ordinal_ (const _ 1)
theorem here_file : N (slotFile (P:=P)) (fun v=>(here v).val) :=
  rem_ ordinal_ (earlier.then_ (r_.reindex Sigma.fst)) (fun v=>P.positive v.1.a.x.1)
theorem zero_ : Words.Out (slotFile (P:=P)) (W∘Sigma.fst) (fun _=>0) :=
  Words.nat_word _ _ (fun _=>0) (fun _=>Nat.two_pow_pos _) (earlier.then_ (w_.reindex Sigma.fst)) (const _ 0)
theorem one_ : Words.Out (slotFile (P:=P)) (W∘Sigma.fst) (fun _=>1) :=
  earlier.then_ ((Grid.Machine.Format.one_ (format (P:=P))).reindex Sigma.fst)
theorem left_file : Words.Out (slotFile (P:=P)) (W∘Sigma.fst) leftValue := by
  let s:=slotFile (P:=P)
  have input:=point_file Sigma.fst (earlier (P:=P)) prev prev_file
  have z:=Words.nat_word s (W∘Sigma.fst) (fun v=>(v.1.r (prev v)).val)
    (fun v=>(v.1.r (prev v)).isLt.trans_le (wide_alphabet v.1)) (earlier.then_ (w_.reindex Sigma.fst)) input.2
  have value_:=line_file Sigma.fst earlier prev prev_file _ z
  apply (Loops.choose (lt_ (const s 0) ordinal_) value_ zero_).congr
  intro v;by_cases h:0<v.2.val <;>simp [leftValue,h]
theorem right_file : Words.Out (slotFile (P:=P)) (W∘Sigma.fst) rightValue := by
  let s:=slotFile (P:=P)
  have at0:=line_file Sigma.fst (earlier (P:=P)) here here_file _ zero_
  have at1:=line_file Sigma.fst (earlier (P:=P)) here here_file _ one_
  have total_:=Words.arithmetic _ _ _ _ .add at0 at1
  have done_:=earlier.then_ ((terminal_file (P:=P)).reindex Sigma.fst)
  apply (Loops.choose (lt_ ordinal_ (earlier.then_ (r_.reindex Sigma.fst))) total_ done_).congr
  intro v;by_cases h:v.2.val<v.1.R <;>simp [rightValue,Words.operation,h]
end Paper7.WilliamsIKW.Deployment.Run
#print axioms Paper7.WilliamsIKW.Deployment.Run.left_file
#print axioms Paper7.WilliamsIKW.Deployment.Run.right_file

