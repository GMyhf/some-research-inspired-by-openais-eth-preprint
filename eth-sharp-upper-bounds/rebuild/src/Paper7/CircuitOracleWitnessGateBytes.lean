import Paper7.CircuitOracleWitnessRestrictions

namespace Paper7.CircuitLanguages.Relativized.WitnessSearch
open Gates CircuitEncoding.Code

def copyBytes (B a : ℕ):Word:=[false,false,true,false,true,false,false]++field B a++field B 0
def testBytes (B w j : ℕ) (m : Option Bool):Word:=[false,true,false,false,false,allows m false,allows m true]++
  field B w++field B j
def middle (B : ℕ) (c : Circuit w):Word:=(List.replicate (c.gates+1) (copyBytes B w)).flatten++
  copyBytes B (address c.output)++File.records B c.table

theorem copy_record (B : ℕ) (c : Circuit w):File.records B (copied c).table=copyBytes B (address c.output)++File.records B c.table:=rfl
theorem roots (c : Circuit w) (n : ℕ):address (copies c (n+1)).output=w:=by
  change w+(0:Fin ((copies c n).gates+1)).val=w;simp
theorem repeat_records (B : ℕ) (c : Circuit w) (n : ℕ):File.records B (copies c (n+1)).table=
    (List.replicate n (copyBytes B w)).flatten++copyBytes B (address c.output)++File.records B c.table:=by
  induction n with
  | zero=>exact copy_record B c
  | succ n ih=>
    rw [show copies c (n+1+1)=copied (copies c (n+1)) from rfl,copy_record,roots,ih,
      List.replicate_succ,List.flatten_cons];simp only [List.append_assoc]

theorem test_root (m : Fin w→Option Bool) (i : Fin w) (c : Circuit w):address (addTest m i c).output=w:=by
  change w+(0:Fin (c.gates+1)).val=w;simp
theorem tests_root (m : Fin w→Option Bool) (xs : List (Fin w)) (c : Circuit w) (root:address c.output=w):
    address (withTests m c xs).output=w:=by cases xs with | nil=>exact root | cons i xs=>exact test_root m i _
theorem test_record (B : ℕ) (m : Fin w→Option Bool) (i : Fin w) (c : Circuit w) (root:address c.output=w):
    File.records B (addTest m i c).table=testBytes B w i.val (m i)++File.records B c.table:=by
  change ([false,true,false,false,false,allows (m i) false,allows (m i) true]++field B (address c.output)++field B i.val)++_=_
  rw [root];rfl
theorem test_records (B : ℕ) (m : Fin w→Option Bool) (xs : List (Fin w)) (c : Circuit w) (root:address c.output=w):
    File.records B (withTests m c xs).table=xs.flatMap (fun i=>testBytes B w i.val (m i))++File.records B c.table:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    change File.records B (addTest m i (withTests m c xs)).table=_
    rw [test_record _ _ _ _ (tests_root m xs c root),ih,List.flatMap_cons,List.append_assoc]

theorem file (c : Circuit w) (m : Fin w→Option Bool):let B:=CircuitEncoding.Code.width w c.gates+1
    File.write (restricted c m)=Fields.unary B++(field B w++(field B (w+2*c.gates+2)++
      ((List.finRange w).flatMap (fun i=>testBytes B w i.val (m i))++(middle B c++field B w)))):=by
  let B:=CircuitEncoding.Code.width w c.gates+1
  have root:address (copies c (c.gates+2)).output=w:=roots c (c.gates+1)
  dsimp only
  rw [File.write,field_width]
  change Fields.unary B++(field B w++(field B (restricted c m).gates++(File.records B (withTests m (copies c (c.gates+2)) (List.finRange w)).table++
    field B (address (withTests m (copies c (c.gates+2)) (List.finRange w)).output))))=_
  rw [show field B (restricted c m).gates=field B (w+2*c.gates+2) from congrArg (field B) (gates c m),tests_root m _ _ root,test_records _ _ _ _ root,repeat_records B c (c.gates+1)]
  simp only [middle,List.append_assoc,B]

theorem test_size (B w j : ℕ) (m : Option Bool):(testBytes B w j m).length=7+2*B:=by
  simp only [testBytes,List.length_append,List.length_cons,List.length_nil,field_length];omega

end Paper7.CircuitLanguages.Relativized.WitnessSearch
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSearch.file



