import Paper7.CircuitOracleCompactSAT

/-! Restrict any ordered oracle DAG by adding one binary gate for every
original primary. Its two truth-table entries select an unrestricted bit,
zero, or one. Every inner ordered oracle query uses its original wires. -/
namespace Paper7.CircuitLanguages.Relativized.WitnessSearch
open Gates SharedCircuit

def allows (m : Option Bool) (b : Bool):Bool:=match m with | none=>true | some a=>decide (b=a)
def test (m : Option Bool) (prior x : Bool):Bool:=prior && allows m x

def copied (c : Circuit w):Circuit w:=
  ⟨c.gates+1,.push c.table (.ordinary (.unary id c.output)),.inr 0⟩
def copies (c : Circuit w):ℕ→Circuit w
  | 0=>c | n+1=>copied (copies c n)
def addTest (m : Fin w→Option Bool) (i : Fin w) (c : Circuit w):Circuit w:=
  ⟨c.gates+1,.push c.table (.ordinary (.binary (test (m i)) c.output (.inl i))),.inr 0⟩
def withTests (m : Fin w→Option Bool) (c : Circuit w) (indices : List (Fin w)):=indices.foldr (addTest m) c
def restricted (c : Circuit w) (m : Fin w→Option Bool):Circuit w:=
  withTests m (copies c (c.gates+2)) (List.finRange w)

theorem copy_value (c : Circuit w) (A : Word→Bool) (x : Fin w→Bool):(copied c).value A x=c.value A x:=rfl
theorem copies_value (c : Circuit w) (A : Word→Bool) (x : Fin w→Bool) (n : ℕ):(copies c n).value A x=c.value A x:=by
  induction n with |zero=>rfl |succ n ih=>exact (copy_value ..).trans ih
theorem added (m : Fin w→Option Bool) (i : Fin w) (c : Circuit w) (A : Word→Bool) (x : Fin w→Bool):
    (addTest m i c).value A x=(c.value A x && allows (m i) (x i)):=rfl
theorem tests_value (m : Fin w→Option Bool) (c : Circuit w) (indices : List (Fin w)) (A : Word→Bool) (x : Fin w→Bool):
    (withTests m c indices).value A x=true ↔ c.value A x=true ∧ ∀i∈indices,allows (m i) (x i)=true:=by
  induction indices with
  | nil=>simp [withTests]
  | cons i xs ih=>
    change (addTest m i (withTests m c xs)).value A x=true ↔ _
    rw [added,Bool.and_eq_true,ih];simp only [List.mem_cons,forall_eq_or_imp];tauto

theorem value (c : Circuit w) (m : Fin w→Option Bool) (A : Word→Bool) (x : Fin w→Bool):
    (restricted c m).value A x=true ↔ c.value A x=true ∧ ∀i,allows (m i) (x i)=true:=by
  rw [restricted,tests_value,copies_value];simp

theorem copies_count (c : Circuit w) (n : ℕ):(copies c n).gates=c.gates+n:=by
  induction n with | zero=>rfl | succ n ih=>change (copies c n).gates+1=_;rw [ih];omega
theorem tests_count (c : Circuit w) (m : Fin w→Option Bool) (xs : List (Fin w)):(withTests m c xs).gates=c.gates+xs.length:=by
  induction xs with | nil=>rfl | cons i xs ih=>change (withTests m c xs).gates+1=_;rw [ih,List.length_cons];omega
theorem gates (c : Circuit w) (m : Fin w→Option Bool):(restricted c m).gates=w+2*c.gates+2:=by
  simp only [restricted,tests_count,copies_count,List.length_finRange];omega
theorem field_width (c : Circuit w) (m : Fin w→Option Bool):
    CircuitEncoding.Code.width w (restricted c m).gates=CircuitEncoding.Code.width w c.gates+1:=by
  simp only [CircuitEncoding.Code.width,gates]
  rw [show w+(w+2*c.gates+2)+2=(w+c.gates+2)*2 by omega,Nat.mul_comm _ 2,Nat.log2_two_mul (by omega)]

end Paper7.CircuitLanguages.Relativized.WitnessSearch
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSearch.value
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSearch.field_width


