import Paper7.RegionTableLocal

namespace Paper7.RegionHierarchy.Tables
open FiniteThreshold

structure Cursor (n:ℕ) where
  carry:Bool
  bits:Fin n→Bool
  steps:ℕ

/-- A constant amount of work is performed on each address digit, growing
toward the most significant digit of the existing interface file. -/
def advance : {n:ℕ}→(Fin n→Bool)→Cursor n
  | 0,_=>⟨true,Fin.elim0,1⟩
  | n+1,x=>
    let lower:=advance (fun i:Fin n=>x i.succ)
    ⟨x 0 && lower.carry,Fin.cases (xor (x 0) lower.carry) lower.bits,lower.steps+4⟩

theorem cursor_cost (x:Fin n→Bool):(advance x).steps=4*n+1:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change (advance (fun i:Fin n=>x i.succ)).steps+4=4*(n+1)+1;rw [ih];omega

theorem cursor_digits (x:Fin n→Bool):
    (advance x).carry=decide (number x+1=2^n) ∧ number (advance x).bits=(if number x+1=2^n then 0 else number x+1):=by
  induction n with
  | zero=>simp [advance,number]
  | succ n ih=>
    let y:=fun i:Fin n=>x i.succ
    obtain ⟨carry,count⟩:=ih y
    have low:number y<2^n:=number_lt y
    have pos:0<2^n:=Nat.two_pow_pos _
    change (x 0 && (advance y).carry)=decide (number x+1=2^(n+1)) ∧
      number (Fin.cases (xor (x 0) (advance y).carry) (advance y).bits)=(if number x+1=2^(n+1) then 0 else number x+1)
    rw [number,show number (fun i:Fin n=>x i.succ)=number y from rfl,number]
    simp only [Fin.cases_zero,Fin.cases_succ,carry,count,Nat.pow_succ]
    cases bit:x 0 <;>by_cases full_:number y+1=2^n <;>simp [full_,Bool.xor] <;> (try split_ifs) <;> omega

theorem cursor_grows (x:Fin n→Bool) (more:(advance x).carry=false):
    2^n-number (advance x).bits < 2^n-number x:=by
  obtain ⟨flag,value⟩:=cursor_digits x
  have less:number x+1≠2^n:=by rw [flag,decide_eq_false_iff_not] at more;exact more
  rw [if_neg less] at value;rw [value];have cap:=number_lt x;omega

theorem empty_index (n:ℕ):number (fun _:Fin n=>false)=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [number,ih]

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.cursor_digits

