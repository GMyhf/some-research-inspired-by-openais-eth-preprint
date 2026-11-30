import Paper7.GlobalParityClockRecords

/-! Closed numerical instruction schedules for an original guarded arc.
The increment consumes the source bits in reverse order. Its two operand
distances are k+j and k+j+1; the equality comparison uses 5j+3. -/
namespace Paper7.GlobalParityClockSchedule
open GlobalParityTruthRecords GlobalParityClockRecords
variable {I X:Type}
def loop_ (n:ℕ) (f:Fin n→List X):=(List.ofFn f).flatten
theorem front (f:Fin (n+1)→List X):loop_ (n+1) f=f 0++loop_ n (fun j=>f j.succ):=by
  simp only [loop_,List.ofFn_succ,List.flatten_cons]
theorem back (f:Fin (n+1)→List X):loop_ (n+1) f=loop_ n (fun j=>f j.castSucc)++f (Fin.last n):=by
  simp only [loop_,List.ofFn_succ',List.concat_eq_append,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
theorem cong (p q:Fin n→List X) (h:∀j,p j=q j):loop_ n p=loop_ n q:=congrArg (loop_ n) (funext h)
theorem load_ (a:Fin k→I):loads k a=loop_ k (fun j=>[.input (a j.rev)]):=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [loads,back,ih];simp only [Fin.rev_castSucc,Fin.rev_last]
def inc (a:ℕ):List (Row I):=[.binary Bool.xor a 0,.binary (· && ·) (a+1) 1]
theorem add_ (b:Fin k→ℕ):increments (I:=I) k b=[.constant true]++loop_ k (fun j=>inc (b j.rev+2*j.val+1)):=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [increments,back,ih];simp only [Fin.rev_castSucc,Fin.rev_last,Fin.coe_castSucc,Fin.val_last,List.append_assoc];rfl
def eq_ (x:I) (bit acc:ℕ):List (Row I):=[.input x,.binary (· == ·) bit 0,.binary (· && ·) acc 0]
theorem check_ (b:Fin k→ℕ) (f:Fin k→I) (a:ℕ):
    comparisons k b f a=loop_ k (fun j=>eq_ (f j) (b j+3*j.val+1) ((if j.val=0 then a else 0)+2)):=by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>
    rw [comparisons,front,ih];simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,if_true,Fin.val_succ,Nat.succ_ne_zero,if_false]
    apply congrArg (fun l=>eq_ (f 0) (b 0+1) (a+2)++l)
    apply cong;intro j;simp only [ite_self];apply congrArg (fun bit=>eq_ (f j.succ) bit 2);omega
theorem clock_ (a b:Fin k→I):clock k a b=
    loop_ k (fun j=>[.input (a j.rev)])++[.constant true]++loop_ k (fun j=>inc (k+j.val))++
      [.binary (fun z _=>!z) 0 0]++loop_ k (fun j=>eq_ (b j) (5*j.val+3) 2):=by
  rw [clock,load_,add_,check_]
  have main:loop_ k (fun j=>inc (I:=I) (j.rev.val+2*j.val+1))=loop_ k (fun j=>inc (k+j.val)):=by
    apply cong;intro j;apply congrArg inc
    change k-(j.val+1)+2*j.val+1=_;have:=j.isLt;omega
  have done:loop_ k (fun j=>eq_ (b j) (2*j.val+2+3*j.val+1) ((if j.val=0 then 0 else 0)+2))=loop_ k (fun j=>eq_ (b j) (5*j.val+3) 2):=by
    apply cong;intro j;simp only [ite_self];congr 1;omega
  rw [main,done];simp only [List.append_assoc]
#print axioms clock_
end Paper7.GlobalParityClockSchedule
