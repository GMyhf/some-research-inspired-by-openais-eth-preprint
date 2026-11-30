import Paper7.CircuitLanguageUnaryFields

/-! Parse every candidate description, including all-ones truncated
fields. A missing delimiter marks failure at the short-word boundary
and leaves the candidate witness on the source tape untouched. -/
namespace Paper7.CircuitLanguages.Preparation.UnaryFields
open Relativized Counter

structure Part where
  n : ℕ
  tail : Option Word

def split : Word→Part
  | [] => ⟨0,none⟩
  | false::w => ⟨0,some w⟩
  | true::w => let p := split w;⟨p.n+1,p.tail⟩

def rest (p : Part) := p.tail.getD []
def used (p : Part) := p.n+p.tail.isSome.toNat
def row (p : Part) := List.replicate p.n true++match p.tail with | none => [] | some w => false::w

theorem original (w : Word) : row (split w)=w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    · simpa only [split,row,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] using ih

theorem partition (w : Word) : used (split w)+(rest (split w)).length=w.length := by
  have e := congrArg List.length (original w)
  cases t : (split w).tail <;> simp [row,used,rest,t] at e ⊢ <;> omega

theorem source_read (w : Word) :
    CircuitEncoding.Code.readUnary w=(split w).tail.map (fun t => ((split w).n,t)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    · rw [CircuitEncoding.Code.readUnary,ih]
      cases h : (split w).tail <;> simp [split,h]

def after (g : Role) (r : Fin 10→ℕ) (p : Part) : Fin 10→ℕ :=
  let base := labels g r p.n (used p)
  if p.tail.isSome then base else fun j => if j=3 then base j+1 else base j

theorem bounded (g : Role) (checked : g≠.pairLength) (l w suffix out : Word) (r : Fin 10→ℕ)
    (mark : r 1=w.length) (A : Word→Bool) :
    let p := split w
    Runs (Piece.ofCode (code g)) (Fields.word (l++(w++suffix))) A (record l.length r out)
      (record (l.length+used p) (after g r p) out) (p.n+1) := by
  let p := split w
  change Runs _ _ A _ (record (l.length+used p) (after g r p) out) (p.n+1)
  have form : row p=w := original w
  have bytes : used p+(rest p).length=w.length := partition w
  cases h : p.tail with
  | some t =>
    have eq : w=Fields.unary p.n++t := by simpa [row,h,Fields.unary,List.append_assoc] using form.symm
    have small : p.n<r 1 := by simp [used,rest,h] at bytes;omega
    have ok := parsed g l (t++suffix) out r p.n A (fun _ => small)
    refine ⟨(1:Fin 3),?_⟩
    change Ends (code g) (Fields.word (l++(w++suffix))) A _ (record (l.length+used p) (after g r p) out) 1 (p.n+1)
    simpa [eq,after,used,h,List.append_assoc,Nat.add_assoc] using ok
  | none =>
    have eq : w=List.replicate p.n true := by simpa [row,h] using form.symm
    have size : r 1=p.n := by simp [used,rest,h] at bytes;omega
    let x := Fields.word (l++(w++suffix))
    let end_ := record (l.length+p.n) (labels g r p.n p.n) out
    have pre : steps (code g) x A ((record l.length r out).atPC 0) p.n=end_.atPC 0 := by
      simpa only [x,eq,untouched,Nat.zero_add,end_] using prefixRun g l suffix out r 0 p.n A (by omega)
    have stop : available g (snapshot x (end_.atPC (0:Fin 3)))=false := by
      cases g <;> simp_all [end_,available,limited,labels,left,dst,snapshot,record,Data.atPC]
    have next := missing g x (labels g r p.n p.n) (l.length+p.n) out stop A
    obtain ⟨t,cap,jump,halt⟩ := next
    refine ⟨(2:Fin 3),p.n+t,by omega,?_,?_⟩
    · change steps (code g) x A ((record l.length r out).atPC 0) (p.n+t)=_
      rw [add_steps,pre]
      simpa [end_,after,used,h] using jump
    · rfl

end Paper7.CircuitLanguages.Preparation.UnaryFields
#print axioms Paper7.CircuitLanguages.Preparation.UnaryFields.bounded
