import Paper7.AlgebraPrivateMessages

/-! A deterministic unit-head machine, its genuine finite terminating
executions, and half-tape phases driven only by the active boundary
state and the private cells on that side. -/

namespace Paper7.OneTape
open PrivateMessages
inductive Dir | left | stay | right deriving DecidableEq
def Dir.next : Dir→ℤ→ℤ | .left,p=>p-1 | .stay,p=>p | .right,p=>p+1

inductive Instruction (b:ℕ) (Γ:Type) where
  | halt:Bool→Instruction b Γ
  | move:Bits b→Γ→Dir→Instruction b Γ

structure Memory (Γ:Type) where
  pos:ℤ
  tape:ℤ→Γ
structure Config (b:ℕ) (Γ:Type) extends Memory Γ where
  state:Bits b

variable {b:ℕ} {Γ:Type}
abbrev Machine (b:ℕ) (Γ:Type):=Bits b→Γ→Instruction b Γ

def write (m:Memory Γ) (w:Γ) (d:Dir):Memory Γ:=⟨d.next m.pos,Function.update m.tape m.pos w⟩
def next (c:Config b Γ) (q:Bits b) (w:Γ) (d:Dir):Config b Γ:=⟨write c.toMemory w d,q⟩
def side (boundary p:ℤ):Bool:=decide (p≤boundary)
def entry (boundary:ℤ) (s:Bool):ℤ:=if s then boundary else boundary+1

theorem crossing_entry (h p:ℤ) (d:Dir) (ch:side h (d.next p)≠side h p):
    d.next p=entry h (side h (d.next p)):=by
  cases d <;> simp only [Dir.next,side,entry] at * <;> split_ifs <;> simp_all <;> omega

inductive Execution (δ:Machine b Γ) : Config b Γ→Type where
  | stop {c a}:δ c.state (c.tape c.pos)=.halt a→Execution δ c
  | step {c q w d}:δ c.state (c.tape c.pos)=.move q w d→Execution δ (next c q w d)→Execution δ c

namespace Execution
variable {δ:Machine b Γ} {c:Config b Γ}
def answer : {c:Config b Γ}→Execution δ c→Bool
  | _,.stop (a:=a) _=>a
  | _,.step _ r=>r.answer

def steps : {c:Config b Γ}→Execution δ c→ℕ
  | _,.stop _=>1
  | _,.step _ r=>r.steps+1

def crossings (boundary:ℤ):{c:Config b Γ}→Execution δ c→ℕ
  | _,.stop _=>0
  | c,.step (d:=d) _ r=>r.crossings boundary+(if side boundary (d.next c.pos)=side boundary c.pos then 0 else 1)
end Execution

def segment (δ:Machine b Γ) (h:ℤ) (s:Bool):ℕ→Bits b→Memory Γ→Action b (Memory Γ)
  | 0,_,_=>.halt false
  | fuel+1,q,m=>match δ q (m.tape m.pos) with
    | .halt a=>.halt a
    | .move t w d=>let updated:=write m w d
                    if side h updated.pos=s then segment δ h s fuel t updated
                    else .send t ⟨entry h s,updated.tape⟩

def traverse (δ:Machine b Γ) (h:ℤ) (reset:ℕ):
    ℕ→ℕ→Bool→Bits b→Memory Γ→Memory Γ→Bool×ℕ
  | 0,_,_,_,_,_=>(false,0)
  | n+1,fuel,s,q,a,z=>match segment δ h s fuel q a with
      | .halt v=>(v,0)
      | .send t a'=>let p:=traverse δ h reset n reset (!s) t z a';(p.1,p.2+1)

theorem phases (δ:Machine b Γ) (h:ℤ) (T n:ℕ) (s:Bool) (q:Bits b) (a z:Memory Γ):
    traverse δ h T n T s q a z=run (segment δ h true T) (segment δ h false T) n s q
      (if s then a else z) (if s then z else a):=by
  induction n generalizing s q a z with
  | zero=>rfl
  | succ n ih=>
    cases s <;> simp only [traverse,run,Bool.false_eq_true,if_true,if_false]
    · cases p:segment δ h false T q a with
      | halt v=>rfl
      | send t a'=>simp only [Bool.not_false];rw [ih];rfl
    · cases p:segment δ h true T q a with
      | halt v=>rfl
      | send t a'=>simp only [Bool.not_true];rw [ih];rfl

def agrees (h:ℤ) (s:Bool) (m:Memory Γ) (c:Config b Γ):=∀p,side h p=s→m.tape p=c.tape p

theorem updated_active (h:ℤ) (s:Bool) (m:Memory Γ) (c:Config b Γ) (q:Bits b) (w:Γ) (d:Dir)
    (atHead:m.pos=c.pos) (ok:agrees h s m c):agrees h s (write m w d) (next c q w d):=by
  intro p hp
  change Function.update m.tape m.pos w p=Function.update c.tape c.pos w p
  rw [atHead]
  by_cases e:p=c.pos
  · subst p;simp
  · simpa [Function.update_of_ne e] using ok p hp

theorem waiting_agrees (h:ℤ) (s:Bool) (z:Memory Γ) (c:Config b Γ) (q:Bits b) (w:Γ) (d:Dir)
    (on:side h c.pos=s) (ok:agrees h (!s) z c):agrees h (!s) z (next c q w d):=by
  intro p hp
  change z.tape p=Function.update c.tape c.pos w p
  have ne:p≠c.pos:=by intro e;rw [e,on] at hp;cases s <;> contradiction
  rw [Function.update_of_ne ne];exact ok p hp

theorem operational (δ:Machine b Γ) (h:ℤ) {c:Config b Γ} (r:Execution δ c)
    (T n fuel:ℕ) (total:r.steps≤T) (rounds:r.steps≤n) (time:r.steps≤fuel)
    (s:Bool) (on:side h c.pos=s) (a z:Memory Γ) (head:a.pos=c.pos) (wait:z.pos=entry h (!s))
    (am:agrees h s a c) (zm:agrees h (!s) z c):
    traverse δ h T n fuel s c.state a z=(r.answer,r.crossings h):=by
  induction r generalizing n fuel s a z with
  | @stop c decision done=>
    cases n with
    | zero=>simp [Execution.steps] at rounds
    | succ n=>
      cases fuel with
      | zero=>simp [Execution.steps] at time
      | succ fuel=>
        have read:δ c.state (a.tape a.pos)=.halt decision:=by rw [head,am _ on,done]
        simp only [traverse,segment,read,Execution.answer,Execution.crossings]
  | @step c q w d move rest ih=>
    have ht:rest.steps+1≤T:=total
    cases n with
    | zero=>simp [Execution.steps] at rounds
    | succ n=>
      cases fuel with
      | zero=>simp [Execution.steps] at time
      | succ fuel=>
        have hn:rest.steps≤n:=by simpa [Execution.steps] using rounds
        have hf:rest.steps≤fuel:=by simpa [Execution.steps] using time
        have read:δ c.state (a.tape a.pos)=.move q w d:=by rw [head,am _ on,move]
        have eq:(write a w d).pos=(next c q w d).pos:=congrArg d.next head
        have ok:=updated_active h s a c q w d head am
        have wo:=waiting_agrees h s z c q w d on zm
        by_cases stays:side h (d.next c.pos)=s
        · have active:side h (write a w d).pos=s:=by rw [eq];exact stays
          have tail:=ih (n+1) fuel (by omega) (by omega) hf s stays (write a w d) z eq wait ok wo
          simp only [traverse,segment,read,if_pos active,Execution.answer,Execution.crossings,on,if_pos stays,add_zero]
          exact tail
        · have changed:side h (d.next c.pos)=!s:=by cases s <;> cases e:side h (d.next c.pos) <;> simp_all
          have out:side h (write a w d).pos≠s:=by rw [eq];exact stays
          have toBoundary:=crossing_entry h c.pos d (by simpa only [on] using stays)
          rw [changed] at toBoundary
          let standby:Memory Γ:=⟨entry h s,(write a w d).tape⟩
          have standbyHead:standby.pos=entry h (!(!s)):=by simp [standby]
          have standbyMem:agrees h (!(!s)) standby (next c q w d):=by simpa only [Bool.not_not] using ok
          have tail:=ih n T (by omega) hn (by omega) (!s) changed z standby (wait.trans toBoundary.symm) standbyHead wo standbyMem
          simp only [traverse,segment,read,if_neg out,Execution.answer,Execution.crossings,on,if_neg stays]
          change ((traverse δ h T n T (!s) q z standby).1,(traverse δ h T n T (!s) q z standby).2+1)=_
          change traverse δ h T n T (!s) q z standby=(rest.answer,rest.crossings h) at tail
          rw [tail]

#print axioms crossing_entry
#print axioms phases
#print axioms operational
end Paper7.OneTape
