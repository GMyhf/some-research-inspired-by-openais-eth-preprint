import Paper7.CircuitLanguagePadding
import Paper7.CircuitLanguageDecoderOptional
import Paper7.CircuitLanguageUnaryPhysicalEncoder

/-! The exact source zero-padding reduction is physically printed:
retain every original binary digit and append precisely height minus
n zeros. The immutable input includes arbitrary trailing zeros. -/
namespace Paper7.CircuitLanguages.Preparation.Padded
open Relativized Counter CountBank ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def consume (i j : Fin K) : Stmt Bool K:=.loop i ((Stmt.dec i).seq (.dec j))
theorem consumed (s : Store Bool K) (i j : Fin K) (diff : i≠j) :
    Does (consume i j) s (3*s.reg i+1) ((s.set i 0).set j (s.reg j-s.reg i)) := by
  let f h:=(s.set i h).set j (s.reg j-(s.reg i-h))
  have pick (h : ℕ) : (f h).reg i=h:=by simp [f,Store.set,update,diff]
  have body (h : ℕ) (small : h<s.reg i) : Does ((Stmt.dec i).seq (.dec j)) (f (h+1)) 2 (f h) := by
    let a:=f (h+1)
    have p:=Does.seq (Does.dec a i) (Does.dec (a.set i (a.reg i-1)) j)
    have eq : (a.set i (a.reg i-1)).set j ((a.set i (a.reg i-1)).reg j-1)=f h := by
      apply Store.extensional
      · intro l
        by_cases e : l=i
        · subst l;simp [a,f,Store.set,update,diff]
        by_cases g : l=j
        · subst l;simp [a,f,Store.set,update,Ne.symm diff];omega
        · simp [a,f,Store.set,update,e,g]
      · rfl
    rw [←eq];exact p
  have goes:=countdown i ((Stmt.dec i).seq (.dec j)) f (s.reg i) 2 (fun h _=>pick h) body
  have init : f (s.reg i)=s:=by simp [f,set_self]
  rw [init] at goes
  simpa [consume,f] using goes

def fill : Stmt Bool 13:=(consume 11 10).seq (emitUnary 10 false)
def program (k : ℕ) : Piece 13:=((CountBank.init (k+1)).thenDo (.ofCode (scan some (fun _=>false)))).thenDo (.arith fill)
def fee (k n : ℕ) := (2*n+1+1+feeInit n (k+1))+1+n+1+(3*n+1+(3*Padding.height k n+1))
def total (k n : ℕ) := fee k n+Padding.height k n+4

theorem raw (k : ℕ) (x : Input) : Fields.bits (Padding.put k x)=Fields.bits x++List.replicate (Padding.height k x.1-x.1) false := by
  have hn:=Padding.width_le_height k x.1
  apply List.ext_getElem
  · simp only [Fields.bits,Padding.put,List.length_ofFn,List.length_append,List.length_replicate];omega
  · intro i lhs rhs
    change (List.ofFn (Padding.extend x.2 (Padding.height k x.1)))[i]=_
    rw [List.getElem_ofFn]
    by_cases live : i<x.1
    · have len : i<(Fields.bits x).length:=by simpa [Fields.bits] using live
      rw [List.getElem_append_left len]
      simp [Padding.extend,live,Fields.bits]
    · have len : (Fields.bits x).length ≤ i :=by simpa [Fields.bits] using Nat.le_of_not_gt live
      rw [List.getElem_append_right len,List.getElem_replicate]
      simp [Padding.extend,live]

theorem puts (k : ℕ) (x : Input) (A : Word→Bool) :
    ∃d : Data 13,Runs (program k) x A Data.empty d (fee k x.1) ∧ d.word=Fields.bits (Padding.put k x) := by
  let n:=x.1
  let h:=Padding.height k n
  let w:=Fields.bits x
  let a:=bank n h 0 (empty w)
  let b:=(a.set 11 0).set 10 (h-n)
  have cp:=ThinQuery.copied [] w A a.reg []
  simp only [List.nil_append,List.length_nil] at cp
  rw [show Fields.word w=x from Fields.word_bits x,show w.length=n from List.length_ofFn] at cp
  change Runs (.ofCode (scan some (fun _ : Fin 13=>false))) x A (start n h) ⟨0+(n:ℤ),a.reg,w⟩ n at cp
  rw [zero_add] at cp
  have first:=run_join (CountBank.prepared (k+1) x A) cp
  have sub : Does (consume 11 10) a (3*n+1) b:=consumed a _ _ (by decide)
  have start := emitted b (10:Fin 13) false
  have last:=run_arith x A (n:ℤ) (Does.seq sub start)
  refine ⟨_,run_more (run_join first last) ?_,?_⟩
  · change (2*n+1+1+feeInit n (k+1))+1+n+1+(3*n+1+(3*(h-n)+1))≤_
    change (2*n+1+1+feeInit n (k+1))+1+n+1+(3*n+1+(3*(h-n)+1))≤(2*n+1+1+feeInit n (k+1))+1+n+1+(3*n+1+(3*h+1))
    have le : h-n≤h:=Nat.sub_le ..;omega
  · rw [raw];rfl

theorem polynomial (k : ℕ) : PolyBound (total k) := by
  have n:=PolyBound.identity
  have base:=n.add (PolyBound.constant 2)
  have height : PolyBound (Padding.height k):=base.pow (k+1)
  have clk : PolyBound (fun n=>PowerCounter.clock (n+2) (k+1)) := by
    apply (((PolyBound.constant (k+1+1)).mul (((PolyBound.constant 10).mul base).add (PolyBound.constant 6))).mul height).dominated
    intro n;exact PowerCounter.clock_bound (n+2) _ (by omega)
  unfold total fee feeInit
  repeat' first | exact n | exact height | exact clk | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul

theorem printer (k : ℕ) : PrintsWithin (warm (program k)) (port 13) (Padding.put k) (total k) := by
  apply compiled_print (program k) _ (fee k) (Padding.height k)
  · exact fun x=>puts k x _
  · exact fun _=>le_rfl

end Paper7.CircuitLanguages.Preparation.Padded
#print axioms Paper7.CircuitLanguages.Preparation.Padded.printer
