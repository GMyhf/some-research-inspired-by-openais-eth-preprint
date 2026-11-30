import Paper7.WordMultiTapeCounterSegment

/-! Iteration over a finite, physically encoded input file. Each source
symbol selects one fixed statement, with a real input-head step between
symbols. The source has a genuine blank EOF. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold
open Stmt

inductive Pass (code : X→Stmt Z k) : Store Z k→List X→ℕ→Store Z k→Prop
  | nil (s) : Pass code s [] 0 s
  | cons : Does (code x) s u m→Pass code m xs v t→Pass code s (x::xs) ((u+1)+v) t

theorem Pass.join {code : X→Stmt Z k} (u : Pass code s xs n m) (v : Pass code m ys p t) :
    Pass code s (xs++ys) (n+p) t:=by
  induction u with
  | nil=>simpa using v
  | cons h _ ih=>simpa only [List.cons_append,Nat.add_assoc] using Pass.cons h (ih v)

def disk (xs : List X) (z : ℤ) : Option X:=if z<0 then none else xs[z.toNat]?
def Present (f : ℤ→Option X) (p : ℤ) (xs : List X):=∀i : Fin xs.length,f (p+i.val)=some (xs.get i)

theorem loaded (xs : List X) : Present (disk xs) 0 xs:=by intro i;simp [disk]
theorem finished (xs : List X) : disk xs xs.length=none:=by simp [disk]

theorem pass (r : ℕ) (symbol : Streaming.Alphabet (Option X) (b+1)) (output : Z→Fin (b+1)→Bool) (blank : Z)
    (f : X→Stmt Z k) (capacity : ∀x,(f x).size<2^r) (stream : ℤ→Option X) (p : ℤ) {xs : List X}
    (src : Present stream p xs) {s t : Store Z k} (trace : Pass f s xs n t) :
    let A:=compiler r symbol output blank
    let P:=assembled r f
    ∃u,u≤n ∧ run (machine A P) (frame A P stream p (s.atPC A.entry)) u=
      frame A P stream (p+xs.length) (t.atPC A.entry) := by
  induction trace generalizing p with
  | nil s=>exact ⟨0,le_rfl,by simp [MultiTape.run]⟩
  | @cons x s u m xs v t first _ ih=>
    have head_ : stream p=some x:=by simpa using src ⟨0,by simp⟩
    have tail : Present stream (p+1) xs:=by
      intro i
      have eq : p+1+i.val=p+(i.succ.val:ℤ):=by change p+1+(i.val:ℤ)=p+((i.val+1:ℕ):ℤ);push_cast;omega
      rw [eq];exact src i.succ
    obtain ⟨a,ha,one⟩:=statement r symbol output blank f x (capacity x) stream p head_ s m u first
    obtain ⟨b,hb,rest⟩:=ih (p+1) tail
    have eq : p+1+xs.length=p+(x::xs).length:=by simp;omega
    refine ⟨a+b,Nat.add_le_add ha hb,?_⟩
    rw [RecordSource.Printer.run_add,one,rest,eq]

theorem complete (r : ℕ) (symbol : Streaming.Alphabet (Option X) (b+1)) (output : Z→Fin (b+1)→Bool) (blank : Z)
    (f : X→Stmt Z k) (capacity : ∀x,(f x).size<2^r) (xs : List X) {s t : Store Z k} (trace : Pass f s xs n t) :
    let A:=compiler r symbol output blank
    let P:=assembled r f
    ∃u,u≤n ∧ let C:=run (machine A P) (frame A P (disk xs) 0 (s.atPC A.entry)) u
      C=frame A P (disk xs) xs.length (t.atPC A.entry) ∧ (machine A P).table.get (code (read C))=none := by
  let A:=compiler r symbol output blank
  let P:=assembled r f
  obtain ⟨u,hu,ran⟩:=pass r symbol output blank f capacity (disk xs) 0 (loaded xs) trace
  simp only [zero_add] at ran
  refine ⟨u,hu,ran,?_⟩
  simp only [ran];exact eof A P _ _ _ (finished xs)

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.complete
