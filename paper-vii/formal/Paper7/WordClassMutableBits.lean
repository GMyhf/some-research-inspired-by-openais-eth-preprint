import Paper7.WordClassPhysicalRowFields
import Paper7.WordClassBooleanOriginal
import Paper7.WordClassPhysicalLayout

/-! A second public presentation permits the original mutable one-bit truth
instructions. A record lists its two source addresses, destination address
and four truth-table bits. All writes, including overwrites, target the
explicitly allocated word bank. -/
noncomputable section
namespace Paper7.WordClass.Physical.Mutable
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation
open WordSimulation WordSimulation.MultiTape Interpreter Flat
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def instruction (r:Row):W:=pair (tally r.first) (pair (tally r.second) (pair (tally r.dst) (opcodeTruth r)))
structure Assembly where
  n : ℕ
  arena : ℕ
  body : List Row
  ports : List ℕ
  allocated : n≤arena
  legal : Inside arena body
  named : ∀i∈ports,i<arena

def file (a:Assembly):W:=pair (tally a.arena) (pair (FoldFiles.frames (a.body.map instruction)) (names a.ports))
def program (a:Assembly):ProgramFile:=adapter a.n a.ports.length a.body (fun j=>a.ports[j])
def return_ (a:Assembly) (x:Fin a.n→Bool):W:=a.ports.map fun (i:ℕ)=>rows 0 (external x) a.body i

theorem native (a:Assembly) (x:Fin a.n→Bool) :
    List.ofFn (result (program a) x 1)=return_ a x := by
  apply List.ext_getElem
  · simp [program,adapter,return_]
  · intro j h h'
    have limit:j<a.ports.length:=by simpa [return_] using h'
    have exact_:=row_to_word a.body (fun k:Fin a.ports.length=>a.ports[k]) x ⟨j,limit⟩
    simp only [return_,List.getElem_map,List.getElem_ofFn]
    exact exact_

structure Job where
  a : Assembly
  x : Fin a.n→Bool

namespace Job

def listing (z:Job):=z.a.body.map instruction
def mem (z:Job) (j:ℕ):=rows 0 (external z.x) (z.a.body.take j)
def state (z:Job) (j:ℕ):=List.ofFn (fun i:Fin z.a.arena=>mem z j i.val)
def start (z:Job):=pair (file z.a) (List.ofFn z.x)
abbrev Live:=FoldFiles.Live listing
def head (p:Live):Row:=p.1.a.body[p.2.val]'(by simpa [listing] using p.2.isLt)
theorem inside (p:Live): (head p).first<p.1.a.arena ∧ (head p).second<p.1.a.arena ∧ (head p).dst<p.1.a.arena :=
  p.1.a.legal _ (List.getElem_mem _)
theorem record (p:Live): (listing p.1)[p.2.val]=instruction (head p):=by simp [listing,head]

theorem written (p:Live) (i:Fin p.1.a.arena):
    mem p.1 (p.2.val+1) i.val=
      if i.val=(head p).dst then truth (head p).lut (mem p.1 p.2.val (head p).first) (mem p.1 p.2.val (head p).second)
      else mem p.1 p.2.val i.val := by
  have fit:p.2.val<p.1.a.body.length:=by simpa [listing] using p.2.isLt
  unfold mem
  rw [List.take_succ_eq_append_getElem fit,rows_append]
  change writeRow 0 (mem p.1 p.2.val) (head p) i.val=_
  split
  next eq=>rw [eq,last_write];rfl
  next ne=>exact other_write _ _ i.val ne

theorem next : Computes (FoldFiles.ask listing state) (FoldFiles.got listing state) := by
  let s:=FoldFiles.ask listing state
  have rec_:Prints s (instruction∘head):=(copy s).first.congr record
  have old:Prints s (fun p=>state p.1 p.2.val):=(copy s).second
  let word (p:Live) (i:Fin p.1.a.arena):=mem p.1 p.2.val i.val
  let left (p:Live):Fin p.1.a.arena:=⟨(head p).first,(inside p).1⟩
  let right (p:Live):Fin p.1.a.arena:=⟨(head p).second,(inside p).2.1⟩
  have l:=digit (x:=word) old left rec_.first
  have r:=digit (x:=word) old right rec_.second.first
  have out:=Call.table_bit rec_.second.second.second l r
  let sz:=fun p:Live=>p.1.a.arena
  let packed:=indexed s sz
  have ctx:Prints packed (s∘Sigma.fst):=(copy packed).first
  have index:Num packed (fun p=>p.2.val):=(copy packed).second
  have dst:=ctx.then_ (rec_.second.second.first.reindex Sigma.fst)
  have eq:=Capped.totalize (MainUniform.Numbers.equals index.computes dst.computes)
  have previous:=digit (x:=fun p=>word p.1) (ctx.then_ (old.reindex Sigma.fst)) Sigma.snd index
  have chosen:=NativeDfsLeaf.MaskFile.choose eq (ctx.then_ (out.reindex Sigma.fst)) previous
  let next_ (p:Live) (i:Fin (sz p)):=mem p.1 (p.2.val+1) i.val
  have bit_:Flag packed (fun p=>next_ p.1 p.2):=chosen.congr (by
    intro p
    dsimp only [Function.comp_apply,next_]
    rw [written p.1 p.2]
    by_cases h:p.2.val=(head p.1).dst <;> simp [h,word,left,right,truth_table])
  have size_:Num s sz:=old.length_.congr (by intro p;simp [state,sz])
  exact (vector s sz next_ size_ bit_).computes

theorem execute : Prints (FoldFiles.base listing state) (fun z=>state z z.a.body.length) := by
  have small (p:Job) (j:ℕ) (_:j≤(listing p).length) : (state p j).length≤1*((FoldFiles.base listing state p).length+1)^1:=by
    simp [state,FoldFiles.base,NativeDfsLeaf.Product.pair_size];omega
  apply (Capped.totalize (FoldFiles.polynomial listing state next 1 1 small)).congr
  intro z;simp [listing]

end Job
end Paper7.WordClass.Physical.Mutable
#print axioms Paper7.WordClass.Physical.Mutable.native
#print axioms Paper7.WordClass.Physical.Mutable.Job.execute
