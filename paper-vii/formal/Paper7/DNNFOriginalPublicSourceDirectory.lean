import Paper7.DNNFOriginalPublicSourceGrammar
import Paper7.DNNFOriginalPublicSourceExpand

/-! Physical source addresses are accumulated by a unary work head.
The directory pass prints a tagged unary address for each name or sign.
The second work head temporarily counts the printed digits and restores
the address head; the terminal record gives the first blank location. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
open WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer

inductive Phase where | main | down | home | done
inductive Mark where | start (t : Tag) | tick | seal

def phaseCode : Phase→Fin 4 | .main=>0 | .down=>1 | .home=>2 | .done=>3
def fromPhase (n : Fin 4) : Phase := match n.val with | 0=>.main | 1=>.down | 2=>.home | _=>.done
def phases : Streaming.Alphabet Phase 2 := number phaseCode fromPhase (by intro x;cases x <;> rfl)

def tagRead (n : Fin 8) : Tag := match n.val with | 1=>.bit false | 2=>.bit true | 3=>.bag | 4=>.literal | 5=>.polarity | _=>.stop
def tags : Streaming.Alphabet Tag 3 := number codeTag tagRead (by intro x;cases x with | bit b=>cases b <;> rfl | _=>rfl)

def markCode : Mark→Fin 8 | .start t=>Fin.ofNat _ ((codeTag t).val+1) | .tick=>7 | .seal=>0
def markBits (x : Mark) := bits (BitVec.ofFin (markCode x) : BitVec 3)

structure Decision where
  mode : Phase
  src : Fin 3
  index : Fin 3
  extra : Fin 3
  put : Option Mark

def decision : Phase→Tag→Tag→Tag→Decision
  | .main,.bit _,_,_=>⟨.main,2,2,1,none⟩
  | .main,t,_,_=>⟨.down,1,1,1,some (.start t)⟩
  | .down,_,.bit true,_=>⟨.home,1,1,1,none⟩
  | .down,_,_,_=>⟨.down,1,0,2,some .tick⟩
  | .home,t,_,.bit true=>⟨if t=.stop then .done else .main,2,2,1,some .seal⟩
  | .home,_,_,_=>⟨.home,1,2,0,none⟩
  | .done,_,_,_=>⟨.done,1,1,1,none⟩

def driver : Cursors.Driver Phase Tag Mark 2 3 3 :=
  ⟨phases,tags,markBits,.seal,fun mode input=>
    let r:=decision mode (input 0) (input 1) (input 2)
    ⟨r.mode,![r.src,r.index,r.extra],r.put⟩⟩

def origin (z : ℤ) : Tag := if z=0 then .bit true else .stop
def inputs (f : ℤ→Tag) : Fin 3→ℤ→Tag := ![f,origin,origin]
def state (ph : Phase) (p k d : ℤ) (xs : List Mark) : Cursors.State Phase Mark 3 := ⟨ph,![p,k,d],xs⟩
abbrev Runs (f : ℤ→Tag) := Cursors.Runs driver (inputs f)

theorem stepped (f : ℤ→Tag) (ph : Phase) (p k d : ℤ) (ys : List Mark) (r : Decision)
    (h : decision ph (f p) (origin k) (origin d)=r) :
    Runs f (state ph p k d ys) 1 (state r.mode (p+displacement r.src) (k+displacement r.index)
      (d+displacement r.extra) (ys++r.put.toList)) := by
  have first:=Cursors.single driver (inputs f) (state ph p k d ys)
  have eq : driver.transition ph (fun i=>inputs f i ((state ph p k d ys).heads i))=
      ⟨r.mode,![r.src,r.index,r.extra],r.put⟩ := by
    change (let s:=decision ph (f p) (origin k) (origin d); (⟨s.mode,![s.src,s.index,s.extra],s.put⟩ : Cursors.Rule Phase Mark 3)) = _
    rw [h]
  rw [show (state ph p k d ys).mode=ph from rfl,eq] at first
  apply first.trans
  apply congrArg (Cursors.frame driver (inputs f))
  apply Cursors.State.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,rfl⟩
  funext i
  fin_cases i <;> rfl

theorem drain (f : ℤ→Tag) (p d : ℤ) (n : ℕ) (ys : List Mark) :
    Runs f (state .down p n d ys) n (state .down p 0 (d+n) (ys++List.replicate n .tick)) := by
  induction n generalizing d ys with
  | zero=>simp [Runs,Cursors.Runs,MultiTape.run]
  | succ n ih=>
    have ne : (n:ℤ)+1≠0:=by omega
    have eq : decision .down (f p) (origin (n+1)) (origin d)=⟨.down,1,0,2,some .tick⟩:=by simp [decision,origin,ne]
    have A : Runs f (state .down p (n+1) d ys) 1 (state .down p n (d+1) (ys++[.tick])):=by
      simpa [displacement] using stepped f _ _ _ _ _ _ eq
    have val : d+1+n=d+((n+1:ℕ):ℤ):=by omega
    have res:=A.chain driver (ih (d+1) (ys++[.tick]))
    simpa only [Nat.one_add,val,Nat.cast_add,Nat.cast_one,List.append_assoc,List.cons_append,List.nil_append,List.replicate_succ] using res

theorem restore (f : ℤ→Tag) (p h : ℤ) (n : ℕ) (ys : List Mark) :
    Runs f (state .home p h n ys) n (state .home p (h+n) 0 ys) := by
  induction n generalizing h with
  | zero=>simp [Runs,Cursors.Runs,MultiTape.run]
  | succ n ih=>
    have ne : (n:ℤ)+1≠0:=by omega
    have eq : decision .home (f p) (origin h) (origin (n+1))=⟨.home,1,2,0,none⟩:=by simp [decision,origin,ne]
    have A : Runs f (state .home p h (n+1) ys) 1 (state .home p (h+1) n ys):=by
      simpa [displacement] using stepped f _ _ _ _ _ _ eq
    have val : h+1+n=h+((n+1:ℕ):ℤ):=by omega
    simpa only [Nat.one_add,val,Nat.cast_add,Nat.cast_one] using A.chain driver (ih (h+1))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.drain
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.restore
