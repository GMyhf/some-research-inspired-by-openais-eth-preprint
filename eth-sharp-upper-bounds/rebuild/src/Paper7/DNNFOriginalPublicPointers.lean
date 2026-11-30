import Paper7.DNNFOriginalPublicExpansion
import Paper7.WordMultiTapeCursors

/-! A four-tape public pointer printer. For each binary node it scans the
right subtree backwards, counts outstanding children by movements of an
origin-marked tape head, and returns to its node using a second physical
counter. Each pointer-distance digit is emitted during the scan. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
open WordSimulation WordSimulation.MultiTape

inductive Letter where | atom | unary | binary | tick | zero | other
  deriving DecidableEq
inductive Phase where | main | descend | test | home
  deriving DecidableEq

def letterNum : Letter→Fin 8 | .atom=>0 | .unary=>1 | .binary=>2 | .tick=>3 | .zero=>4 | .other=>5
def readLetter (i : Fin 8) : Letter := match i.val with | 0=>.atom | 1=>.unary | 2=>.binary | 3=>.tick | 4=>.zero | _=>.other
def alpha : Streaming.Alphabet Letter 3 where
  put x:=bits (BitVec.ofFin (letterNum x) : BitVec 3)
  get v:=readLetter (bitWord v).toFin
  exact:=by intro x;rw [bitWord_bits,BitVec.toFin_ofFin];cases x <;> rfl

def number : Phase→Fin 4 | .main=>0 | .descend=>1 | .test=>2 | .home=>3
def fromNumber (i : Fin 4) : Phase := match i.val with | 0=>.main | 1=>.descend | 2=>.test | _=>.home
def reg : Streaming.Alphabet Phase 2 where
  put x:=bits (BitVec.ofFin (number x) : BitVec 2)
  get v:=fromNumber (bitWord v).toFin
  exact:=by intro x;rw [bitWord_bits,BitVec.toFin_ofFin];cases x <;> rfl

def digit : Arity→Letter | .atom=>.atom | .unary=>.unary | .binary=>.binary

structure Step where
  mode : Phase
  read : Fin 3
  pending : Fin 3
  distance : Fin 3
  emit : Option Letter

def command : Phase→Letter→Letter→Letter→Step
  | .main,.binary,_,_=>⟨.descend,0,2,2,some .tick⟩
  | .main,a,_,_=>⟨.main,2,1,1,some a⟩
  | .descend,.atom,_,_=>⟨.test,0,0,2,some .tick⟩
  | .descend,.binary,_,_=>⟨.test,0,2,2,some .tick⟩
  | .descend,_,_,_=>⟨.test,0,1,2,some .tick⟩
  | .test,_,.zero,_=>⟨.home,1,1,1,none⟩
  | .test,_,_,_=>⟨.descend,1,1,1,none⟩
  | .home,_,_,.zero=>⟨.main,2,1,1,some .binary⟩
  | .home,_,_,_=>⟨.home,2,1,0,none⟩

def driver : Cursors.Driver Phase Letter Letter 2 3 3 :=
  ⟨reg,alpha,alpha.put,.other,fun m x=>
    let r:=command m (x 0) (x 1) (x 2)
    ⟨r.mode,![r.read,r.pending,r.distance],r.emit⟩⟩

def origin (z : ℤ) : Letter := if z=0 then .zero else .other
def inputs (f : ℤ→Letter) : Fin 3→ℤ→Letter := ![f,origin,origin]
def state (ph : Phase) (p k d : ℤ) (xs : List Letter) : Cursors.State Phase Letter 3 := ⟨ph,![p,k,d],xs⟩
abbrev Runs (f : ℤ→Letter) := Cursors.Runs driver (inputs f)

theorem step_rule (f : ℤ→Letter) (ph : Phase) (p k d : ℤ) (ys : List Letter) (r : Step)
    (h : command ph (f p) (origin k) (origin d)=r) :
    Runs f (state ph p k d ys) 1 (state r.mode (p+displacement r.read) (k+displacement r.pending)
      (d+displacement r.distance) (ys++r.emit.toList)) := by
  have first:=Cursors.single driver (inputs f) (state ph p k d ys)
  have eq : driver.transition ph (fun i=>inputs f i ((state ph p k d ys).heads i))=
      ⟨r.mode,![r.read,r.pending,r.distance],r.emit⟩ := by
    change (let s:=command ph (f p) (origin k) (origin d); (⟨s.mode,![s.read,s.pending,s.distance],s.emit⟩ : Cursors.Rule Phase Letter 3)) = _
    rw [h]
  rw [show (state ph p k d ys).mode=ph from rfl,eq] at first
  apply first.trans
  apply congrArg (Cursors.frame driver (inputs f))
  apply Cursors.State.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,rfl⟩
  funext i
  fin_cases i <;> rfl

theorem scan_atom (f : ℤ→Letter) (p k d : ℤ) (ys : List Letter) (h : f p=.atom) :
    Runs f (state .descend p k d ys) 1 (state .test (p-1) (k-1) (d+1) (ys++[.tick])) := by
  have eq : command .descend (f p) (origin k) (origin d)=⟨.test,0,0,2,some .tick⟩:=by rw [h];rfl
  exact step_rule f _ _ _ _ _ _ eq

theorem scan_one (f : ℤ→Letter) (p k d : ℤ) (ys : List Letter) (h : f p=.unary) :
    Runs f (state .descend p k d ys) 1 (state .test (p-1) k (d+1) (ys++[.tick])) := by
  have eq : command .descend (f p) (origin k) (origin d)=⟨.test,0,1,2,some .tick⟩:=by rw [h];rfl
  simpa [displacement] using step_rule f _ _ _ _ _ _ eq

theorem scan_two (f : ℤ→Letter) (p k d : ℤ) (ys : List Letter) (h : f p=.binary) :
    Runs f (state .descend p k d ys) 1 (state .test (p-1) (k+1) (d+1) (ys++[.tick])) := by
  have eq : command .descend (f p) (origin k) (origin d)=⟨.test,0,2,2,some .tick⟩:=by rw [h];rfl
  exact step_rule f _ _ _ _ _ _ eq

theorem keep_going (f : ℤ→Letter) (p k d : ℤ) (ys : List Letter) (pos : k≠0) :
    Runs f (state .test p k d ys) 1 (state .descend p k d ys) := by
  have eq : command .test (f p) (origin k) (origin d)=⟨.descend,1,1,1,none⟩:=by simp [origin,pos,command]
  simpa [displacement] using step_rule f _ _ _ _ _ _ eq

def Loaded (f : ℤ→Letter) (p : ℤ) (xs : List Arity) := ∀j : Fin xs.length,f (p+j.val)=digit (xs.get j)

theorem parts (f : ℤ→Letter) (p : ℤ) (xs ys : List Arity) (h : Loaded f p (xs++ys)) :
    Loaded f p xs ∧ Loaded f (p+xs.length) ys := by
  constructor
  · intro i
    have bound : i.val<(xs++ys).length:=by simp;omega
    simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using h ⟨i.val,bound⟩
  · intro i
    have bound : xs.length+i.val<(xs++ys).length:=by simp
    simpa [List.getElem_append_right,add_assoc] using h ⟨xs.length+i.val,bound⟩

theorem last (f : ℤ→Letter) (p : ℤ) (a : Arity) (h : Loaded f p [a]) : f p=digit a:=by simpa using h ⟨0,by simp⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Pointers.step_rule
