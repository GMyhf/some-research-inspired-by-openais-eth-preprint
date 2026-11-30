import Paper7.BooleanExpressions
import Paper7.TruthCNF

/-! A one-pass version of expression compilation. Relocating any already
emitted operand uses one addition of a stored gate count, independent
of the nesting of either expression. -/

namespace Paper7.IndexedNand
open SharedCircuit BooleanExpressions
variable {I:Type} {n:ℕ}
structure Frame (I:Type) (n:ℕ) where
  length : ℕ
  body : Program (BoolGate I) length
  output : Fin length
  span : ℕ
  size_eq : length=n+span
  visits : ℕ

def old (p:Frame I n) (i:Fin n) : Fin p.length:=⟨i.val+p.span,by rw [p.size_eq];have:=i.isLt;omega⟩
def native (p:Frame I n):Built I n:=⟨p.length,p.body,old p,p.output⟩

def addLeaf (p:Program (BoolGate I) n) (g:BoolGate I n) : Frame I n :=
  ⟨n+1,.push p g,0,1,rfl,1⟩

def addNot (a:Frame I n) : Frame I n :=
  ⟨a.length+1,.push a.body (.nand a.output a.output),0,a.span+1,by rw [a.size_eq];omega,a.visits+1⟩

def addAnd (a:Frame I n) (b:Frame I a.length) : Frame I n :=
  ⟨b.length+2,.push (.push b.body (.nand (old b a.output) b.output)) (.nand 0 0),0,
    a.span+b.span+2,by have h:=b.size_eq;have k:=a.size_eq;omega,a.visits+b.visits+1⟩

def addOr (a:Frame I n) (b:Frame I a.length) : Frame I n :=
  ⟨b.length+3,.push (.push (.push b.body (.nand (old b a.output) (old b a.output)))
      (.nand b.output.succ b.output.succ)) (.nand 1 0),0,
    a.span+b.span+3,by have h:=b.size_eq;have k:=a.size_eq;omega,a.visits+b.visits+1⟩

def build : (e:Expr I)→{n:ℕ}→Program (BoolGate I) n→Frame I n
  | .input i,_,p=>addLeaf p (.input i)
  | .constant b,_,p=>addLeaf p (.constant b)
  | .not e,_,p=>addNot (build e p)
  | .and e f,_,p=>let a:=build e p;addAnd a (build f a.body)
  | .or e f,_,p=>let a:=build e p;addOr a (build f a.body)

private def nativeNot (a:Built I n) : Built I n:=
  ⟨a.length+1,.push a.body (.nand a.output a.output),fun i=>(a.old i).succ,0⟩

private def nativeAnd (a:Built I n) (k:(m:ℕ)→Program (BoolGate I) m→Built I m) : Built I n:=
  let b:=k a.length a.body
  ⟨b.length+2,.push (.push b.body (.nand (b.old a.output) b.output)) (.nand 0 0),
    fun i=>(b.old (a.old i)).succ.succ,0⟩

private def nativeOr (a:Built I n) (k:(m:ℕ)→Program (BoolGate I) m→Built I m) : Built I n:=
  let b:=k a.length a.body
  ⟨b.length+3,.push (.push (.push b.body (.nand (b.old a.output) (b.old a.output)))
      (.nand b.output.succ b.output.succ)) (.nand 1 0),fun i=>(b.old (a.old i)).succ.succ.succ,0⟩

theorem certified (e:Expr I) (p:Program (BoolGate I) n) :
    native (build e p)=BooleanExpressions.build e p := by
  induction e generalizing n with
  | input _ | constant _=>rfl
  | not e ih=>
    change _=nativeNot (BooleanExpressions.build e p)
    rw [←ih]
    change Built.mk _ _ _ _=Built.mk _ _ _ _
    congr
  | and e f ie jf=>
    change _=nativeAnd (BooleanExpressions.build e p) (fun _=>BooleanExpressions.build f)
    have eq:(fun (m:ℕ) (v:Program (BoolGate I) m)=>native (build f v))=(fun _=>BooleanExpressions.build f):=by
      funext m v;exact jf v
    rw [←ie,←eq]
    change Built.mk _ _ _ _=Built.mk _ _ _ _
    congr
    funext i;apply Fin.ext;dsimp [native,build,old,addAnd];omega
  | or e f ie jf=>
    change _=nativeOr (BooleanExpressions.build e p) (fun _=>BooleanExpressions.build f)
    have eq:(fun (m:ℕ) (v:Program (BoolGate I) m)=>native (build f v))=(fun _=>BooleanExpressions.build f):=by
      funext m v;exact jf v
    rw [←ie,←eq]
    change Built.mk _ _ _ _=Built.mk _ _ _ _
    congr
    funext i;apply Fin.ext;dsimp [native,build,old,addOr];omega

theorem work (e:Expr I) (p:Program (BoolGate I) n) :
    (build e p).span=e.charge ∧ (build e p).visits≤e.charge := by
  induction e generalizing n with
  | input _ | constant _=>exact ⟨rfl,le_rfl⟩
  | not e ih=>
    have h:=ih p
    change _+1=_+1 ∧ _+1≤_+1
    omega
  | and e f ie jf=>
    have a:=ie p;have b:=jf (build e p).body
    change _+_+2=_+_+2 ∧ _+_+1≤_+_+2
    omega
  | or e f ie jf=>
    have a:=ie p;have b:=jf (build e p).body
    change _+_+3=_+_+3 ∧ _+_+1≤_+_+3
    omega

def boolCopy : {n:ℕ}→Program (BoolGate I) n→Program (TruthCNF.Gate I) n×ℕ
  | _,.empty=>(.empty,0)
  | _,.push p g=>let a:=boolCopy p;(.push a.1 (TruthCNF.ofNandGate g),a.2+1)

theorem bool_spec (p:Program (BoolGate I) n) : boolCopy p=(TruthCNF.ofNand p,n) := by
  induction p with
  | empty=>rfl
  | push p g ih=>rw [boolCopy,ih];rfl

#print axioms certified
#print axioms work
end Paper7.IndexedNand
