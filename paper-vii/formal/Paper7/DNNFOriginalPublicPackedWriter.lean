import Paper7.DNNFOriginalPublicPackedCell

/-! A single finite counter body prints two copies from two dynamic
sources to two dynamic destinations and advances both source and
destination heads. Source stride is a fixed program constant. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Writer
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt

abbrev Bank:=Store RecordSource.Sym 8
def active (x y u v n : ℕ) (out : List RecordSource.Sym) : Bank:=⟨![x,y,u,v,n,0,0,0],out⟩
def pair (x y u v : ℕ) : List Flat.Scatter.Move:=[(x,u),(y,v)]
def lut:=Flat.mask (fun x _=>x)
def pairRefs : List (RefOp 8):=gateRefs 0 0 2 lut++gateRefs 1 1 3 lut
def copyPair : Stmt RecordSource.Sym 8:=requests 6 7 pairRefs
def bump (s : ℕ) : Stmt RecordSource.Sym 8:=
  .seq (advance 0 s) (.seq (advance 1 s) (.seq (.inc 2) (.seq (.inc 3) (.dec 4))))
def inner (s : ℕ) : Stmt RecordSource.Sym 8:=.seq copyPair (bump s)
def job (cap s : ℕ):=6*(10*cap+5)+1+(2*s+5)
def file (ps : List Flat.Scatter.Move):=Compare.file (Flat.Scatter.program ps)

theorem append_file (ps qs : List Flat.Scatter.Move) : file (ps++qs)=file ps++file qs:=by simp [file,Flat.Scatter.program,Compare.add_file]

theorem transmitted (x y u v n : ℕ) (out : List RecordSource.Sym) :
    let S:=active x y u v n out
    Does copyPair S (billing S.reg pairRefs) (active x y u v n (out++file (pair x y u v))) := by
  let S:=active x y u v n out
  have safe : ∀r∈pairRefs,r.1≠6 ∧ r.1≠7:=by simp [pairRefs,gateRefs]
  have h:=requested S 6 7 pairRefs (by decide) rfl rfl safe
  have img : effective S.reg pairRefs=(Flat.Scatter.program (pair x y u v)).flatMap RecordSource.gate:=by
    simp [S,effective,pairRefs,gateRefs,active,pair,Flat.Scatter.program,Flat.Scatter.line,Flat.binaryRow,RecordSource.gate,lut]
  rw [img] at h
  exact h

theorem advanced_pair (x y u v n s : ℕ) (out : List RecordSource.Sym) :
    Does (bump s) (active x y u v (n+1) out) (2*s+5) (active (x+s) (y+s) (u+1) (v+1) n out) := by
  let S:=active x y u v (n+1) out
  let A:=S.set 0 (x+s)
  let B:=A.set 1 (y+s)
  let C:=B.set 2 (u+1)
  let D:=C.set 3 (v+1)
  have a : Does (advance 0 s) S (s+1) A:=advanced S 0 s
  have b : Does (advance 1 s) A (s+1) B:=advanced A 1 s
  have c : Does (.inc 2) B 1 C:=Does.inc .. 
  have d : Does (.inc 3) C 1 D:=Does.inc ..
  have e : Does (.dec 4) D 1 (D.set 4 (D.reg 4-1)):=Does.dec ..
  have end_ : D.set 4 (D.reg 4-1)=active (x+s) (y+s) (u+1) (v+1) n out:=by
    ext j
    · fin_cases j <;> simp [D,C,B,A,S,active,Store.set,update]
    · rfl
  have t : s+1+(s+1+(1+(1+1)))=2*s+5:=by omega
  simpa only [bump,end_,t] using Does.seq a (Does.seq b (Does.seq c (Does.seq d e)))

theorem next (x y u v n s cap : ℕ) (out : List RecordSource.Sym) (bounds : ∀i,(active x y u v (n+1) out).reg i≤cap) :
    ∃t,t≤job cap s ∧ Does (inner s) (active x y u v (n+1) out) t
      (active (x+s) (y+s) (u+1) (v+1) n (out++file (pair x y u v))) := by
  have small:=Compare.fee (active x y u v (n+1) out).reg pairRefs cap bounds
  have len : pairRefs.length=6:=rfl
  rw [len] at small
  exact ⟨_,Nat.add_le_add_right small _,Does.seq (transmitted x y u v (n+1) out) (advanced_pair x y u v n s _)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Writer
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Packed.Writer.next
