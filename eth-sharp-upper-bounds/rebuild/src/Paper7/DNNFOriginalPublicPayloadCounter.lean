import Paper7.DNNFOriginalPublicCellPayload
import Paper7.WordMultiTapeCounterOffsets

/-! A finite counter program prints a complete payload kernel and
advances its dynamic source and scratch addresses. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Writer
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt

abbrev Bank:=Store RecordSource.Sym 8
def active (x y best extra b n : ℕ) (out : List RecordSource.Sym) : Bank:=⟨![x,y,best,extra,b,n,0,0],out⟩
def pin : Fin 4→Fin 8:=![2,3,0,1]
def emit := Flat.Relative.emit payload pin 4 6 7
def bump : Stmt RecordSource.Sym 8:=.seq (.inc 0) (.seq (.inc 1) (.seq (advance 4 stride) (.dec 5)))
def digit : Stmt RecordSource.Sym 8:=.seq emit bump
def job (B : ℕ):=3*(payload.gates+2)*(10*B+payload.gates+2+5)+1+(stride+4)
def image (x y best extra b : ℕ):=Flat.Relative.instantiated payload (digitKeys x y best extra 0) b

theorem bumped (x y best extra b n : ℕ) (out : List RecordSource.Sym) :
    Does bump (active x y best extra b (n+1) out) (stride+4) (active (x+1) (y+1) best extra (b+stride) n out) := by
  let S:=active x y best extra b (n+1) out
  let A:=S.set 0 (x+1)
  let B:=A.set 1 (y+1)
  let D:=B.set 4 (b+stride)
  have a : Does (.inc 0) S 1 A:=Does.inc .. 
  have c : Does (.inc 1) A 1 B:=Does.inc ..
  have g : Does (advance 4 stride) B (stride+1) D:=advanced B 4 stride
  have h : Does (.dec 5) D 1 (D.set 5 (D.reg 5-1)):=Does.dec ..
  have last : D.set 5 (D.reg 5-1)=active (x+1) (y+1) best extra (b+stride) n out:=by
    ext j
    · fin_cases j <;> simp [D,B,A,S,active,Store.set,update]
    · rfl
  have total : 1+(1+(stride+1+1))=stride+4:=by omega
  simpa only [bump,last,total] using Does.seq a (Does.seq c (Does.seq g h))

theorem emitted (x y best extra b n B : ℕ) (out : List RecordSource.Sym)
    (limited : ∀i,(active x y best extra b (n+1) out).reg i≤B) :
    ∃t,t≤job B ∧ Does digit (active x y best extra b (n+1) out) t
      (active (x+1) (y+1) best extra (b+stride) n (out++Compare.file (image x y best extra b))) := by
  let S:=active x y best extra b (n+1) out
  let bill:=Stmt.Offset.cost S.reg (Flat.Relative.references payload pin 4)
  have hot (i : Fin 4) : pin i≠6:=by fin_cases i <;> decide
  have cold (i : Fin 4) : pin i≠7:=by fin_cases i <;> decide
  have h:=Flat.Relative.emit_rows payload pin 4 6 7 S (by decide) (by decide) (by decide) hot cold rfl rfl
  have fees:=Flat.Relative.fee_bound payload pin 4 S.reg B limited
  have layout : S.reg ∘ pin=digitKeys x y best extra 0:=by funext j;fin_cases j <;> simp [S,active,pin,digitKeys]
  rw [layout] at h
  have printed : Does emit S bill (active x y best extra b (n+1) (out++Compare.file (image x y best extra b))):=h
  exact ⟨_,Nat.add_le_add_right fees _,Does.seq printed (bumped x y best extra b n _)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Writer
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Writer.emitted
