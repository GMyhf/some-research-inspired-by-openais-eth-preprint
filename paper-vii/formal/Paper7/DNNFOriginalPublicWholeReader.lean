import Paper7.DNNFOriginalPublicHeaderPass

/-! The first binary traversal preserves every original source bit on
the generated record stream and measures the tree grammar in another
bank. The next traversal uses a fresh header cursor and the same
original parser heads. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Fold
open BitStream SourceTape SourceTape.BagSource LocalScanner ClauseScan

abbrev sourceCount:=7+registerCount+1
abbrev stateCount:=48+sourceCount+1
abbrev fullCount:=7+stateCount+1

def seedCode (b : Bool):=Raw.capture (.bit b)
def seedDone (xs : List Bool):=Raw.running .tree 0 0 (Scan.bank 0 xs.length 0 0 0 0 0 (Compare.file (Raw.seeds 0 xs)))
def liftCode (h : ℕ) (f : X→Stmt Z k) (x : X):Stmt Z (h+k+1):=Stmt.Placement.rename (localBank h k) (f x)
def idle (f : X→Stmt Z k) (x : X):=FinalCall.silence (f x)
def firstCode:=liftCode 7 (Product.combine seedCode (idle (scan capture)))
def secondCore:=liftCode 48 (liftCode 7 (idle rawPass))
def secondCode:=scan secondCore

theorem tagged_pass {f : X→Stmt Z k} {mark : Y→X} (xs : List Y) (ran:Pass f s (xs.map mark) u t):Pass (fun b=>f (mark b)) s xs u t:=by
  induction xs generalizing s u with
  | nil=>cases ran;exact .nil _
  | cons b bs ih=>cases ran with | cons step tail=>exact .cons step (ih tail)

theorem lift_pass {f : X→Stmt Z k} (a : Fin h→ℕ) (ran:Pass f s xs u t):Pass (liftCode h f) (pack a s) xs u (pack a t):=by
  induction ran with | nil=>exact .nil _ | cons step _ ih=>exact .cons (local_run a step) ih

theorem idle_pass {f : X→Stmt Z k} (ran:Pass f s xs u t) (os : List Z):
    Pass (idle f) (⟨s.reg,os⟩:Store Z k) xs u ⟨t.reg,os⟩:=by
  induction ran with | nil=>exact .nil _ | cons step _ ih=>exact .cons (FinalCall.quiet step os) ih

theorem seed_pass (xs : List Bool):∃u,u≤xs.length*(10*xs.length+18) ∧ Pass seedCode (Replay.zero _ 48) xs u (seedDone xs):=by
  obtain ⟨u,hu,work⟩:=Raw.capture_all 0 0 xs
  simp only [Raw.file,List.replicate_zero,List.nil_append,Nat.mul_zero,Nat.zero_add] at hu work
  exact ⟨u,hu,tagged_pass (f:=Raw.capture) (mark:=Raw.Input.bit) xs work⟩

theorem start_regs:regs 0 0 0 0 0 0=fun _=>0:=by funext i;fin_cases i <;> rfl

set_option maxRecDepth 8192 in
def middle (a av w : ℕ) (bs ys : List Bool):Store RecordSource.Sym fullCount:=
  let parsed:= st 1 1 1 a av 0 (Raw.running .tree 0 a (preparedBank a w ys))
  pack (regs 0 0 0 0 0 0) (Product.bank (seedDone bs) parsed (Compare.file (Raw.seeds 0 bs)))

def firstPrice (L a av w B : ℕ):=firstCost L a w+30*a+4*av+3*w+4*L+40+B*(10*B+18)

set_option maxRecDepth 8192 in
theorem first_pass (m n w : ℕ) (b : Bool) (ys : List Bool):
    let a:=addressWidth (m+n);let av:=addressWidth m;let bs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys
    ∃u,u≤firstPrice ys.length a av w bs.length ∧ Pass firstCode (Replay.zero _ fullCount) bs u (middle a av w bs ys):=by
  let a:=addressWidth (m+n)
  let av:=addressWidth m
  let bs:=ProjectionHeader.put ⟨m,n,w,b⟩ ys
  obtain ⟨u,uc,r⟩:=raw_measure a w ys
  obtain ⟨q,qc,parser⟩:=canonical capture m n w b ys r
  obtain ⟨v,vc,seed⟩:=seed_pass bs
  have quiet:=idle_pass parser ([]:List RecordSource.Sym)
  obtain ⟨j,jc,both⟩:=Product.quiet_right seed quiet rfl
  have run_:=lift_pass (regs 0 0 0 0 0 0) both
  have inner:(st 0 0 0 0 0 0 (Replay.zero RecordSource.Sym registerCount))=Replay.zero _ sourceCount:=by
    unfold st;rw [start_regs];exact all_zero ..
  have begin_ : Product.bank (Replay.zero RecordSource.Sym 48) (⟨(Replay.zero RecordSource.Sym sourceCount).reg,[]⟩:Store _ _) []=Replay.zero _ stateCount:=all_zero ..
  change Pass firstCode (pack (regs 0 0 0 0 0 0) (Product.bank (Replay.zero RecordSource.Sym 48) (⟨(st 0 0 0 0 0 0 (Replay.zero RecordSource.Sym registerCount)).reg,[]⟩:Store _ _) [])) bs j (middle a av w bs ys) at run_
  rw [inner,begin_,start_regs,show pack (fun _ : Fin 7=>0) (Replay.zero RecordSource.Sym stateCount)=Replay.zero _ fullCount from all_zero ..] at run_
  change u≤firstCost ys.length a w at uc
  change q≤u+30*a+4*av+3*w+4*ys.length+40 at qc
  change v≤bs.length*(10*bs.length+18) at vc
  exact ⟨j,by change j≤firstPrice ys.length a av w bs.length;unfold firstPrice;omega,run_⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.HeaderReader.first_pass
