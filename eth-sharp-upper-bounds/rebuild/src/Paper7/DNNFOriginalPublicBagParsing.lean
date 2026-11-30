import Paper7.DNNFOriginalPublicBagMeasure
import Paper7.DNNFOriginalPublicBagReturn
import Paper7.WordMultiTapeCounterFoldCost

/-! Token-specific source transitions. A leaf saves its first original
field position, word tokens count all names, including repetitions, and
only a leaf's terminating list marker triggers the sorter. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def open_ : Stmt RecordSource.Sym 9:=.seq (copyAdd 0 5 8) (.seq (advance 5 3) (.seq (.inc 6) (advance 0 2)))
def addWord : Stmt RecordSource.Sym 9:=.seq (line 0 (.word false)) (.inc 4)
def close : Stmt RecordSource.Sym 43:=.cond (parent 33 (6:Fin 9)) (outer (.inc 0)) (.seq invokeBag (outer finish))
def generate : Item→Stmt RecordSource.Sym 43
  | .digit|.slot=>.skip
  | .token (.single false)=>close
  | .token (.pair true)=>outer open_
  | .token (.word false)=>outer addWord
  | .token t=>outer (line 0 t)

theorem opened (pos base a w : ℕ) (out : List RecordSource.Sym) :
    Does (generate (.token (.pair true))) (bank pos base a w 0 0 0 out) (7*pos+10) (bank (pos+2) base a w 0 (pos+3) 1 out):=by
  let S:=small pos base a w 0 0 0 out
  let A:=small pos base a w 0 pos 0 out
  let B:=small pos base a w 0 (pos+3) 0 out
  let C:=small pos base a w 0 (pos+3) 1 out
  have h : Does (copyAdd 0 5 8) S (7*pos+2) A:=by
    have h:=copied S 0 5 8 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (S.set 5 (0+pos)) at h
    simpa only [S,Nat.zero_add,set_x] using h
  have i : Does (advance 5 3) A 4 B:=by
    have h:=advanced A 5 3; change Does _ _ _ (A.set 5 (pos+3)) at h
    simpa only [A,set_x] using h
  have j : Does (.inc 6) B 1 C:=by
    have h : Does (.inc 6) B 1 (B.set 6 1):=Does.inc ..;simpa only [B,set_active] using h
  have k : Does (advance 0 2) C 3 (small (pos+2) base a w 0 (pos+3) 1 out):=by
    have h:=advanced C 0 2;change Does _ _ _ (C.set 0 (pos+2)) at h
    simpa only [C,set_pos] using h
  have run:=parent_run 33 (Does.seq h (Does.seq i (Does.seq j k)))
  exact run

theorem progressed (pos base a w q x active : ℕ) (out : List RecordSource.Sym) (z : Geometry.Token) :
    Does (line 0 z) (small pos base a w q x active out) (fee a z) (small (pos+part a z) base a w q x active out):=by
  let S:=small pos base a w q x active out
  cases z with
  | single b=>
    have h : Does (.inc 0) S 1 (S.set 0 (pos+1)):=Does.inc ..
    simpa only [S,set_pos] using h
  | pair b=>
    have h:=advanced S 0 2;change Does _ _ _ (S.set 0 (pos+2)) at h
    simpa only [S,set_pos] using h
  | word b=>
    let d:=if b then 2 else 1
    have h : Does (copyAdd 2 0 8) S (7*a+2) (S.set 0 (pos+a)):=copied S 2 0 8 (by decide) (by decide) (by decide) rfl
    have j:=advanced (small (pos+a) base a w q x active out) 0 d
    change Does _ _ _ ((small (pos+a) base a w q x active out).set 0 (pos+a+d)) at j
    change Does _ _ _ ((small pos base a w q x active out).set 0 (pos+a)) at h
    rw [set_pos] at h j
    have sum_ : pos+a+d=pos+part a (.word b):=by cases b <;> simp [d,part,Nat.add_assoc]
    rw [sum_] at j
    exact Does.seq h j

theorem name (pos base a w q x : ℕ) (out : List RecordSource.Sym) :
    Does (generate (.token (.word false))) (bank pos base a w q x 1 out) (7*a+5) (bank (pos+(a+1)) base a w (q+1) x 1 out):=by
  let S:=small (pos+(a+1)) base a w q x 1 out
  have h : Does (.inc 4) S 1 (S.set 4 (q+1)):=Does.inc ..
  have step:=progressed pos base a w q x 1 out (.word false)
  change Does _ _ (7*a+2+(1+1)) S at step
  rw [show S.set 4 (q+1)=small (pos+(a+1)) base a w (q+1) x 1 out from by simp only [S,set_q]] at h
  exact parent_run 33 (Does.seq step h)

theorem outside (pos base a w : ℕ) (out : List RecordSource.Sym) :
    Does (generate (.token (.single false))) (bank pos base a w 0 0 0 out) 2 (bank (pos+1) base a w 0 0 0 out):=by
  apply Does.yes (n:=1)
  · exact at_parent .. 
  · exact parent_run 33 (progressed pos base a w 0 0 0 out (.single false))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.opened
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.name
