import Paper7.DNNFOriginalPublicRawFilter
import Paper7.DNNFOriginalPublicRawSeeds

/-! The measuring pass emits the actual constant-gate records at its
current address. Each unary operand, displacement and return is charged. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def refs (b : Bool) : List (RefOp 9):=gateRefs 7 7 1 (Flat.mask (fun _ _=>b))
def writeBit (b : Bool) : Stmt RecordSource.Sym 9:=.seq (requests 4 8 (refs b)) (.inc 1)

def capture : Input→Stmt RecordSource.Sym 48
  | .digit=>.seq (.inc (parent 43 (2:Fin 4))) (Stmt.Placement.rename (localBank 4 43) (Scan.measure .digit))
  | .slot=>Stmt.Placement.rename (localBank 4 43) (Scan.measure .slot)
  | .bit b=>Stmt.Placement.rename (localBank 4 43) (Scan.outer (writeBit b))

theorem width_set (m j a v : ℕ) : update (params m j a) 2 v=params m j v:=by funext i;fin_cases i <;> simp [params,update]

theorem write_record (a w base : ℕ) (b : Bool) (out : List RecordSource.Sym) :
    Does (Scan.outer (writeBit b)) (Scan.bank 0 base a w 0 0 0 out) (10*base+17)
      (Scan.bank 0 (base+1) a w 0 0 0 (out++Compare.file [Flat.constantRow base b])):=by
  let S:=Scan.small 0 base a w 0 0 0 out
  let os:=out++Compare.file [Flat.constantRow base b]
  let T:=Scan.small 0 base a w 0 0 0 os
  have wrote : Does (requests 4 8 (refs b)) S (10*base+16) T:=by
    have run:=requested S 4 8 (refs b) (by decide) rfl rfl (by simp [refs,gateRefs])
    have bill : billing S.reg (refs b)=10*base+16:=by change (10*0+5)+(10*0+5+((10*base+5)+0))+1=_;omega
    rw [bill] at run
    exact run
  have inc : Does (.inc 1) T 1 (T.set 1 (base+1)):=Does.inc .. 
  rw [show T.set 1 (base+1)=Scan.small 0 (base+1) a w 0 0 0 os from Scan.set_base ..] at inc
  exact parent_run 33 (Does.seq wrote inc)

theorem digit_step (a : ℕ) :
    Does (capture .digit) (running .tree 0 a (Scan.bank 0 0 a 0 0 0 0 [])) 2 (running .tree 0 (a+1) (Scan.bank 0 0 (a+1) 0 0 0 0 [])):=by
  let S:=Scan.bank 0 0 a 0 0 0 0 []
  let C:=running .tree 0 a S
  let i:=parent 43 (2:Fin 4)
  have h : Does (.inc i) C 1 (C.set i (C.reg i+1)):=Does.inc ..
  have current : C.reg i=a:=at_parent ..
  have move : C.set i (a+1)=running .tree 0 (a+1) S:=by simp only [C,i,running,set_parent,width_set]
  rw [current,move] at h
  let A:=Scan.small 0 0 a 0 0 0 0 []
  have c : Does (.inc 2) A 1 (A.set 2 (a+1)):=Does.inc ..
  rw [show A.set 2 (a+1)=Scan.small 0 0 (a+1) 0 0 0 0 [] from Scan.set_a ..] at c
  exact Does.seq h (local_run _ (parent_run 33 c))

theorem slot_step (a w : ℕ) :
    Does (capture .slot) (running .tree 0 a (Scan.bank 0 0 a w 0 0 0 [])) 1 (running .tree 0 a (Scan.bank 0 0 a (w+1) 0 0 0 [])):=by
  let A:=Scan.small 0 0 a w 0 0 0 []
  have c : Does (.inc 3) A 1 (A.set 3 (w+1)):=Does.inc ..
  rw [show A.set 3 (w+1)=Scan.small 0 0 a (w+1) 0 0 0 [] from Scan.set_w ..] at c
  exact local_run _ (parent_run 33 c)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.write_record
