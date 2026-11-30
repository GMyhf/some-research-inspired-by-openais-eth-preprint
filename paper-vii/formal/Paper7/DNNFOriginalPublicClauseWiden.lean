import Paper7.DNNFOriginalPublicClauseCaptureOld
import Paper7.DNNFOriginalPublicClauseCaptureNew

/-! The raw parser's skip width and the two inner permanent banks
are measured together. A digit header moves the parser-width head
once in addition to the underlying measured work. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call

def widened (g : Raw.Input→Stmt Z k) (x : Raw.Input) : Stmt Z (4+k+1):=
  let inner:=Stmt.Placement.rename (localBank 4 k) (g x)
  match x with | .digit=>.seq (.inc (parent k (2:Fin 4))) inner | .slot|.bit _=>inner
def delta : Raw.Input→ℕ | .digit=>1 | .slot|.bit _=>0

theorem widen_step (g : Raw.Input→Stmt Z k) (x : Raw.Input) (a : ℕ) {s t : Store Z k}
    (work : Does (g x) s n t) :
    Does (widened g x) (Raw.running .tree 0 a s) (delta x+n) (Raw.running .tree 0 (a+delta x) t):=by
  cases x with
  | slot=>simpa only [delta,Nat.zero_add,Nat.add_zero] using local_run (Raw.params Raw.Mode.tree.index 0 a) work
  | bit b=>simpa only [delta,Nat.zero_add,Nat.add_zero] using local_run (Raw.params Raw.Mode.tree.index 0 a) work
  | digit=>
    let S:=Raw.running .tree 0 a s
    let i:=parent k (2:Fin 4)
    have inc : Does (.inc i) S 1 (S.set i (S.reg i+1)):=Does.inc .. 
    have here : S.reg i=a:=at_parent .. 
    have next : S.set i (a+1)=Raw.running .tree 0 (a+1) s:=by simp only [S,i,Raw.running,set_parent,Raw.width_set]
    rw [here,next] at inc
    exact Does.seq inc (local_run _ work)

theorem widen_pass (g : Raw.Input→Stmt Z k) (xs : List Raw.Input) (a : ℕ) {s t : Store Z k}
    (work : Fold.Pass g s xs n t) : Fold.Pass (widened g) (Raw.running .tree 0 a s) xs (n+(xs.map delta).sum)
      (Raw.running .tree 0 (a+(xs.map delta).sum) t):=by
  induction work generalizing a with
  | nil=>simpa using Fold.Pass.nil (code:=widened g) (Raw.running .tree 0 a _)
  | @cons x s u mid xs v t head_ _ ih=>
    have result:=Fold.Pass.cons (widen_step g x a head_) (ih (a+delta x))
    have time : (delta x+u+1)+(v+(xs.map delta).sum)=u+1+v+(delta x+(xs.map delta).sum):=by omega
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc a,time] using result

theorem actual_delta (a w : ℕ) (xs : List Bool) : ((Raw.file a w xs).map delta).sum=a:=by
  have body : ((xs.map Raw.Input.bit).map delta).sum=0:=by induction xs with | nil=>rfl | cons b xs ih=>simpa only [List.map_cons,List.sum_cons,delta,Nat.zero_add] using ih
  simp only [Raw.file,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate_nat,delta,Nat.mul_one,Nat.mul_zero,body,Nat.add_zero]

def jointMeasure:=Fold.Product.combine oldMeasure measure
def capture:=widened jointMeasure
def K:=43+bankSize+1
def preparedBank (a w : ℕ) (xs : List Bool):=Fold.Product.bank (Scan.bank 0 xs.length a w 0 0 0 []) (bank (treePoint xs.length a w 0 0) [])
  (Compare.file (Raw.seeds 0 xs))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem raw_measure (a w : ℕ) (xs : List Bool) :
    ∃u,u≤2*a+2*w+xs.length*(10*xs.length+18)+4*(a+w+xs.length)+a ∧
      Fold.Pass capture (Fold.Replay.zero RecordSource.Sym (4+K+1)) (Raw.file a w xs) u (Raw.running .tree 0 a (preparedBank a w xs)):=by
  obtain ⟨u,hu,left_⟩:=old_capture a w xs
  have right_:=capture_local a w xs
  obtain ⟨v,hv,both⟩:=Fold.Product.quiet_right left_ right_ rfl
  have run_:=widen_pass jointMeasure (Raw.file a w xs) 0 both
  rw [actual_delta,Nat.zero_add] at run_
  have inner : Fold.Product.bank (Fold.Replay.zero RecordSource.Sym 43) (Fold.Replay.zero RecordSource.Sym bankSize) []=Fold.Replay.zero RecordSource.Sym K:=
    all_zero 43 bankSize []
  have out : Raw.running .tree 0 0 (Fold.Replay.zero RecordSource.Sym K)=Fold.Replay.zero RecordSource.Sym (4+K+1):=by
    have e : Raw.params Raw.Mode.tree.index 0 0=fun _=>0:=by funext i;fin_cases i <;> rfl
    unfold Raw.running;rw [e];exact all_zero 4 K []
  change Fold.Pass capture (Raw.running .tree 0 0 (Fold.Product.bank (Fold.Replay.zero RecordSource.Sym 43) (Fold.Replay.zero RecordSource.Sym bankSize) [])) _ _ _ at run_
  rw [inner,out] at run_
  exact ⟨_,by omega,run_⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.raw_measure
