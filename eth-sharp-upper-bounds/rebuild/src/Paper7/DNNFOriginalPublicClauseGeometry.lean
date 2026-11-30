import Paper7.DNNFOriginalPublicClauseOffsets

/-! The two consecutive pieces of a real geometry scan. Its tree
prefix is silent while counting bags. The remaining punctuation and
literal words print exactly the warmup and sorted local rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call LocalTables ClauseScan

def box (L a w : ℕ):=L+a+w+2^w+1
theorem box_limits (L a w : ℕ) : L≤box L a w ∧ a≤box L a w ∧ w≤box L a w ∧ 2^w≤box L a w:=by
  have bounds (L a w R : ℕ) : L≤L+a+w+R+1 ∧ a≤L+a+w+R+1 ∧ w≤L+a+w+R+1 ∧ R≤L+a+w+R+1:=by omega
  exact bounds L a w (2^w)
def front (a w : ℕ) (s : Shape V):=Scan.file a w (Geometry.tree s)
def back (F : CNF V):=(Scan.tail (F.map List.length)).map Scan.Item.token

theorem head_pass (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=inputLength s F
    let N:=box L a w
    Fold.Bounded generate (allowance N) (bank (treePoint L a w 0 0) []) (front a w s)
      (bank (treePoint L a w (paths s).length (extent a s)) []):=by
  let a:=addressWidth m
  let L:=inputLength s F
  let N:=box L a w
  let start:=bank (treePoint L a w 0 0) []
  have lim : extent a s≤L:=by dsimp [L,a];rw [original_length];omega
  have box_:=box_limits L a w
  have root:=count_tree s L a w 0 0 N [] (by rw [Nat.zero_add];exact lim.trans box_.1) box_.2.1
  simp only [Nat.zero_add] at root
  have cheap : 1+1≤allowance N:=(by omega : 1+1≤7*N+16).trans (room N)
  have d:=Fold.Bounded.repeat_same (Fold.single_pass (f:=generate) (x:=Scan.Item.digit) (Does.skip start) cheap) a
  have h:=Fold.Bounded.repeat_same (Fold.single_pass (f:=generate) (x:=Scan.Item.slot) (Does.skip start) cheap) w
  exact (d.append h).append root

set_option maxHeartbeats 1500000 in
theorem tail_pass (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=inputLength s F
    let N:=box L a w
    let B:=(paths s).length
    Fold.Bounded generate (allowance N) (bank (treePoint L a w B (extent a s)) []) (back F)
      (bank (idle L a w B (2^w) L) (Compare.file (tableRows s F w))):=by
  let a:=addressWidth m
  let L:=inputLength s F
  let N:=box L a w
  let B:=(paths s).length
  let p:=extent a s
  let q:=treePoint L a w B p
  let rs:=outputRows L a w B (2^w) (p+1) (F.map List.length)
  let prefix_:=warmup.rows (originalRegs s F w 0 0)
  have length_ : L=p+1+bodyBytes a (F.map List.length)+1:=original_length s F
  obtain ⟨hl,ha,hw,hr⟩:=box_limits L a w
  change L≤N at hl;change a≤N at ha;change w≤N at hw;change 2^w≤N at hr
  have hb : B≤N:=(bag_bound s a).trans (by change p≤N;omega)
  have live : 2^w≠0:=by positivity
  have start_:=tree_end q [] N rfl rfl hw hr
    (bounded_parameters (pos:=p) (leaf:=0) (Nat.zero_le _) (Nat.zero_le _) hl ha hw hb hr)
  change Fold.Bounded generate (allowance N) _ [.token (.single false)] (bank (idle L a w B (2^w) (p+1)) ([]++Compare.file prefix_)) at start_
  rw [List.nil_append] at start_
  have main:=clause_list (F.map List.length) L a w B (2^w) (p+1) N (Compare.file prefix_) (by omega) hl ha hw hb hr live
  let last:=p+1+bodyBytes a (F.map List.length)
  let sum_:=Compare.file prefix_++Compare.file rs
  have end_:=settled (idle L a w B (2^w) last) sum_ live rfl
  have cheap:=room N
  have final_:=Fold.single_pass end_ (K:=allowance N) (by change 1+(1+3)+1≤_;omega)
  change Fold.Bounded generate (allowance N) _ [.token (.single false)] (bank (idle L a w B (2^w) (last+1)) sum_) at final_
  have pos : last+1=L:=length_.symm
  have out : sum_=Compare.file (tableRows s F w):=by
    change Compare.file prefix_++Compare.file rs=_
    rw [show rs=clauseRows s F w (List.finRange F.length) from original_rows s F w,←Compare.add_file];rfl
  have runs:=(start_.append main).append final_
  rw [pos,out] at runs
  simpa only [back,Scan.tail,List.map_cons,List.map_append,List.map_nil,List.singleton_append,List.cons_append] using runs

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.tail_pass
