import Paper7.DNNFOriginalPublicClauseGeometry

/-! The existing sorter emits all and only the sorted directory on
the original tree prefix. It traverses the clause suffix silently,
which allows both fixed kernels to share one physical output tape. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call LocalTables ClauseScan BagScan

def oldPrice (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=Scan.budget (Scan.cap (inputLength s F) (addressWidth m) w)
def directory (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=
  allRows (inputLength s F) (addressWidth m) w (entries (addressWidth m) 0 (erased s))
def afterBag (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=
  after (inputLength s F) (addressWidth m) w (entries (addressWidth m) 0 (erased s)).length

theorem sorted_head (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=inputLength s F
    Fold.Bounded Scan.generate (oldPrice s F w) (Scan.bank 0 L a w 0 0 0 []) (front a w s)
      (Scan.bank (extent a s) (afterBag s F w) a w 0 0 0 (Compare.file (directory s F w))):=by
  let a:=addressWidth m
  let L:=inputLength s F
  let C:=Scan.cap L a w
  let es:=entries a 0 (erased s)
  let init:=Scan.bank 0 L a w 0 0 0 []
  have parts : extent a s≤L:=by dsimp only [a,L];rw [original_length];omega
  have slim : extent a (erased s)≤L:=extent_erased a s ▸ parts
  have cnt : es.length≤L:=(Scan.bags_fit (erased s) 0 a).trans slim
  have cap (x : ℕ) (hx : x≤L) : after L a w x≤C:=by
    have scale:=Nat.mul_le_mul_right (stepSize a w) hx
    change L+x*stepSize a w≤L+L*stepSize a w+a+w+1;omega
  have ax : a≤C:=by change a≤after L a w L+a+w+1;omega
  have ww : w≤C:=by change w≤after L a w L+a+w+1;omega
  have dirs:=Scan.tree (erased s) 0 L a w L C [] (by rw [Nat.zero_add];exact slim) le_rfl (cap es.length cnt) ax ww
  simp only [Nat.zero_add,List.nil_append,extent_erased,erased_tree] at dirs
  have cheap : 1+1≤Scan.budget C:=by unfold Scan.budget;omega
  have d:=Fold.Bounded.repeat_same (Fold.single_pass (f:=Scan.generate) (x:=Scan.Item.digit) (Does.skip init) cheap) a
  have h:=Fold.Bounded.repeat_same (Fold.single_pass (f:=Scan.generate) (x:=Scan.Item.slot) (Does.skip init) cheap) w
  exact (d.append h).append dirs

theorem sorted_tail (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=inputLength s F
    let C:=afterBag s F w
    let prev:=Compare.file (directory s F w)
    Fold.Bounded Scan.generate (oldPrice s F w) (Scan.bank (extent a s) C a w 0 0 0 prev) (back F)
      (Scan.bank L C a w 0 0 0 prev):=by
  let a:=addressWidth m
  let L:=inputLength s F
  let C:=Scan.cap L a w
  have ax : a≤C:=by change a≤after L a w L+a+w+1;omega
  have exact_ : extent a s+((Scan.tail (F.map List.length)).map (Scan.part a)).sum=L:=by
    have hh : L=extent a s+1+bodyBytes a (F.map List.length)+1:=original_length s F
    simp only [Scan.tail,List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_nil,List.sum_append,Scan.part,sequence_length]
    change extent a s+(1+(bodyBytes a (F.map List.length)+(1+0)))=L
    omega
  have scan:=Scan.plains (Scan.tail (F.map List.length)) (Scan.tail_plain _) (extent a s) (afterBag s F w) a w C (Compare.file (directory s F w)) ax
  rw [exact_] at scan;exact scan

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.sorted_head
