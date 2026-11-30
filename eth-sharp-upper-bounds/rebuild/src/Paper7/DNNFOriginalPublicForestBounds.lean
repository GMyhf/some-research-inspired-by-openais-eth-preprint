import Paper7.DNNFOriginalPublicBagGrammarPass

/-! Total row count and the largest possible address for the complete
forest of output banks are polynomial in the original length and widths. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan OrdinarySource
open DefinitionalCNF

def factor (a w : ℕ):=1+2*a+w*(21*a+15)

theorem full_count (slot a w : ℕ) (es : List Entry) : (allRows slot a w es).length=(es.map Entry.count).sum*factor a w:=by
  induction es generalizing slot with
  | nil=>simp [allRows]
  | cons e es ih=>simp only [allRows,List.length_append,localRows,BagScan.count,ih,List.map_cons,List.sum_cons,Nat.add_mul,factor]

theorem sum_names (s : Shape V) (pos a : ℕ) : ((entries a pos s).map Entry.count).sum≤extent a s:=by
  induction s generalizing pos with
  | bag b=>
    have h:=Nat.mul_le_mul_left b.length (show 1≤a+1 from by omega)
    simp only [Nat.mul_one] at h
    simp only [entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,extent];omega
  | attach l r lh rh=>
    simp only [entries,List.map_append,List.sum_append,extent]
    have left:=lh (pos+2)
    have right:=rh (pos+2+extent a l)
    omega

theorem token_bound (ts : List Geometry.Token) (a : ℕ) : ts.length≤(ts.map (part a)).sum:=by
  induction ts with
  | nil=>rfl
  | cons z zs ih=>
    have h : 0<part a z:=by cases z with | single|pair=>simp [part] | word b=>cases b <;> simp [part]
    simp only [List.length_cons,List.map_cons,List.sum_cons];omega

theorem measure_fee (ts : List Geometry.Token) (a : ℕ) : (ts.map (fun z=>fee a z+1)).sum≤ts.length*(7*a+6):=by
  induction ts with
  | nil=>simp
  | cons z zs ih=>
    have h : fee a z+1≤7*a+6:=by cases z with | single|pair=>dsimp [fee];omega | word b=>cases b <;> dsimp [fee] <;> omega
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul zs.length];omega

theorem byte_limit (a w : ℕ) (ts : List Geometry.Token) :
    (file a w ts).length≤a+w+(ts.map (part a)).sum:=by
  simp only [file,List.length_append,List.length_replicate,List.length_map]
  exact Nat.add_le_add_left (token_bound ts a) _

def actualTime (L a w : ℕ):=
  2*a+2*w+L*(7*a+6)+(a+w+L)+(a+w+L)*budget (cap L a w)+8*(L*factor a w*(6*cap L a w+3))+19

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Scan.sum_names
