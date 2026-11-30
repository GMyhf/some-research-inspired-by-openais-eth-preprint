import Paper7.DNNFOriginalPublicRawTrace
import Paper7.DNNFOriginalPublicRawMeasure

/-! Size, head travel and emitted row bounds are expressed solely in
the original source length and the two declared widths. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call BagScan
open OrdinarySource DefinitionalCNF BitStream OrdinaryFile.Writer

theorem size_tags {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) :
    ((Geometry.grammar (erased s) (F.map List.length)).map (Scan.part (addressWidth m))).sum=((sourceCodec (address m)).bits (s,F)).length:=by
  rw [Scan.source_length,←actual_file];simp [view]

theorem all_fee {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=((sourceCodec (address m)).bits (s,F)).length
    let es:=entries a 0 (erased s)
    (Interpreter.lines (allRows L a w es)).length≤L*Scan.factor a w*(6*Scan.cap L a w+3):=by
  let a:=addressWidth m
  let src:=(sourceCodec (address m)).bits (s,F)
  let es:=entries a 0 (erased s)
  let ts:=Geometry.grammar (erased s) (F.map List.length)
  let L:=src.length
  have lim : extent a (erased s)≤L:=by
    have kinds : extent a (erased s)+((Scan.tail (F.map List.length)).map (Scan.part a)).sum=(ts.map (Scan.part a)).sum:=by simp [ts,Geometry.grammar,Scan.tail,Scan.tree_fee]
    rw [show (ts.map (Scan.part a)).sum=L from size_tags s F] at kinds
    omega
  have max_ : after L a w es.length≤Scan.cap L a w:=by
    have h:=Nat.mul_le_mul_right (stepSize a w) ((Scan.bags_fit (erased s) 0 a).trans lim)
    dsimp only [Scan.cap,after,es] at *;omega
  have fields (e : Entry) (h : e∈es) : location e.first a e.count≤L:=by
    obtain ⟨p,b,_,eq,points⟩:=located_entries s F e h
    rw [eq] at points ⊢
    exact points.1
  have bound:=Flat.line_fee (allRows L a w es) (Scan.cap L a w) (Flat.extend_inside max_ (all_bounds L L a w le_rfl es fields))
  rw [Scan.full_count] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Scan.sum_names (erased s) 0 a).trans lim)))

def overhead (L a w : ℕ):=3*a+2*w+L*(10*L+18)+L*(7*a+30)+8*(L*(6*L+3))
def time (L a w : ℕ):=Scan.actualTime L a w+overhead L a w

theorem closed_time (L a w : ℕ) : time L a w≤10^20*(L+a+w+1)^16:=by
  let N:=L+a+w
  have l : L≤N:=by dsimp [N];omega
  have d : a≤N:=by dsimp [N];omega
  have s : w≤N:=by dsimp [N];omega
  have upper : overhead L a w≤overhead N N N:=by unfold overhead;gcongr
  have spare : overhead N N N≤(10^20-10^19)*(N+1)^16:=by unfold overhead;ring_nf;omega
  have prior:=Scan.closed_price L a w
  change Scan.actualTime L a w≤10^19*(N+1)^16 at prior
  change Scan.actualTime L a w+overhead L a w≤10^20*(N+1)^16
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.all_fee
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.closed_time
