import Paper7.GlobalParityClauseBlocks
import Paper7.GlobalParityReadBlocks
import Paper7.PermissionFixedPhaseBytes

/-! Each output record uses the original variable-width unary arity,
then the actual sign cell and the complete MSB-first pointer field.
The input supplies the two real constant cells and all live signs. -/
namespace Paper7.GlobalParityLiteralFile
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks DNNF.Explicit.PinnedFile
def sign (z o:Term k):Sign k→ReadPlan k
  | .fixed b=>.cell (if b then o else z)
  | .cell t=>.cell t
theorem sign_ (z o:Term k) (s:Sign k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (sign z o s).bits v m=[signValue (fun j:ℕ=>m j) s v]:=by
  cases s with | cell a=>rfl | fixed b=>cases b <;>simp [sign,signValue,cell_bit,lo,hi]
theorem field_ (L x z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (room:x.eval v<L.eval v)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (DNNF.Explicit.PinnedFile.field L x z o).bits v m=CircuitEncoding.Code.field (BitStream.addressWidth (L.eval v)) (x.eval v):=by
  rw [ReadPlan.bits,field_keys _ _ _ _ _ room,List.map_map]
  have eq:((fun j:ℕ=>m j)∘fun b:Bool=>if b then o.eval v else z.eval v)=id:=by
    funext b;cases b <;>simp [lo,hi]
  rw [eq,List.map_id_fun];rfl
def list_ (f:A→ReadPlan k) (l:List A):ReadPlan k:=l.foldr (fun a b=>.append_ (f a) b) .none_
theorem list_val (f:A→ReadPlan k) (l:List A) (v:Fin k→ℕ) (m:ℤ→Bool):
    (list_ f l).bits v m=l.flatMap (fun x=>(f x).bits v m):=by
  induction l with
  | nil=>rfl
  | cons a l h=>change ((f a).append_ (list_ f l)).bits v m=_;rw [append_bits,h];rfl
def literal (L z o:Term k) (x:Lit k):ReadPlan k:=.append_ (sign z o x.2) (DNNF.Explicit.PinnedFile.field L x.1 z o)
def row_ (L z o:Term k) (c:Cl k):ReadPlan k:=.append_ (list_ (fun _=>.cell o) c) (.append_ (.cell z) (list_ (literal L z o) c))
theorem row_val (L z o:Term k) (c:Cl k) (v:Fin k→ℕ) (m:ℤ→Bool) (room:∀x∈c,x.1.eval v<L.eval v)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (row_ L z o c).bits v m=PermissionFixedPhaseBytes.row (BitStream.addressWidth (L.eval v)) (clauseValue (fun j:ℕ=>m j) c v):=by
  rw [row_,append_bits,append_bits,list_val,list_val]
  simp only [cell_bit,lo,hi,singletons,List.map_const',PermissionFixedPhaseBytes.row,clauseValue,List.length_map,List.flatMap_map,List.append_assoc]
  apply congrArg (List.replicate c.length true++·);apply congrArg (false::·)
  apply List.flatMap_congr;intro a ha
  rw [literal,append_bits,sign_ _ _ _ _ _ lo hi,field_ _ _ _ _ _ _ (room a ha) lo hi];rfl
#print axioms row_val
end Paper7.GlobalParityLiteralFile

