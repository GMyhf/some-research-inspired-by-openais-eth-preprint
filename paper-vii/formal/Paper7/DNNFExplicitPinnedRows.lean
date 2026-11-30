import Paper7.DNNFExplicitPinnedVisits
import Paper7.DNNFExplicitPinnedBytes

/-! Genuine signed unit rows and positive edge rows are emitted from
individual addressed RAM cells. No sign appears in an edge clause. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open WordSimulation WordSimulation.MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

theorem field_bits (L j z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (small:j.eval v<L.eval v)
    (low:m (z.eval v)=false) (high:m (o.eval v)=true):
    (field L j z o).bits v m=CircuitEncoding.Code.field (BitStream.addressWidth (L.eval v)) (j.eval v):=by
  rw [ReadPlan.bits,field_keys L j z o v small,List.map_map]
  have id_ : (fun (i:ℕ)=>m i) ∘ (fun (b:Bool)=>if b then o.eval v else z.eval v)=id:=by
    funext b;cases b <;>simp [low,high]
  rw [id_,List.map_id]
theorem width_bits (L z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (pos:0<L.eval v)
    (low:m (z.eval v)=false) (high:m (o.eval v)=true):
    (widthField L z o).bits v m=List.replicate (BitStream.addressWidth (L.eval v)) true++[false]:=by
  rw [ReadPlan.bits,width_keys L z o v pos];simp [low,high,List.map_replicate]

def rank (n x y:Term k):=(x.times n).plus y
theorem rank_value (n x y:Term k) (v:Fin k→ℕ):
    (rank n x y).eval v=x.eval v*n.eval v+y.eval v:=by
  change (x.times n).eval v+y.eval v=_;rw [Term.times_value]
theorem rank_lt (N x y:ℕ) (hx:x<N) (hy:y<N):x*N+y<N*N:=by
  have h:=Nat.mul_le_mul_right N (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at h;omega

def emitList (ps:List (Term k)):ReadPlan k:=ps.foldr (fun p s=>ReadPlan.append_ (.cell p) s) .none_
theorem list_bits (ps:List (Term k)) (v:Fin k→ℕ) (m:ℤ→Bool):
    (emitList ps).bits v m=ps.map (fun p=>m (p.eval v)):=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    change (ReadPlan.append_ (.cell p) (emitList ps)).bits v m=_
    rw [append_bits,cell_bit,ih];rfl
def unit (n L z o x y:Term k):ReadPlan k:=
  let j:=rank n x y
  .append_ (emitList [o,z,j]) (field L j z o)
def edge (n L z o x y u t:Term k):ReadPlan k:=
  .append_ (emitList [o,o,z,o]) (.append_ (field L (rank n x y) z o)
    (.append_ (.cell o) (field L (rank n u t) z o)))
theorem unit_bits (n L z o x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (cap:n.eval v*n.eval v≤L.eval v) (hx:x.eval v<n.eval v) (hy:y.eval v<n.eval v)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (unit n L z o x y).bits v m=pinBits (BitStream.addressWidth (L.eval v)) (x.eval v*n.eval v+y.eval v)
      (m (x.eval v*n.eval v+y.eval v:ℕ)):=by
  have fit:(rank n x y).eval v<L.eval v:=(rank_value n x y v) ▸ (rank_lt _ _ _ hx hy).trans_le cap
  rw [unit,append_bits,list_bits,field_bits _ _ _ _ _ _ fit lo hi,rank_value]
  simp only [List.map_cons,List.map_nil,rank_value,hi,lo,pinBits]
theorem edge_bits (n L z o x y u t:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (cap:n.eval v*n.eval v≤L.eval v) (hx:x.eval v<n.eval v) (hy:y.eval v<n.eval v)
    (hu:u.eval v<n.eval v) (ht:t.eval v<n.eval v) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (edge n L z o x y u t).bits v m=pairBits (n.eval v) (BitStream.addressWidth (L.eval v))
      ((x.eval v,y.eval v),(u.eval v,t.eval v)):=by
  have xy:(rank n x y).eval v<L.eval v:=(rank_value n x y v) ▸ (rank_lt _ _ _ hx hy).trans_le cap
  have uv:(rank n u t).eval v<L.eval v:=(rank_value n u t v) ▸ (rank_lt _ _ _ hu ht).trans_le cap
  simp only [edge,append_bits,list_bits,cell_bit,field_bits _ _ _ _ _ _ xy lo hi,field_bits _ _ _ _ _ _ uv lo hi,
    rank_value,List.map_cons,List.map_nil,lo,hi,pairBits,List.cons_append,List.nil_append]

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.unit_bits
#print axioms Paper7.DNNF.Explicit.PinnedFile.edge_bits
