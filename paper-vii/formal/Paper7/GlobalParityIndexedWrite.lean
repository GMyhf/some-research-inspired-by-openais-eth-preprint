import Paper7.GlobalParityLiteralFile

/-! A complete template prints the genuine self-describing indexed CNF
file, with no declared header supplied by a witness. The positions of
all permission signs are read from the original physical memory. -/
namespace Paper7.GlobalParityIndexedWrite
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks DNNF.Explicit.PinnedFile GlobalParityLiteralFile
open DefinitionalCNF
def rowFee {k:ℕ} (_:Cl k):Printer Unit k:=letter ()
theorem count_ (m:ℕ→Bool) (p:Blocks Cl k) (v:Fin k→ℕ):
    ((p.emit rowFee).text v).length=(p.denote (clauseValue m) v).length:=by
  rw [mass (clauseValue m) rowFee (fun _=>1) (fun _ _=>rfl)];simp [charge]
def body (L z o:Term k) (p:Blocks Cl k):ReadPlan k:=GlobalParityReadBlocks.draw
  (fun f c=>row_ (L.rename f) (z.rename f) (o.rename f) c) p id
theorem body_ (L z o:Term k) (p:Blocks Cl k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true)
    (small:∀c∈p.denote (clauseValue (fun i:ℕ=>m i)) v,∀x∈c,x.1<L.eval v):
    (body L z o p).bits v m=PermissionFixedPhaseBytes.rows_ (BitStream.addressWidth (L.eval v)) (p.denote (clauseValue (fun i:ℕ=>m i)) v):=by
  apply GlobalParityReadBlocks.correct (clauseValue (fun i:ℕ=>m i)) m _ (PermissionFixedPhaseBytes.row (BitStream.addressWidth (L.eval v)))
    (fun c=>∀x∈c,x.1<L.eval v) p id v v rfl small
  intro e i c w env room
  have bound:∀x∈c,x.1.eval w<(L.rename i).eval w:=by
    intro x hx;rw [Term.renamed,env];exact room _ (List.mem_map_of_mem hx)
  have emit:=row_val (L.rename i) (z.rename i) (o.rename i) c w m bound
    (by simpa only [Term.renamed,env] using lo) (by simpa only [Term.renamed,env] using hi)
  simpa only [Term.renamed,env] using emit
def header (N M L z o:Term k):ReadPlan k:=.append_ (widthField L z o) (.append_ (DNNF.Explicit.PinnedFile.field L N z o)
  (DNNF.Explicit.PinnedFile.field L M z o))
def file (N z o:Term k) (p:Blocks Cl k):ReadPlan k:=.measured (p.emit rowFee)
  (let M:=idx k;let L:=(N.up.plus M).plus (.constant 1)
   .append_ (header N.up M L z.up o.up) (body L z.up o.up (GlobalParityScopedBlocks.forward moveC p Fin.castSucc)))
theorem header_ (N M L z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (cap:L.eval v=N.eval v+M.eval v+1) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (header N M L z o).bits v m=(List.replicate (BitStream.addressWidth (L.eval v)) true++[false])++
      (CircuitEncoding.Code.field (BitStream.addressWidth (L.eval v)) (N.eval v)++
       CircuitEncoding.Code.field (BitStream.addressWidth (L.eval v)) (M.eval v)):=by
  rw [header,append_bits,append_bits,field_ _ _ _ _ _ _ (by omega) lo hi,field_ _ _ _ _ _ _ (by omega) lo hi]
  apply congrArg (·++_);rw [ReadPlan.bits,width_keys _ _ _ _ (by omega)];simp [hi,lo]
theorem original (N z o:Term k) (p:Blocks Cl k) (v:Fin k→ℕ) (m:ℤ→Bool) (F:CNF (Fin n))
    (size:N.eval v=n) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true)
    (same:p.denote (clauseValue (fun j:ℕ=>m j)) v=PermissionFixedPhaseBytes.number F):
    (file N z o p).bits v m=PermissionIndexedFile.write F:=by
  let a:=fun j:ℕ=>m j
  have len:((p.emit rowFee).text v).length=F.length:=by rw [count_ a,same];simp [PermissionFixedPhaseBytes.number,rename]
  let w:=extend v F.length;let M:=idx k;let L:=(N.up.plus M).plus (.constant 1)
  have mass:L.eval w=n+F.length+1:=by change N.up.eval w+M.eval w+1=_;rw [Term.lifted,size,idx_val]
  let P:=GlobalParityScopedBlocks.forward moveC p Fin.castSucc
  have data:P.denote (clauseValue a) w=PermissionFixedPhaseBytes.number F:=by
    rw [GlobalParityScopedBlocks.exactMove (clauseValue a) moveC (movedC a)]
    have eq:w∘Fin.castSucc=v:=GlobalParityLocatedBlocks.drop_ id v _;rw [eq];exact same
  have bounded:∀c∈P.denote (clauseValue a) w,∀x∈c,x.1<L.eval w:=by
    rw [data];intro c hc x hx
    obtain ⟨r,_,rfl⟩:=List.mem_map.mp hc
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
    change y.1.val<L.eval w;rw [mass];have:=y.1.isLt;omega
  change ((header N.up M L z.up o.up).append_ (body L z.up o.up P)).bits (extend v ((p.emit rowFee).text v).length) m=_
  rw [len,append_bits];change (header _ _ _ _ _).bits w m++(body _ _ _ _).bits w m=_
  have hlo:m (z.up.eval w)=false:=by rw [Term.lifted];exact lo
  have hhi:m (o.up.eval w)=true:=by rw [Term.lifted];exact hi
  rw [header_ _ _ _ _ _ _ _ rfl hlo hhi,body_ _ _ _ _ _ _ hlo hhi bounded,data,←PermissionFixedPhaseBytes.numeric_,mass,Term.lifted,size,idx_val]
  simp only [PermissionIndexedFile.write,List.append_assoc];rfl
#print axioms original
end Paper7.GlobalParityIndexedWrite

