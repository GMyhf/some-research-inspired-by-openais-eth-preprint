import Paper7.DNNFExplicitPinnedRows
import Paper7.DNNFExplicitCompactPrinters

/-! Lay out every canonical unit clause and every original four-map
edge clause. The public row count is obtained by executing the same
filtered traversal, and the shared address width follows from it. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open WordSimulation WordSimulation.MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def unitRows (n L z o:Term k):ReadPlan k:=
  grid n (unit n.up.up L.up.up z.up.up o.up.up index.up index)
def edgeRows (n L z o:Term k):ReadPlan k:=
  grid n (visits n.up.up index.up index (edge n.up.up L.up.up z.up.up o.up.up))

theorem unit_grid (n L z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (cap:n.eval v*n.eval v≤L.eval v) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (unitRows n L z o).bits v m=eachPoint (n.eval v) (fun x y=>pinBits (BitStream.addressWidth (L.eval v))
      (x*n.eval v+y) (m (x*n.eval v+y:ℕ))):=by
  apply grid_bits
  intro x hx y hy
  let u:=extend (extend v x) y
  have kernel:=unit_bits n.up.up L.up.up z.up.up o.up.up index.up index u m
    (by simpa only [u,Term.lifted] using cap) (by simpa only [u,Term.lifted,index_value] using hx)
    (by simpa only [u,Term.lifted,index_value] using hy) (by simpa only [u,Term.lifted] using lo)
    (by simpa only [u,Term.lifted] using hi)
  simpa only [u,Term.lifted,index_value] using kernel

theorem edge_grid (n L z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (cap:n.eval v*n.eval v≤L.eval v) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (edgeRows n L z o).bits v m=(Printed.entries (n.eval v)).flatMap (pairBits (n.eval v) (BitStream.addressWidth (L.eval v))):=by
  let f:=pairBits (n.eval v) (BitStream.addressWidth (L.eval v))
  change _=((List.range (n.eval v)).flatMap (fun x=>(List.range (n.eval v)).flatMap (Printed.atPoint (n.eval v) x))).flatMap f
  simp only [List.flatMap_assoc];apply grid_bits
  intro x hx y hy
  let u:=extend (extend v x) y
  let w:=edge n.up.up L.up.up z.up.up o.up.up
  have exact_:=visit_bits n.up.up index.up index w u m
    (by simpa only [u,index_value,Term.lifted] using hx) (by simpa only [u,index_value,Term.lifted] using hy) f
  simp only [u,index_value,Term.lifted] at exact_
  apply exact_
  intro a b c d ha hb hc hd
  have got:=edge_bits n.up.up L.up.up z.up.up o.up.up a b c d u m
    (by simpa only [u,Term.lifted] using cap) (by simpa only [u,Term.lifted] using ha)
    (by simpa only [u,Term.lifted] using hb) (by simpa only [u,Term.lifted] using hc)
    (by simpa only [u,Term.lifted] using hd) (by simpa only [u,Term.lifted] using lo)
    (by simpa only [u,Term.lifted] using hi)
  simpa only [u,Term.lifted,w,f] using got

def combineRows (n E z o:Term k):ReadPlan k:=
  let size:=n.times n
  let count:=size.plus E
  let L:=(size.plus count).plus (.constant 1)
  .append_ (widthField L z o) (.append_ (field L size z o) (.append_ (field L count z o)
    (.append_ (unitRows n L z o) (edgeRows n L z o))))

def layout (n z o:Term k):ReadPlan k:=
  .measured (CompactFile.traverse CompactFile.one n) (combineRows n.up index z.up o.up)
theorem layout_bits (n z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) {N:ℕ} [NeZero N]
    (nv:n.eval v=N) (lo:m (z.eval v)=false) (hi:m (o.eval v)=true) (spin:Fin (N*N)→Bool)
    (input:∀x<N,∀y<N,m (x*N+y:ℕ)=spin (name N (Printed.vertex N (x,y)))):
    (layout n z o).bits v m=file N spin:=by
  let E:=(Printed.entries N).length
  let u:=extend v E
  let size:=n.up.times n.up
  let count:=size.plus index
  let L:=(size.plus count).plus (.constant 1)
  have sn:size.eval u=N*N:=by rw [Term.times_value];simp only [u,Term.lifted,nv]
  have cn:count.eval u=bound N:=by change size.eval u+index.eval u=_;rw [sn,index_value];rfl
  have ln:L.eval u=total N:=by change size.eval u+count.eval u+1=_;rw [sn,cn];rfl
  have room1:size.eval u<L.eval u:=by rw [ln,sn];unfold total;omega
  have room2:count.eval u<L.eval u:=by rw [ln,cn];unfold total;omega
  have space:n.up.eval u*n.up.eval u≤L.eval u:=by simpa only [u,Term.lifted,nv,sn] using room1.le
  have l:m (z.up.eval u)=false:=by simpa only [u,Term.lifted] using lo
  have h:m (o.up.eval u)=true:=by simpa only [u,Term.lifted] using hi
  have cmp:((CompactFile.traverse CompactFile.one n).text v).length=E:=by rw [CompactFile.count_value,nv]
  change (combineRows n.up index z.up o.up).bits (extend v _) m=_
  rw [cmp,content]
  change (ReadPlan.append_ (widthField L z.up o.up) (.append_ (field L size z.up o.up) (.append_ (field L count z.up o.up)
    (.append_ (unitRows n.up L z.up o.up) (edgeRows n.up L z.up o.up))))).bits u m=_
  have pos:0<L.eval u:=Nat.zero_lt_of_lt room1
  have mod_:n.up.eval u=N:=by rw [Term.lifted,nv]
  have units:=unit_grid n.up L z.up o.up u m space l h
  rw [mod_,ln] at units
  have pins_:eachPoint N (fun x y=>pinBits (digits N) (x*N+y) (m (x*N+y:ℕ)))=
      eachPoint N (fun x y=>pinBits (digits N) (x*N+y) (spin (name N (Printed.vertex N (x,y))))) :=by
    unfold eachPoint;apply List.flatMap_congr;intro x hx;apply List.flatMap_congr;intro y hy
    exact congrArg (pinBits (digits N) (x*N+y)) (input x (List.mem_range.mp hx) y (List.mem_range.mp hy))
  have edges:=edge_grid n.up L z.up o.up u m space l h
  rw [mod_,ln] at edges
  rw [append_bits,append_bits,append_bits,append_bits,width_bits L z.up o.up u m pos l h,
    field_bits L size z.up o.up u m room1 l h,field_bits L count z.up o.up u m room2 l h,units,edges,
    sn,cn,ln,show BitStream.addressWidth (total N)=digits N from rfl,pins_]

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.layout_bits
