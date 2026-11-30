import Paper7.GlobalParityPaddedRows

/-! A dense row contains the permanent negative permission followed by all
original positive copies for this arc. The chosen copy is zero. Entries on
the diagonal occupy physical padding positions without naming a host arc. -/
namespace Paper7.GlobalParityPermissionBits
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open DNNF.Explicit.PinnedFile GlobalParityPaddedRows
def block (K:Term k) (val_:ReadPlan k) (o:Term k):ReadPlan k:=
  .append_ (.cell o) (.append_ val_ (.each_ (K.minus (.constant 1)) (.cell o.up)))
def segment (K:ℕ) (b:Bool):List Bool:=true::b::List.replicate (K-1) true
theorem printed (K:Term k) (p:ReadPlan k) (o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (hi:m (o.eval v)=true) (b:Bool)
    (read:p.bits v m=[b]):(block K p o).bits v m=segment (K.eval v) b:=by
  simp only [block,append_bits,cell_bit,hi,read,each_bits,Term.lifted]
  change [true]++([b]++(List.range (K.eval v-1)).flatMap (fun _=>[true]))=_
  rw [singletons,List.map_const',List.length_range];rfl
def grid_ (d P K z o:Term k):ReadPlan k:=grid P (block K.up.up
  (row d.up.up P.up.up index.up index z.up.up o.up.up) o.up.up)
def word (P K:ℕ) (G:ℕ→ℕ→Bool):=(List.range P).flatMap (fun i=>(List.range P).flatMap (fun j=>segment K (G i j)))
theorem source (d P K z o:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (k_:ℕ) (cap:P.eval v=d.eval v+k_)
    (lo:m (z.eval v)=false) (hi:m (o.eval v)=true):
    (grid_ d P K z o).bits v m=word (P.eval v) (K.eval v) (GlobalParityPaddingGraph.bit (d.eval v) k_ (fun x y=>m (x*d.eval v+y:ℕ))):=by
  apply grid_bits;intro i _ j _
  let u:=extend (extend v i) j
  let p:=row d.up.up P.up.up index.up index z.up.up o.up.up
  have r:=read_ d.up.up P.up.up index.up index z.up.up o.up.up u m k_
    (by simpa only [u,Term.lifted] using cap) (by simpa only [u,Term.lifted] using lo) (by simpa only [u,Term.lifted] using hi)
  have h:=printed K.up.up p o.up.up u m (by simpa only [u,Term.lifted] using hi) _ r
  simpa only [p,u,Term.lifted,index_value] using h
theorem map_ {P K:ℕ} {G H:ℕ→ℕ→Bool} (same:∀i<P,∀j<P,G i j=H i j):word P K G=word P K H:=by
  unfold word;apply List.flatMap_congr;intro i hi;apply List.flatMap_congr;intro j hj
  rw [same _ (List.mem_range.mp hi) _ (List.mem_range.mp hj)]
#print axioms source
end Paper7.GlobalParityPermissionBits
