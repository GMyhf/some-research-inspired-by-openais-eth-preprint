import Paper7.RegionTableMemory

namespace Paper7.RegionHierarchy.Tables
open ReductionCalls

def Slot (U:ℕ) {a:Fin n→ℕ} (m:Memory) (v:Fin n) (x:Interface a v) (bits:List Bool):Prop:=
  ∀j:Fin bits.length,m (address U v x j.val)=bits[j]

def load (U:ℕ) {a:Fin n→ℕ} (W:Fin n→ℕ) (m:Memory) (v:Fin n) (x:Interface a v):List Bool×ℕ:=
  readFrom m (address U v x) 0 (W v)
def save (U:ℕ) {a:Fin n→ℕ} (m:Memory) (v:Fin n) (x:Interface a v) (bits:List Bool):Memory×ℕ:=
  writeFrom m (address U v x) 0 bits

theorem loaded (U:ℕ) {a:Fin n→ℕ} (W:Fin n→ℕ) (m:Memory) (v:Fin n) (x:Interface a v) (bs:List Bool)
    (width:bs.length=W v) (slot:Slot U m v x bs):(load U W m v x).1=bs:=by
  rw [load,read_bits,←width]
  apply List.ext_getElem (by simp);intro i hi hj
  simp only [List.getElem_ofFn,Nat.zero_add];exact slot ⟨i,hj⟩

theorem saved (U:ℕ) {a:Fin n→ℕ} (m:Memory) (v:Fin n) (x:Interface a v) (bs:List Bool)
    (width:bs.length≤U):Slot U (save U m v x bs).1 v x bs:=by
  intro j;have set_:=write_bits m (address U v x) 0 bs (by
    intro i k _ hi _ hk eq;exact (address_bits U v x x i k (by omega) (by omega) eq).2) j
  simpa only [Nat.zero_add] using set_

theorem preserve (U:ℕ) {a:Fin n→ℕ} (m:Memory) (v u:Fin n) (x:Interface a v) (y:Interface a u) (bs val_:List Bool)
    (N:n≤U) (other:v≠u) (old:Slot U m u y val_):Slot U (save U m v x bs).1 u y val_:=by
  intro j;apply Eq.trans _ (old j);apply write_other;intro i _ _ hit
  exact other (address_name U u v y x j.val i N hit).symm

theorem preserve_at (U:ℕ) {a:Fin n→ℕ} (m:Memory) (v:Fin n) (x y:Interface a v) (bs val_:List Bool)
    (W:bs.length≤U) (V:val_.length≤U) (other:x≠y) (old:Slot U m v y val_):Slot U (save U m v x bs).1 v y val_:=by
  intro j;apply Eq.trans _ (old j);apply write_other;intro i _ hi hit
  exact other (address_bits U v y x j.val i (j.isLt.le.trans V) (by omega) hit).1.symm

def wordPrice (U:ℕ) (a W:Fin n→ℕ) (v:Fin n):ℕ:=W v*(2*(1+2*U.size+a v)+1)

theorem load_time (U:ℕ) {a:Fin n→ℕ} (W:Fin n→ℕ) (m:Memory) (v:Fin n) (x:Interface a v):
    (load U W m v x).2=wordPrice U a W v:=read_price _ _ _ _ _ (price_at U v x)
theorem save_time (U:ℕ) {a:Fin n→ℕ} (W:Fin n→ℕ) (m:Memory) (v:Fin n) (x:Interface a v) (bs:List Bool) (len:bs.length=W v):
    (save U m v x bs).2=wordPrice U a W v:=by rw [save,write_price _ _ _ _ _ (price_at U v x),len];rfl

def localRun {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (m:Memory) {v:Fin n}:
    Plan S (Request D a v) (List Bool) (List Bool)→List Bool×ℕ
  | .done _ value=>(value,0)
  | .localStep _ more=>let tail:=localRun U W m more;(tail.1,tail.2+1)
  | .call _ q resume=>let val_:=load U W m q.dst q.bits;let tail:=localRun U W m (resume val_.1);(tail.1,val_.2+1+tail.2)

def localPrice {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) {v:Fin n} (r:Plan S (Request D a v) (List Bool) (List Bool)):ℕ:=
  localWork P.answer r+((queries P.answer r).map (fun q=>wordPrice U a W q.dst+1)).sum

theorem local_result {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (m:Memory) (P:Code D a S) {v:Fin n}
    (r:Plan S (Request D a v) (List Bool) (List Bool))
    (input:∀q:Request D a v,Slot U m q.dst q.bits (P.answer q)) (width:∀u x,(P.evaluate u x).length=W u):
    localRun U W m r=(result P.answer r,localPrice U W P r):=by
  induction r with
  | done=>simp [localRun,result,localPrice,localWork,queries]
  | localStep s more ih=>simp only [localRun,ih,result,localPrice,localWork,queries,Prod.mk.injEq,true_and];omega
  | call s q resume ih=>
    have val_:(load U W m q.dst q.bits).1=P.answer q:=loaded U W m q.dst q.bits (P.answer q) (width ..) (input q)
    simp only [localRun,val_,ih,result,localPrice,localWork,queries,List.map_cons,List.sum_cons,load_time,Prod.mk.injEq,true_and]
    omega

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.local_result
#print axioms Paper7.RegionHierarchy.Tables.saved

