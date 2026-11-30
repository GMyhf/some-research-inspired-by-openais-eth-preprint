import Paper7.NativeDfsChildKernel
import Paper7.NativePhysicalStreamMap

/-! The child stores a parent vertex number for an inherited local
evaluator and the original physical packet number for a newly created
evaluator. The parent layout and packet arguments remain in their
creation frame. No copy of an ancestor's evaluation program is made. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativePhysicalSlots.Packing
open NativeGraphTrial NativeGraphLabels NativeGraphTable NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitEncoding.Code

def reference (fresh:Bool) (width id:ℕ):List Bool:=fresh::field width id
def printRef (fresh:Bool) (b u id:Term k):Plan k:=
  .seq (literal [fresh]) (word b u u id)
theorem printed (fresh:Bool) (b u id:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (bound:id.eval v≤u.eval v):
    text_ (u.eval v) m C (printRef fresh b u id) v=reference fresh (u.eval v) (id.eval v):=by
  change text_ _ m C (literal [fresh]) v++text_ _ m C (word b u u id) v=_
  rw [literal_,word_ b u u id _ v m C grid le_rfl le_rfl bound (bound.trans_lt Nat.lt_two_pow_self)];rfl

def oldPlan (P:Ports k) (b u d g:Term k):Plan k:=
  maskedLoop (numV P) (vertexTest P.up b.up u.up d.up g.up index) (printRef false b.up u.up index)
def packetPlan (P:Ports k) (b u:Term k):Plan k:=
  select_ (numPackets P).test (times index (printRef true b.up.up u.up.up index))
def whole (P:Ports k) (b u d g:Term k):Plan k:=.seq (oldPlan P b u d g) (packetPlan P b u)

def inherited (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64):Fin (V+B)→Bool:=
  fun i=>vertices x y D G i.val
def oldFile (w:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64):List Bool:=
  (slots (inherited x y D G)).flatMap (fun i=>reference false w i.val)
def packetFile (w count:ℕ):List Bool:=(List.range count).flatMap (reference true w)
def directory (w:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64):List Bool:=
  oldFile w x y D G++packetFile w (packets (graphTag x y a))

theorem old_printed (P:Ports k) (b u d g:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64)
    (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C)
    (fits:W a≤u.eval v) (small:V+B≤u.eval v) (di:d.eval v=D.val) (gi:g.eval v=G.val):
    text_ (u.eval v) m C (oldPlan P b u d g) v=oldFile (u.eval v) x y D G:=by
  have n:(numV P).eval v=V+B:=by
    change (P.dims 1).eval v+(P.dims 2).eval v=_;rw [ready.sizes_.2.1,ready.sizes_.2.2.1]
  apply masked_ _ _ _ _ _ _ _ n small
  · intro i
    have active:=vertex_test P.up b.up u.up d.up g.up index (extend v i.val) m C x y (ready.lifted i.val)
      (by rw [index_value];exact i.isLt) D G (by simpa only [Term.lifted] using di)
      (by simpa only [Term.lifted] using gi) (by simpa only [Term.lifted] using grid)
      (by simpa only [Term.lifted] using fits)
    simpa only [index_value,inherited] using active
  · intro i _
    have e:=printed false b.up u.up index (extend v i.val) m C (by simpa only [Term.lifted] using grid)
      (by rw [index_value,Term.lifted];exact i.isLt.le.trans small)
    simpa only [index_value,Term.lifted] using e

theorem packets_printed (P:Ports k) (b u:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (a:ℕ) (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C)
    (fits:packets (graphTag x y a)<u.eval v):
    text_ (u.eval v) m C (packetPlan P b u) v=packetFile (u.eval v) (packets (graphTag x y a)):=by
  let count:=packets (graphTag x y a);let z:=extend v count
  have f:=(counts_ P v m C x y ready).2.2
  apply (selected_ (numPackets P).test _ (u.eval v) m C count v fits (fun i _=>f.2 i)).trans
  rw [repeat_ index _ _ m C z (by rw [index_value];exact fits.le),index_value]
  apply List.flatMap_congr;intro i hi
  have bound:i<count:=List.mem_range.mp hi
  have row:=printed true b.up.up u.up.up index (extend z i) m C
    (by simpa only [z,Term.lifted] using grid) (by simp only [z,Term.lifted,index_value];exact bound.le.trans fits.le)
  simpa only [z,index_value,Term.lifted] using row

theorem emitted (P:Ports k) (b u d g:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64)
    (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C)
    (fits:W a≤u.eval v) (small:V+B≤u.eval v) (ps:packets (graphTag x y a)<u.eval v)
    (di:d.eval v=D.val) (gi:g.eval v=G.val):
    text_ (u.eval v) m C (whole P b u d g) v=directory (u.eval v) x y D G:=
  congrArg₂ List.append (old_printed P b u d g v m C x y D G ready grid fits small di gi)
    (packets_printed P b u v m C x y a ready grid ps)

end Paper7.NativeDfsNetwork.Directory
#print axioms Paper7.NativeDfsNetwork.Directory.emitted
