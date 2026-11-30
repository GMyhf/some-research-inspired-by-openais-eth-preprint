import Paper7.NativeGraphOriginalSource
import Paper7.NativeGraphScoreSweep

/-! For every input edge and every original vertex, test the compact
endpoint pointer and actually write its incidence bit. All-zero
cells are written as well. -/
namespace Paper7.NativeGraphTrial
open NativePhysicalSlots.File NativeGraphCounter NativeBinary NativePhysicalSlots
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public Interpreter Flat
open PermissionBareRecordRelation PermissionBarePhysicalField
variable {E V B:ℕ}

def endpointBit (powers lim src vw cw V e q:Term k):Rel k:=
  let left:=Rel.pure_ (less q V)
  .or (.and left (readsID false powers lim src vw cw e q))
      (.and (.not left) (readsID true powers lim src vw cw e (q.minus V)))

theorem cell_bit (r:Bool) (powers lim src vw cw vl e q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (i:Fin E) (g:ℕ)
    (grid:Powers m (powers.eval v) (lim.eval v) cap) (widths:vw.eval v=V.size ∧ cw.eval v=B.size)
    (size:vl.eval v=V) (edge:e.eval v=i.val) (name:q.eval v=keyNat r V g) (range:g<(if r then B else V))
    (budget:max (max V B) (max V.size B.size)≤lim.eval v) (space:src.eval v+(rawEdges x y Y X).length≤cap)
    (source:view m (src.eval v) (rawEdges x y Y X).length=rawEdges x y Y X):
    (endpointBit powers lim src vw cw vl e q).holds v m cap ↔ g=(if r then ids y else ids x) i.val:=by
  simp only [endpointBit,Rel.holds,less_]
  cases r with
  | false=>
    change g<V at range;change q.eval v=g at name
    have yes:q.eval v<vl.eval v:=name ▸ size ▸ range
    simp only [yes,true_and,not_true_eq_false,false_and,or_false]
    exact (bare_id false _ _ _ _ _ _ _ v m cap x y Y X i grid widths edge (name ▸ range) budget space source).trans (by rw [name])
  | true=>
    change g<B at range;change q.eval v=V+g at name
    have no:¬q.eval v<vl.eval v:=by rw [name,size];omega
    simp only [no,false_and,not_false_eq_true,true_and,false_or]
    have shifted:(q.minus vl).eval v=g:=by change q.eval v-vl.eval v=g;rw [name,size];omega
    exact (bare_id true _ _ _ _ _ _ _ v m cap x y Y X i grid widths edge (shifted ▸ range) budget space source).trans
      (by rw [shifted];rfl)

def incBase (b V B e:Term k):Term k:=b.plus ((V.plus B).times e)
theorem inc_value (b V B e:Term k) (v:Fin k→ℕ):(incBase b V B e).eval v=b.eval v+(V.eval v+B.eval v)*e.eval v:=by
  simp only [incBase,Term.plus,Term.eval,Bin.eval,Term.times_value]

def row (powers lim src vw cw V B start e:Term k):Family k:=
  fill (V.plus B) (incBase start V B e) start (endpointBit powers.up lim.up src.up vw.up cw.up V.up e.up index)
def scan (powers lim src vw cw V B E start:Term k):Family k:=
  .each E (row powers.up lim.up src.up vw.up cw.up V.up B.up start.up index)
theorem key_fits (r:Bool) (g:ℕ) (bound:g<(if r then B else V)):keyNat r V g<V+B:=by cases r <;>simp only [keyNat,Bool.false_eq_true,if_false,if_true] at * <;>omega

theorem scanned (powers lim src vw cw vl vr es start:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (Y X:Fin E→Bool) (grid:Powers m (powers.eval v) (lim.eval v) (start.eval v)) (widths:vw.eval v=V.size ∧ cw.eval v=B.size)
    (counts:vl.eval v=V ∧ vr.eval v=B ∧ es.eval v=E) (budget:max (max V B) (max V.size B.size)≤lim.eval v)
    (space:src.eval v+(rawEdges x y Y X).length≤start.eval v) (source:view m (src.eval v) (rawEdges x y Y X).length=rawEdges x y Y X):
    let out:=rows 0 m ((scan powers lim src vw cw vl vr es start).rows v)
    agree (start.eval v) out m ∧ pins out (start.eval v+(V+B)*E) (start.eval v) V B E (ids x) (ids y):=by
  let D:=start.eval v;let K:=V+B
  let P:=fun j s=>agree D s m ∧ pins s (D+K*j) D V B j (ids x) (ids y)
  obtain ⟨left_,right_,edges⟩:=counts
  have done_:P (es.eval v) (rows 0 m ((scan powers lim src vw cw vl vr es start).rows v)):=by
    apply folded _ es v m P ⟨fun _ _=>rfl,fun r e hh=>False.elim (Nat.not_lt_zero e hh)⟩
    intro j hj s prior
    let w:=extend v j;let base:=incBase start.up vl.up vr.up index;let f:=endpointBit powers.up.up lim.up.up src.up.up vw.up.up cw.up.up vl.up.up index.up index
    have av:base.eval w=D+K*j:=by rw [inc_value,Term.lifted,Term.lifted,Term.lifted,index_value,left_,right_]
    have all_:(vl.up.plus vr.up).eval w=K:=by change vl.up.eval w+vr.up.eval w=_;rw [Term.lifted,Term.lifted,left_,right_]
    obtain ⟨old,bits⟩:=filled (vl.up.plus vr.up) base start.up f w s (by rw [Term.lifted,av];exact Nat.le_add_right ..)
    rw [av] at old bits
    have room (e i:ℕ) (he:e<j) (hi:i<K):edgeCell D V B e i<D+K*j:=by
      have q:=Nat.mul_le_mul_left K he;rw [Nat.mul_succ] at q;change D+K*e+i<D+K*j;omega
    have keep:agree D (rows 0 s ((row powers.up lim.up src.up vw.up cw.up vl.up vr.up start.up index).rows w)) m:=
      fun i hi=>(old _ (hi.trans_le (Nat.le_add_right ..))).trans (prior.1 _ hi)
    refine ⟨keep,?_⟩
    intro r e he g hg
    let i:=keyNat r V g
    have small:i<K:=key_fits r g hg
    have addr:edgeCell D V B e i<D+K*(j+1):=by
      have h:=Nat.mul_le_mul_left K he;rw [Nat.mul_succ] at h;change D+K*e+i<D+K*(j+1);omega
    refine ⟨addr,?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with lt|eq
    · exact (old _ (room e i lt small)).trans (prior.2 r e lt g hg).2
    · subst e
      let z:=extend w i
      have cot:=PermissionExposedResponseRows.freeze f start.up.up z m s
      simp only [z,w,Term.lifted] at cot
      have use:=bits i (all_ ▸ small)
      have edge: j<E:=hj.trans_eq edges
      have checked:=cell_bit r powers.up.up lim.up.up src.up.up vw.up.up cw.up.up vl.up.up index.up index z m D x y Y X ⟨j,edge⟩ g
      simp only [z,w,Term.lifted,index_value] at checked
      have yes:=checked grid widths left_ trivial rfl hg budget space source
      have sem:f.holds z s D ↔ g=(if r then ids y else ids x) j:=(cot prior.1).trans yes
      change _=decide _
      apply use.trans;apply Bool.eq_iff_iff.mpr;simpa only [w,Term.lifted,decide_eq_true_eq] using sem
  rw [edges] at done_;exact done_

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.scanned
