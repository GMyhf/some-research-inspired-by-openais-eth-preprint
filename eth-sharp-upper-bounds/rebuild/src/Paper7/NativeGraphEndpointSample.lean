import Paper7.NativeGraphLabelRead
import Paper7.NativeGraphSelectionState

/-! Resolve both endpoint identifiers of a trial from the actual
incidence rows. Repeated endpoints agree immediately; distinct
vertices use their own prior, trial or completion-word cells. -/
namespace Paper7.NativeGraphTrial
open NativeGraphLabels NativePhysicalSlots.Packing
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

abbrev Handles (k:ℕ):=Fin 10→Term k
def lifted (h:Handles k) (n:ℕ):Handles (k+n):=fun j=>shift (h j) n
def environment (h:Handles k) (v:Fin k→ℕ):Fin 10→ℕ:=fun i=>(h i).eval v
theorem extended (h:Handles k) (v:Fin k→ℕ) (t:Tuple n):environment (lifted h n) (env v t)=environment h v:=by
  funext j;exact PermissionBareRecordRelation.shifted .. 
/- Handles are E,V,B,W, incidence base, count workspace start, key stride,
winner offset, current key ordinal, trial word. -/

def keyT (right:Bool) (V id:Term k):Term k:=if right then V.plus id else id
def keyNat (right:Bool) (V id:ℕ):ℕ:=if right then V+id else id
theorem at_key (right:Bool) (V id:Term k) (v:Fin k→ℕ):(keyT right V id).eval v=keyNat right (V.eval v) (id.eval v):=by cases right <;>rfl

def edgeCell (base V B edge id:ℕ):ℕ:=base+(V+B)*edge+id
def pins (m:ℤ→Bool) (cap base V B E:ℕ) (left right:ℕ→ℕ):Prop:=
  ∀r:Bool,∀e<E,∀id<(if r then B else V),let dst:=edgeCell base V B e (keyNat r V id)
    dst<cap ∧ m dst=decide (id=(if r then right else left) e)

def sees (right:Bool) (base V B edge id:Term k):Rel k:=
  .read ((base.plus ((V.plus B).times edge)).plus (keyT right V id))

theorem sees_ (r:Bool) (base V B edge id:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap E:ℕ) (left right:ℕ→ℕ)
    (p:pins m cap (base.eval v) (V.eval v) (B.eval v) E left right)
    (e:edge.eval v<E) (i:id.eval v<(if r then B.eval v else V.eval v)):
    (sees r base V B edge id).holds v m cap ↔ id.eval v=(if r then right else left) (edge.eval v):=by
  have h:=p r _ e _ i
  change _<cap ∧ m _=true↔_
  have addr:((base.plus ((V.plus B).times edge)).plus (keyT r V id)).eval v=
      edgeCell (base.eval v) (V.eval v) (B.eval v) (edge.eval v) (keyNat r (V.eval v) (id.eval v)):=by
    simp only [edgeCell,Term.plus,Term.eval,Bin.eval,Term.times_value,at_key]
  rw [addr,h.2,decide_eq_true_eq,and_iff_right h.1]

def sideTest (r:Bool) (h:Handles k) (e f u z:Term k):Rel k:=
  let lim:=if r then h 2 else h 1
  let a:=fun (i:Fin 10)=>(h i).up.up
  .ex lim (.ex lim.up (.and (sees r (a 4) (a 1) (a 2) e.up.up index.up)
    (.and (sees r (a 4) (a 1) (a 2) f.up.up index)
      (side (a 3) (a 5) (a 6) (a 7) (a 8) (a 9) (keyT r (a 1) index.up) (keyT r (a 1) index) u.up.up z.up.up))))

def meaning (id:ℕ→ℕ) (history:ℕ→ℕ) (r:Bool) (V t c e f u z:ℕ):Prop:=
  id e=id f ∨ resolved history t c (keyNat r V (id e)) u=resolved history t c (keyNat r V (id f)) z

theorem endpoint_test (r:Bool) (h:Handles k) (e f u z:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (left right history:ℕ→ℕ)
    (p:pins m cap ((h 4).eval v) ((h 1).eval v) ((h 2).eval v) ((h 0).eval v) left right)
    (past:Past m cap ((h 5).eval v) ((h 6).eval v) ((h 7).eval v) ((h 3).eval v) ((h 8).eval v) history)
    (bound:∀j<(h 8).eval v,history j<(h 3).eval v)
    (legal:(h 9).eval v<(h 3).eval v) (random:u.eval v<(h 3).eval v)
    (ep:e.eval v<(h 0).eval v) (fp:f.eval v<(h 0).eval v)
    (ends:∀j<(h 0).eval v,(if r then right else left) j<(if r then (h 2).eval v else (h 1).eval v)):
    (sideTest r h e f u z).holds v m cap ↔
      meaning (if r then right else left) history r ((h 1).eval v) ((h 8).eval v) ((h 9).eval v)
        (e.eval v) (f.eval v) (u.eval v) (z.eval v):=by
  let d:=if r then h 2 else h 1;let id:=if r then right else left
  let hi:=fun i=>(h i).up.up;let l:=fun i=>(h i).eval v
  have len:d.eval v=(if r then l 2 else l 1):=by cases r <;>rfl
  have hit (q:Term k) (qi:q.eval v<l 0) (p':Term (k+2)) (i j:ℕ) (b:p'.eval (extend (extend v i) j)<d.eval v):
      (sees r (hi 4) (hi 1) (hi 2) q.up.up p').holds (extend (extend v i) j) m cap ↔ p'.eval (extend (extend v i) j)=id (q.eval v):=by
    apply (sees_ r _ _ _ _ _ _ m cap (l 0) left right (by simpa only [hi,Term.lifted] using p)
      (by simpa only [Term.lifted] using qi) (by simp only [hi,Term.lifted];exact b.trans_eq len)).trans
    simp only [Term.lifted,id]
  have body (i j:ℕ) (a:i<d.eval v) (b:j<d.eval v):
      (sees r (hi 4) (hi 1) (hi 2) e.up.up index.up).holds (extend (extend v i) j) m cap ∧
      (sees r (hi 4) (hi 1) (hi 2) f.up.up index).holds (extend (extend v i) j) m cap ∧
      (side (hi 3) (hi 5) (hi 6) (hi 7) (hi 8) (hi 9) (keyT r (hi 1) index.up) (keyT r (hi 1) index) u.up.up z.up.up).holds (extend (extend v i) j) m cap ↔
      i=id (e.eval v) ∧ j=id (f.eval v) ∧ (i=j ∨ resolved history (l 8) (l 9) (keyNat r (l 1) i) (u.eval v)=resolved history (l 8) (l 9) (keyNat r (l 1) j) (z.eval v)):=by
    have first:=hit e ep index.up i j (by simpa only [Term.lifted,index_value] using a)
    have second:=hit f fp index i j (by simpa only [index_value] using b)
    have last_:=sided (hi 3) (hi 5) (hi 6) (hi 7) (hi 8) (hi 9) (keyT r (hi 1) index.up) (keyT r (hi 1) index) u.up.up z.up.up
      (extend (extend v i) j) m cap history
    simp only [hi,Term.lifted,index_value,at_key] at first second last_
    have equal_:keyNat r (l 1) i=keyNat r (l 1) j↔i=j:=by cases r <;>simp [keyNat]
    rw [first,second,last_ past bound legal random,equal_]
  change (∃i<d.eval v,∃j<d.up.eval (extend v i),_)↔_
  simp only [Term.lifted]
  constructor
  · rintro ⟨i,ii,j,jj,h'⟩;obtain ⟨rfl,rfl,yes⟩:=(body i j ii jj).mp h';exact yes
  · intro yes;have ii:=ends _ ep;have jj:=ends _ fp;rw [←len] at ii jj
    exact ⟨_,ii,_,jj,(body _ _ ii jj).mpr ⟨rfl,rfl,yes⟩⟩

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.endpoint_test
