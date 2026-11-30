import Paper7.QuantumEndpointScan

/-! The actual source scan computes the right endpoint, including
terminal segments, by testing both named sides at every later date.
The rank used at the successful date is measured from the same gate
file. No endpoint numbering or neighbor oracle is assumed. -/
namespace Paper7.QuantumEndpointScan
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumIncidenceBank QuantumEndpointFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open PermissionBarePhysicalField
def triple (r:Term k):Term k:=(Term.constant 3).times r
def label (r:Term k) (s:Bool):Term k:=(triple r).plus (.constant s.toNat)
def placed (l d c:Term k) (s:Bool):Rel k:=
  .ex (inc l) (.and (rank l.up d.up index) (same c.up (label index s)))
def sideAt (l d i c:Term k) (s:Bool):Rel k:=.and (markP l d i s) (placed l d c s)
def line (l t i g c:Term k):Rel k:=.or (.and (before l t l i) (same c ((triple g).plus i)))
  (.ex l (.and (lt_ t.up index) (.and (before l.up t.up index i.up)
    (.or (sideAt l.up index i.up c.up false) (sideAt l.up index i.up c.up true)))))
theorem placed_ {gs:List (Gate n)} (l d c:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (ready:Ready gs (l.eval v) C m) (hd:d.eval v<l.eval v):
    (placed l d c s).holds v m C ↔ c.eval v=slot (stages (gs.take (d.eval v))) s:=by
  let actual:=stages (gs.take (d.eval v))
  have small:actual≤l.eval v:=(stages_le _).trans ((List.length_take_le ..).trans hd.le)
  have wave (r:ℕ) (hr:r≤l.eval v): (rank l.up d.up index).holds (extend v r) m C ↔ r=actual:=by
    have R:Ready gs (l.up.eval (extend v r)) C m:=by rwa [Term.lifted]
    exact (rank_ok l.up d.up index _ m C R (by rw [Term.lifted,Term.lifted];exact hd.le) (by rw [index_value,Term.lifted];exact hr)).trans (by rw [index_value,Term.lifted])
  have lab (r:ℕ):(same c.up (label index s)).holds (extend v r) m C ↔ c.eval v=slot r s:=by
    simp only [same,Rel.holds,Test.holds,label,triple,slot,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,index_value]
  change (∃r<l.eval v+1,_ ∧ _)↔_
  constructor
  · rintro ⟨r,hr,a,b⟩;have eq: r=actual:=(wave _ (by omega)).mp a;exact ((lab r).mp b).trans (congrArg (fun q=>slot q s) eq)
  · intro z;exact ⟨actual,by omega,(wave _ small).mpr rfl,(lab _).mpr z⟩
theorem side_ {gs:List (Gate n)} (l d u c:Term k) (s:Bool) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (ready:Ready gs (l.eval v) C m)
    (hd:d.eval v<l.eval v) (i:Fin n) (hi:u.eval v=i.val):
    (sideAt l d u c s).holds v m C↔mark gs (d.eval v) s i.val=true ∧ c.eval v=slot (stages (gs.take (d.eval v))) s:=
  and_congr (mark_ok l d u s v m C ready hd i hi) (placed_ l d c s v m C ready hd)
theorem line_ {gs:List (Gate n)} (l t u g c:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (ready:Ready gs (l.eval v) C m)
    (i:Fin n) (hi:u.eval v=i.val) (hg:g.eval v=stages gs):
    (line l t u g c).holds v m C ↔ Choice gs (t.eval v) i (c.eval v):=by
  have term: (same c ((triple g).plus u)).holds v m C ↔ c.eval v=3*stages gs+i.val:=by
    simp only [same,Rel.holds,Test.holds,triple,Term.plus,Term.times_value,Term.eval,Bin.eval,hg,hi]
  have stop:(before l t l u).holds v m C↔∀d,t.eval v<d→¬active gs d i:=by
    rw [before_ok l t l u v m C ready i hi];constructor
    · intro h d hd live;exact h d hd ((active_lt gs d i live).trans_le ready.count) live
    · exact fun h d hlt _=>h d hlt
  have test (d:ℕ) (hd:d<l.eval v):
      ( (lt_ t.up index).holds (extend v d) m C ∧ (before l.up t.up index u.up).holds (extend v d) m C ∧
        ((sideAt l.up index u.up c.up false).holds (extend v d) m C ∨ (sideAt l.up index u.up c.up true).holds (extend v d) m C)) ↔
      ∃s,Next gs (t.eval v) d i ∧ mark gs d s i.val=true ∧ c.eval v=slot (stages (gs.take d)) s:=by
    have R:Ready gs (l.up.eval (extend v d)) C m:=by rwa [Term.lifted]
    have pos:index.eval (extend v d)<l.up.eval (extend v d):=by rw [index_value,Term.lifted];exact hd
    have name_:u.up.eval (extend v d)=i.val:=by rw [Term.lifted,hi]
    rw [before_ok _ _ _ _ _ _ _ R i name_,side_ _ _ _ _ _ _ _ _ R pos i name_,side_ _ _ _ _ _ _ _ _ R pos i name_]
    simp only [lt_,Rel.holds,less_,Term.lifted,index_value]
    constructor
    · rintro ⟨lt,idle,⟨found,vertex⟩|⟨found,vertex⟩⟩
      · exact ⟨false,⟨lt,⟨false,found⟩,idle⟩,found,vertex⟩
      · exact ⟨true,⟨lt,⟨true,found⟩,idle⟩,found,vertex⟩
    · rintro ⟨s,⟨lt,_,idle⟩,found,vertex⟩;refine ⟨lt,idle,?_⟩
      cases s with | false=>exact Or.inl ⟨found,vertex⟩ | true=>exact Or.inr ⟨found,vertex⟩
  change (_∧_ ∨ ∃d<l.eval v,_∧_∧(_∨_))↔(_∧_ ∨ ∃d s, _∧_∧_)
  rw [stop,term];apply or_congr_right
  constructor
  · rintro ⟨d,hd,rest⟩;exact ⟨d,(test d hd).mp rest⟩
  · rintro ⟨d,s,nxt,found,vertex⟩;have small: d<l.eval v:=(active_lt gs d i nxt.2.1).trans_le ready.count
    exact ⟨d,small,(test d small).mpr ⟨s,nxt,found,vertex⟩⟩
#print axioms line_
end Paper7.QuantumEndpointScan
