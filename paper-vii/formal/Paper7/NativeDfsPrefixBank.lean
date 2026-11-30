import Paper7.NativeDfsGroupTests

/-! Count the two actual streams selected by the public coordinate
and group. The first and second tables occupy separate intervals and
retain the parent geometry, every prefix and both terminal counts. -/
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphTable NativeGraphLabels NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open NativeGraphCounter PermissionBarePhysicalField PermissionBareRecordRelation PermissionExposedCompactRank
attribute [local instance] Classical.propDecidable

def numV (P:Ports k):Term k:=(P.dims 1).plus (P.dims 2)
def numH (P:Ports k):Term k:=(P.dims 0).plus (P.dims 0)
def after (src size:Term k):Term k:=src.plus (workspace size)
theorem after_ (src size:Term k) (v:Fin k→ℕ):(after src size).eval v=src.eval v+width (size.eval v):=by
  change src.eval v+(workspace size).eval v=_;rw [fee]
def prefixTables (P:Ports k) (b u d g src:Term k):Family k:=
  .seq (count (numV P) src src (vertexTest P.up b.up u.up d.up g.up index))
       (count (numH P) (after src (numV P)) src (halfTest P.up b.up u.up d.up g.up index))
def Grid (base n:ℕ) (marks:ℕ→Bool) (m:ℤ→Bool):Prop:=
  ∀i≤n,∀j≤n,m (cell base n i j)=decide (j=rank marks i)

theorem grids (P:Ports k) (b u d g src:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m (src.eval v) a x y)
    (D:Fin a) (G:Fin 64) (di:d.eval v=D.val) (gi:g.eval v=G.val) (pow_:Powers m (b.eval v) (u.eval v) (src.eval v)) (fits:W a≤u.eval v):
    let C:=src.eval v;let N:=V+B;let out:=rows 0 m ((prefixTables P b u d g src).rows v)
    agree C out m ∧ Grid C N (vertices x y D G) out ∧ Grid (C+width N) (E+E) (halfEdges x y D G) out:=by
  obtain ⟨ed,lv,rv,_⟩:=ready.sizes_
  have nv:(numV P).eval v=V+B:=by change (P.dims 1).eval v+(P.dims 2).eval v=_;rw [lv,rv]
  have nh:(numH P).eval v=E+E:=by change (P.dims 0).eval v+(P.dims 0).eval v=_;rw [ed]
  let C:=src.eval v;let N:=V+B
  let pv:=vertexTest P.up b.up u.up d.up g.up index
  let ph:=halfTest P.up b.up u.up d.up g.up index
  let mid:=rows 0 m ((count (numV P) src src pv).rows v)
  let head:=(after src (numV P)).eval v
  have addr:head=C+width N:=by rw [show head=_ from after_ src (numV P) v,nv]
  have room:C≤head:=addr ▸ Nat.le_add_right ..
  obtain ⟨save,vrows⟩:=prefix_counted (numV P) src src pv v m le_rfl
  obtain ⟨keep,hrows⟩:=prefix_counted (numH P) (after src (numV P)) src ph v mid room
  have vertex_ (t:ℕ) (lo:t<N):decide (pv.holds (extend v t) m C)=vertices x y D G t:=by
    have hit:=vertex_test P.up b.up u.up d.up g.up index (extend v t) m C x y (ready.lifted t)
    simp only [Term.lifted,index_value] at hit
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using hit lo D G di gi pow_ fits
  have edge_ (t:ℕ) (lo:t<E+E):decide (ph.holds (extend v t) mid C)=halfEdges x y D G t:=by
    have hit:=edge_test P.up b.up u.up d.up g.up index (extend v t) m C x y (ready.lifted t)
    simp only [Term.lifted,index_value] at hit
    have freeze:=PermissionExposedResponseRows.freeze ph src.up (extend v t) m mid
    simp only [Term.lifted] at freeze
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (freeze save).trans (hit lo D G di gi pow_ fits)
  rw [nv] at vrows;rw [nh] at hrows
  dsimp only
  simp only [prefixTables,Family.rows,rows_append]
  refine ⟨fun i hi=>(keep i (hi.trans_le room)).trans (save i hi),?_,?_⟩
  · intro i hi j hj
    have valid:=prefix_inside C N i j hi hj
    have same:=NativeGraphTrial.rank_congr _ _ i (fun t ht=>vertex_ t (ht.trans_le hi))
    exact (keep _ (valid.trans_eq addr.symm)).trans ((vrows i hi j hj).trans (congrArg (fun z=>decide (j=z)) same))
  · intro i hi j hj
    have same:=NativeGraphTrial.rank_congr _ _ i (fun t ht=>edge_ t (ht.trans_le hi))
    have row:=hrows i hi j hj
    rw [show (after src (numV P)).eval v=C+width N from addr] at row
    exact row.trans (congrArg (fun z=>decide (j=z)) same)

def prefixField (base n i:Term k):PermissionBarePhysicalField.Field k:=
  ⟨n.plus (.constant 1),.and (.pure_ (less index (n.up.plus (.constant 1)))) (.read (cell_ base.up n.up i.up index))⟩
theorem prefix_read (base n i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (f:ℕ→Bool)
    (grid:Grid (base.eval v) (n.eval v) f m) (fit:base.eval v+width (n.eval v)≤cap) (target:i.eval v≤n.eval v):
    Exact (prefixField base n i) v m cap (rank f (i.eval v)):=by
  have hi:rank f (i.eval v)≤n.eval v:=by
    rw [←cardinal];exact (List.length_filter_le ..).trans (List.length_range.trans_le target)
  refine ⟨Nat.lt_succ_of_le hi,?_⟩;intro j
  have addr: (cell_ base.up n.up i.up index).eval (extend v j)=cell (base.eval v) (n.eval v) (i.eval v) j:=by
    simp only [NativeGraphCounter.position,Term.lifted,index_value]
  simp only [prefixField,Rel.holds,less_,Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]
  change (j<n.eval v+1 ∧ _<cap ∧ m _=true)↔_
  rw [addr]
  by_cases legal:j≤n.eval v
  · rw [and_iff_right (by omega:j<n.eval v+1),and_iff_right ((prefix_inside _ _ _ _ target legal).trans_le fit),
      grid _ target _ legal,decide_eq_true_eq]
  · exact iff_of_false (fun z=>legal (Nat.le_of_lt_succ z.1)) (fun eq=>legal (eq ▸ hi))

end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.grids
