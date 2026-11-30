import Paper7.NativeDfsLeafPortFile
import Paper7.NativeDfsScatteredFile

/-! At a D1 vertex the original compact endpoint records determine
every incident edge, in its original position. The requester supplies
only the ordered spins on those edges. -/
noncomputable section
namespace Paper7.QuantumLocalSpins
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTrial NativeDfsLeaf
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def flags (side:Bool) (b u src n vw cw q:Term k):Plan k:=
  times n (put (readsID side b.up u.up src.up vw.up cw.up index q.up))
theorem mask (side:Bool) (b u src n vw cw q:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (grid:Powers m (b.eval v) (u.eval v) C) (widths:vw.eval v=V.size ∧ cw.eval v=B.size) (owner:q.eval v<(if side then B else V))
    (edges:n.eval v=E) (budget:max (max V B) (max V.size B.size)≤u.eval v) (fee:E≤u.eval v)
    (fit:src.eval v+(rawEdges x y Y X).length≤C) (wires:view m (src.eval v) (rawEdges x y Y X).length=rawEdges x y Y X):
    text_ (u.eval v) m C (flags side b u src n vw cw q) v=List.ofFn (filter_ side x y (q.eval v)):=by
  classical
  let f:=filter_ side x y (q.eval v);let h:=readsID side b.up u.up src.up vw.up cw.up index q.up
  have single (i:Fin E):text_ (u.eval v) m C (put h) (extend v i.val)=[f i]:=by
    let w:=extend v i.val
    have tested:=bare_id side b.up u.up src.up vw.up cw.up index q.up w m C x y Y X i
      (by simpa only [w,Term.lifted] using grid) (by simpa only [w,Term.lifted] using widths)
      (index_value ..) (by simpa only [w,Term.lifted] using owner) (by simpa only [w,Term.lifted] using budget)
      (by simpa only [w,Term.lifted] using fit) (by simpa only [w,Term.lifted] using wires)
    rw [one_];congr 1;apply determined
    change (readsID side b.up u.up src.up vw.up cw.up index q.up).holds w m C↔_
    rw [tested];simp only [w,Term.lifted,f,filter_,decide_eq_true_eq];cases side <;>simp [original_id]
  rw [flags,repeat_ _ _ _ _ _ _ (edges.symm ▸ fee),edges,←List.map_coe_finRange,List.flatMap_map]
  calc (List.finRange E).flatMap _=(List.finRange E).flatMap (fun i=>[f i]):=List.flatMap_congr (fun i _=>single i)
       _=List.ofFn f:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map]
def inner (s:Bool):Plan 6:=flags s baseT.up.up boundT.up.up (.constant 0)
  (Term.var (k:=4) 0).up.up index.up index (Term.var (k:=4) 3).up.up
def plan (s:Bool):Plan 4:=chooseWidth baseT boundT (.var 1) (chooseWidth baseT.up boundT.up (Term.var (k:=4) 2).up (inner s))
theorem generated (s:Bool) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (q:ℕ) (owner:q<(if s then B else V)):
    let env:=values E V B q;let xs:=rawEdges x y Y X;let m:=rows 0 (memory xs) ((PermissionExposedPublicPowers.family baseT boundT).rows env)
    text_ (boundT.eval env) m ((PermissionExposedPublicPowers.top baseT boundT).eval env) (plan s) env=List.ofFn (filter_ s x y q):=by
  let v:=values E V B q;let w:=extend (extend v V.size) B.size;let xs:=rawEdges x y Y X
  let N:=E*(V+B+3);let U:=N+E+V+B+1;let C:=(PermissionExposedPublicPowers.top baseT boundT).eval v
  let m:=rows 0 (memory xs) ((PermissionExposedPublicPowers.family baseT boundT).rows v)
  have bv:baseT.eval v=N:=by change ((Term.var 0).times _).eval v=N;rw [Term.times_value];rfl
  have uv:boundT.eval v=U:=by change baseT.eval v+E+V+B+1=U;rw [bv]
  obtain ⟨grid,keep⟩:=power_grid baseT boundT v (memory xs)
  have vd:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self;have bd:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
  have room:xs.length≤N:=by rw [raw_size];exact Nat.mul_le_mul_left E (by omega)
  have cap:N≤C:=by change N≤baseT.eval v+_;rw [bv];exact Nat.le_add_right ..
  have source:view m 0 xs.length=xs:=by
    apply (below_view _ _ N _ _ (fun i hi=>keep i (bv ▸ hi)) ?_).trans (memory_view xs);omega
  have vU:V<U:=by unfold U;omega
  have bU:B<U:=by unfold U;omega
  have eU:E≤U:=by unfold U;omega
  have total:boundT.up.up.eval w=U:=by simp only [w,Term.lifted,uv]
  have edges:((Term.var (k:=4) 0).up.up).eval w=E:=by simp only [w,Term.lifted];rfl
  have wd:index.up.eval w=V.size ∧ index.eval w=B.size:=by simp only [w,Term.lifted,index_value,true_and]
  have own:((Term.var (k:=4) 3).up.up).eval w=q:=by simp only [w,Term.lifted];rfl
  have h:=mask s baseT.up.up boundT.up.up (.constant 0) (Term.var (k:=4) 0).up.up index.up index (Term.var (k:=4) 3).up.up w m C x y Y X
    (by simpa only [w,Term.lifted] using grid) wd (own ▸ owner) edges
    (by rw [total];exact max_le (max_le vU.le bU.le) (max_le (vd.trans vU.le) (bd.trans bU.le)))
    (total ▸ eU) (by change 0+xs.length≤C;omega) source
  have first_:=choose_width baseT boundT (.var 1) (chooseWidth baseT.up boundT.up (Term.var (k:=4) 2).up (inner s)) v m C grid (uv ▸ vU)
  have last_:=choose_width baseT.up boundT.up (Term.var (k:=4) 2).up (inner s) (extend v V.size) m C
    (by simpa only [Term.lifted] using grid) (by rw [Term.lifted,Term.lifted,uv];exact bU)
  dsimp only;apply first_.trans;apply last_.trans;simpa only [w,own,Term.lifted] using h
theorem ordinary (side:Bool):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃P e:ℕ,PrintsWithin D o f (fun t=>P*(t+1)^e) ∧
    ∀(E V B q:ℕ)(x:Fin E→Fin V)(y:Fin E→Fin B)(Y X:Fin E→Bool),q<(if side then B else V)→
    Fields.bits (f (RawFamily.binarySource (by decide:4≤252) (values E V B q) (rawEdges x y Y X)))=List.ofFn (filter_ side x y q):=by
  obtain ⟨D,o,f,P,e,fee,prints⟩:=NativePhysicalSlots.Stream.physical (by decide:4≤252) (PermissionExposedPublicPowers.family baseT boundT)
    (plan side) boundT (PermissionExposedPublicPowers.top baseT boundT)
  refine ⟨D,o,f,P,e,fee,?_⟩;intro E V B q x y Y X own;exact (prints _ _ (Nat.zero_lt_succ _)).trans (generated side x y Y X q own)
#print axioms ordinary
end Paper7.QuantumLocalSpins
end
