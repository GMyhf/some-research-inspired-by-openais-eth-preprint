import Paper7.NativeGraphResolvedSamples

/-! The score-bit program decodes its one ordinal into both actual
edges and four independent word choices. Invalid tuples do not
contribute. Every original trial is tested exactly once. -/
namespace Paper7.NativeGraphTrial
open NativeGraphLabels NativePhysicalSlots.Packing
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation PermissionBarePhysicalField
attribute [local instance] Classical.propDecidable

def legal (E W:Term k) (xs:Fin 6→Term k):Rel k:=
  all_ [ .pure_ (less (xs 0) E), .pure_ (less (xs 1) E), .pure_ (less (xs 2) W),
    .pure_ (less (xs 3) W),.pure_ (less (xs 4) W),.pure_ (less (xs 5) W)]
theorem legal_ (E W:Term k) (xs:Fin 6→Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ):
    (legal E W xs).holds v m c↔domain (E.eval v) (W.eval v) (fun j=>(xs j).eval v):=by
  simp only [legal,all_,List.foldr_cons,List.foldr_nil,Rel.holds,Test.holds,less_,and_true]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩;exact ⟨a,b,fun i=>by fin_cases i <;>assumption⟩
  · rintro ⟨a,b,cs⟩;exact ⟨a,b,cs 0,cs 1,cs 2,cs 3⟩

def allSamples (h:Handles k) (where_:Term k):Rel k:=
  let ps:=variable_ k 6;let v:=lifted h 6
  many ((h 0).plus (h 3)) 6 (.and (legal (v 0) (v 3) ps)
    (.and (.pure_ (.eq (indexT (v 0) (v 3) ps) (shift where_ 6)))
    (.and (sideTest false v (ps 0) (ps 1) (ps 2) (ps 3)) (sideTest true v (ps 0) (ps 1) (ps 4) (ps 5)))))

set_option maxHeartbeats 650000 in
theorem all_cases (h:Handles k) (z:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ) (graph:Fin 10→ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (env_:environment h v=graph) (dimensions:graph 0=E ∧ graph 1=V ∧ graph 2=B ∧ graph 3=W a)
    (p:pins m cap (graph 4) V B E (ids x) (ids y))
    (hist:Past m cap (graph 5) (graph 6) (graph 7) (W a) (graph 8) (history x y a))
    (candidate:graph 9<W a) (n:Fin (tests E a)) (at_:z.eval v=n.val):
    (allSamples h z).holds v m cap ↔ accepts x y (trial (state x y a (graph 8)) (graph 8) (graph 9)) ((record E a).symm n):=by
  let ps:=variable_ k 6;let b:=(h 0).plus (h 3);let u:=lifted h 6
  have obs (t:Tuple 6) (j:Fin 10):(u j).eval (env v t)=graph j:=congrFun ((extended h v t).trans env_) j
  have d0:=dimensions.1;have d1:=dimensions.2.1;have d2:=dimensions.2.2.1;have d3:=dimensions.2.2.2
  have esc (i:ℕ) (hi:i<E):ids x i<V ∧ ids y i<B:=by simp only [ids,dif_pos hi];exact ⟨Fin.isLt _,Fin.isLt _⟩
  have atom (t:Tuple 6) (law:domain E (W a) (value t)):
      let w:=env v t;let c:=tuple (value t) law
      (sideTest false u (ps 0) (ps 1) (ps 2) (ps 3)).holds w m cap ∧
      (sideTest true u (ps 0) (ps 1) (ps 4) (ps 5)).holds w m cap ↔
        accepts x y (trial (state x y a (graph 8)) (graph 8) (graph 9)) c:=by
    let s:=env v t;let c:=tuple (value t) law
    have val (i:Fin 6):(ps i).eval (env v t)=value t i:=variable_ok ..
    have left:=endpoint_test false u (ps 0) (ps 1) (ps 2) (ps 3) s m cap (ids x) (ids y) (history x y a)
    have right:=endpoint_test true u (ps 0) (ps 1) (ps 4) (ps 5) s m cap (ids x) (ids y) (history x y a)
    simp only [s,obs,d0,d1,d2,d3,Bool.false_eq_true,if_false,if_true] at left right
    simp only [val] at left right
    have l:=left p hist (fun j _=>history_fits x y j) candidate (law.2.2 0) law.1 law.2.1 (fun j hj=>(esc j hj).1)
    have r:=right p hist (fun j _=>history_fits x y j) candidate (law.2.2 2) law.1 law.2.1 (fun j hj=>(esc j hj).2)
    apply (and_congr l r).trans
    have yes:=sample_flags x y (graph 8) (graph 9) candidate c
    rw [tuple_parts] at yes;exact yes
  rw [allSamples,many_ok]
  have body (t:Tuple 6):
      (legal (u 0) (u 3) ps).holds (env v t) m cap↔domain E (W a) (value t):=by
    rw [legal_,obs,obs,d0,d3];simp only [ps,variable_ok]
  have pos (t:Tuple 6):(indexT (u 0) (u 3) ps).eval (env v t)=serial (W a) E (value t):=by
    rw [index_value_,obs,obs,d0,d3];simp only [ps,variable_ok]
  constructor
  · rintro ⟨t,_,good,idx,truth⟩
    have law:=(body t).mp good;let c:=tuple (value t) law
    have eq:(record E a c).val=n.val:=by rw [encoded,tuple_parts,←pos t];exact idx.trans ((PermissionBareRecordRelation.shifted ..).trans at_)
    have actual:c=(record E a).symm n:=(Equiv.eq_symm_apply ..).mpr (Fin.ext eq)
    exact actual ▸ (atom t law).mp truth
  · intro real;let c:Case E a:=(record E a).symm n
    let t:=ofFn_ (parts c)
    have eq:value t=parts c:=values_of _
    have law:domain E (W a) (value t):=eq ▸ original_tuple c
    have same:tuple (value t) law=c:=by
      apply (record E a).injective;apply Fin.ext;rw [encoded,encoded,tuple_parts,eq]
    have guess:b.eval v=E+W a:=by change environment h v 0+environment h v 3=_;rw [env_,d0,d3]
    refine ⟨t,(bound_iff ..).mpr ?_,(body t).mpr law,?_,(atom t law).mpr (same ▸ real)⟩
    · rw [guess];intro j;fin_cases j <;>first | exact law.1.trans_le (Nat.le_add_right ..) | exact law.2.1.trans_le (Nat.le_add_right ..) | exact (law.2.2 0).trans_le (Nat.le_add_left ..) | exact (law.2.2 1).trans_le (Nat.le_add_left ..) | exact (law.2.2 2).trans_le (Nat.le_add_left ..) | exact (law.2.2 3).trans_le (Nat.le_add_left ..)
    · change (indexT (u 0) (u 3) ps).eval (env v t)=(shift z 6).eval (env v t)
      rw [pos,eq,←encoded,PermissionBareRecordRelation.shifted,at_];exact congrArg Fin.val ((record E a).apply_symm_apply n)

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.all_cases
