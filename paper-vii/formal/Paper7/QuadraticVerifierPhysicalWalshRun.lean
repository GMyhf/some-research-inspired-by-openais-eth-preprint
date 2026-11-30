import Paper7.QuadraticVerifierPhysicalWalshStage

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def marker (A F : Term k):Family k:=line (successor F) (A.plus (widthT F)) (whenEq (column k) (.constant 0) (.fixed true) (.fixed false))

theorem marked (A F : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (q : Poly n) (fv:F.eval v=n)
    (source:Stored old (A.eval v+polyCells n) (A.eval v) q):
    let m:=rows 0 old ((marker A F).rows v)
    State m (A.eval v) n 0 q (some 0) ∧ agree (A.eval v+polyCells n) m old:=by
  let dest:=A.plus (widthT F);let W:=successor F
  have e:dest.eval v=A.eval v+polyCells n:=by change A.eval v+(widthT F).eval v=_;rw [width_value,fv]
  have wide:W.eval v=n+1:=old_dim F v fv
  have put:=written W dest (whenEq (column k) (.constant 0) (.fixed true) (.fixed false)) v old (digit (some 0)) (by
    intro m _ j _;let V:=env v 0 0 j
    have find:=lift_eq (column k) (.constant 0) _ _ (fixed_yields true V m (dest.eval v+j)) (fixed_yields false V m (dest.eval v+j))
    have ix:(column k).eval V=j:=(selections ..).2.2
    refine ⟨find.1,find.2.trans ?_⟩
    rw [ix];change (if j=0 then true else false)=digit (some 0) j
    by_cases z:j=0 <;>simp [digit,z,eq_comm])
  have start:slot (A.eval v) n 0=A.eval v:=by simp [slot]
  have mag:room (A.eval v) n 0=dest.eval v:=by rw [room,start,e]
  have end_:slot (A.eval v) n (0+1)=dest.eval v+W.eval v:=by rw [following,mag,wide]
  refine ⟨⟨?_,?_⟩,e ▸ put.2⟩
  · rw [end_,start];apply lift_stored source
    · exact fun j h=>(put.2 j (e ▸ h)).symm
    · omega
  · rw [end_,mag,←wide];exact fun j hj=>⟨by omega,put.1 j hj⟩

structure Final (m : ℤ→Bool) (base full : ℕ) (z : F × Power):Prop where
  sign : m (slot base full full)=Tape.bit z.1
  bits : Bits m (slot base full (full+1)) (room base full full) (full+1) z.2

def body (A F : Term k):Family (k+1):=stage A.up F.up (last k)
def jobs (A F : Term k) (v : Fin k→ℕ) (p n : ℕ):List Row:=(List.range' p n).flatMap (fun t=>(body A F).rows (CounterCode.Stmt.Emitter.extend v t))

theorem run_from (A F : Term k) (v : Fin k→ℕ) (base full : ℕ) (av:A.eval v=base) (fv:F.eval v=full) (p n : ℕ)
    (q : Poly n) (w : Power) (old : ℤ→Bool) (total:p+n=full) (start:State old base full p q w):
    let end_:=rows 0 old (jobs A F v p n)
    Final end_ base full (conclude n q w) ∧ agree (slot base full (p+1)) end_ old:=by
  induction n generalizing p old w with
  | zero=>
    have same:p=full:=by omega
    subst p
    have c:=start.row 0 (by unfold polyCells;omega)
    exact ⟨⟨by simpa only [jobs,List.range'_zero,List.flatMap_nil,rows,conclude,Nat.add_zero,Tape.atCell,if_pos rfl] using c.2,start.weight⟩,fun _ _=>rfl⟩
  | succ n ih=>
    let V:=CounterCode.Stmt.Emitter.extend v p;let mid:=rows 0 old ((body A F).rows V)
    have one:=performed A.up F.up (last k) V old base full p q w ((Term.lifted ..).trans av) ((Term.lifted ..).trans fv) (last_value ..) total start
    have rest:=ih (p+1) (next q) (advance (gain q) w) mid (by omega) one.1
    rw [jobs,List.range'_succ,List.flatMap_cons,Flat.rows_append]
    exact ⟨rest.1,fun i h=>(rest.2 i (h.trans_le (slot_le ..))).trans (one.2 i h)⟩

def program (A F : Term k):Family k:=.seq (marker A F) (.each F (body A F))

theorem program_value (A F : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (q : Poly n) (fv:F.eval v=n)
    (source:Stored old (A.eval v+polyCells n) (A.eval v) q):
    let end_:=rows 0 old ((program A F).rows v)
    Final end_ (A.eval v) n (conclude n q (some 0)) ∧ agree (A.eval v+polyCells n) end_ old:=by
  let mid:=rows 0 old ((marker A F).rows v)
  have ini:=marked A F v old q fv source
  have rest:=run_from A F v (A.eval v) n rfl fv 0 n q (some 0) mid (by omega) ini.1
  have bound:A.eval v+polyCells n≤slot (A.eval v) n (0+1):=by rw [following];simp [room,slot]
  have keep:agree (A.eval v+polyCells n) (rows 0 mid (jobs A F v 0 n)) old:=fun i h=>(rest.2 i (h.trans_le bound)).trans (ini.2 i h)
  simpa only [program,Family.rows,Flat.rows_append,jobs,List.range_eq_range',fv] using And.intro rest.1 keep

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.program_value

