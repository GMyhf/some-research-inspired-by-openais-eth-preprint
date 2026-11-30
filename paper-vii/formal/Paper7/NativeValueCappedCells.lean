import Paper7.GlobalParityClockedVerifier

/-! A polynomial clock exposes both actual tracks of every potential output
cell. The address bound is the real final tableau, including a zero-time run. -/
namespace Paper7.NativeValueOracle.Capped
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter ReductionLanguages

theorem final_column (D:Decider) (n T:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (bits:Fin (n.eval v)→Bool)
    (inputs:∀i:Fin (n.eval v),m i.val=bits i) (c:Col D.q D.k 2 ((window n T).eval v)):
    rows 0 m ((program D.machine D.control n T).rows v)
      (loc (rowBase (n.eval v) (T.eval v) D.q D.k 2 ((window n T).eval v)) ((window n T).eval v) c)=
      pin (-(T.eval v:ℤ)) (run D.machine (D.initial ⟨n.eval v,bits⟩) (T.eval v)) c:=by
  let S:=WordSimulation.MultiTape.initial (binaryStart D.control D.k (n.eval v)) bits
  let w:=(window n T).eval v
  let f:=source D.machine D.control n T
  let stop:=scratch D.q D.k n T
  let ref_:=model D.machine S (-(T.eval v:ℤ)) bits w
  have ok:=source_checked D.machine D.control n T v bits
  have len:=ends_at D.machine D.control n T v
  have order:(f.tasks v).map Assignment.dst=List.range' (n.eval v) (f.tasks v).length:=by
    rw [all_length];exact all_ranges ..
  have old:agree (n.eval v) m ref_:=by
    intro j lo;let i:Fin (n.eval v):=⟨j,lo⟩
    exact (inputs i).trans (indexed D.machine S _ bits w (.inl i)).symm
  have actual:=fresh_memory f v stop m ref_ (n.eval v) order (fun a h=>(ok a h).1) (fun a h=>(ok a h).2) old len.le
  let addr:=loc (rowBase (n.eval v) (T.eval v) D.q D.k 2 w) w c
  have inside:addr<(scratch D.q D.k n T).eval v:=by
    simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count]
    exact col_lt ..
  exact (actual addr (inside.trans_eq len.symm)).trans (col_model D.machine S _ bits w (T.eval v) c)

def cell (D:Decider) (o:Fin D.k) (b:Fin 2) (n T j:Term k):Term k:=
  laneTerm D.q (baseTerm D.q D.k 2 n T (window n T)) (window n T) (.inr (o,b)) (T.plus j)

theorem tape_cell (D:Decider) (o:Fin D.k) (b:Fin 2) (n T:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (bits:Fin (n.eval v)→Bool) (inputs:∀i:Fin (n.eval v),m i.val=bits i)
    (j:ℕ) (hj:j<n.eval v+T.eval v+1):
    let a:=laneLoc D.q (rowBase (n.eval v) (T.eval v) D.q D.k 2 ((window n T).eval v))
             ((window n T).eval v) (.inr (o,b)) (T.eval v+j)
    a<(scratch D.q D.k n T).eval v ∧ rows 0 m ((program D.machine D.control n T).rows v) a=
      (run D.machine (D.initial ⟨n.eval v,bits⟩) (T.eval v)).tape o j b:=by
  let w:=(window n T).eval v
  have hi:T.eval v+j<w:=by dsimp only [w];rw [window_value];unfold windowSize;omega
  let ix:Fin w:=⟨T.eval v+j,hi⟩
  let c:Col D.q D.k 2 w:=.inr (.inr (o,b),ix)
  dsimp only
  refine ⟨?_,?_⟩
  · simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count]
    exact col_lt _ w c
  · have out:=final_column D n T v m bits inputs c
    have eq:position (-(T.eval v:ℤ)) ix=(j:ℤ):=by dsimp [position,ix];omega
    simpa only [c,lane_loc,pin,eq,ix] using out

end Paper7.NativeValueOracle.Capped
#print axioms Paper7.NativeValueOracle.Capped.tape_cell
