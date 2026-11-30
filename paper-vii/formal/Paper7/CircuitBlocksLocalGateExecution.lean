import Paper7.CircuitBlocksLocalGather
import Paper7.CircuitBlocksLocalRewrite

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def executeGates (W G B start home pv xs dst:Term k):Family k:=
  let stack:=afterGrid dst G (stepWidth B)
  .seq (remake G B start (home.plus W) (pv.plus W) dst) (ExplicitFile.process W G B stack xs dst)

theorem own_bit (O:Owners w g b) (j:Fin b) (s:Signal w g): realOwner O (addr s) j.val=decide (producer O s=j):=by
  simp only [realOwner,name_at,Fin.val_inj]

theorem execution (W G B start home pv xs dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b) (p:Program (Gate (Fin w)) g)
    (j:Fin b) (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool) (wi:W.eval v=w) (gs:G.eval v=g) (cap:w+g≤2^(B.eval v))
    (homeFit:home.eval v+(w+g)≤dst.eval v) (portFit:pv.eval v+(w+g)≤dst.eval v) (inputFit:xs.eval v+w≤dst.eval v)
    (gatesFit:start.eval v+g*(6+2*B.eval v)≤dst.eval v) (owners:Line m (home.eval v) (w+g) (fun s=>realOwner O s j.val))
    (source:view m (start.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)))
    (data_:Seats O p j Y x m (pv.eval v) (xs.eval v)):
    let stack:=afterGrid dst G (stepWidth B);let out:=rows 0 m ((executeGates W G B start home pv xs dst).rows v)
    (∀t:Fin g,out (ExplicitFile.index_ (stack.eval v) g t.val)=localValues O p j Y x t) ∧ agree (dst.eval v) out m:=by
  let side:=fun t:Fin g=>decide (O.gate t=j);let val_:=fun t:Fin g=>portBit O p j Y (.inr t)
  let stack:=afterGrid dst G (stepWidth B);let Q:=table p (forced O p j Y)
  let m1:=rows 0 m ((remake G B start (home.plus W) (pv.plus W) dst).rows v)
  have h:(home.plus W).eval v=home.eval v+w:=congrArg (home.eval v+·) wi
  have pv_:(pv.plus W).eval v=pv.eval v+w:=congrArg (pv.eval v+·) wi
  have top_:stack.eval v=dst.eval v+g*(6+2*B.eval v):=by rw [after_value,gs,stepWidth_value]
  obtain ⟨table_,keep⟩:=remade G B start (home.plus W) (pv.plus W) dst v m p side val_ gs gatesFit (by rw [h];omega) (by rw [pv_];omega)
    (by intro t;rw [h,Nat.add_assoc];exact (owners (addr (w:=w) (.inr t)) (addr_lt (.inr t))).trans (own_bit O j (.inr t)))
    (by intro t;rw [pv_,Nat.add_assoc];exact data_.exported (.inr t)) source
  have changes:altered side val_=forced O p j Y:=by funext t;by_cases yes:O.gate t=j <;>simp [altered,side,forced,yes,val_]
  rw [changes] at table_
  obtain ⟨res,prefix_⟩:=executed W G B stack xs dst v m1 Q (primaryBit O p j Y x) wi gs cap (by rw [top_];omega) top_.ge table_
    (fun i=>(keep _ (by have:=i.isLt;omega)).trans (data_.primary i))
  simp only [executeGates,Family.rows,rows_append];exact ⟨res,fun i hi=>(prefix_ i (by rw [top_];omega)).trans (keep i hi)⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.execution

