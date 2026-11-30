import Paper7.CircuitFeedbackEvaluationRegions

namespace Paper7.CircuitBlocks.Feedback.Evaluation
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def nameRead (U C I B:Term k):Formula k:=whenEq B U (.fixed false) (cell C U I B)
theorem read_name (U C I B:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (f:ℕ→ℕ→Bool)
    (row:I.eval v<U.eval v) (col_:B.eval v≤U.eval v) (fit:C.eval v+U.eval v*U.eval v≤dst) (seen:Board m (C.eval v) (U.eval v) (U.eval v) f):
    (nameRead U C I B).Yields v m dst (nameBit (U.eval v) f (I.eval v) (B.eval v)):=by
  apply branch_yields
  · intro eq;rw [nameBit,if_pos eq];exact fixed_yields ..
  · intro ne;rw [nameBit,if_neg ne];exact at_cell C U I B v m dst _ _ _ _ _ f rfl rfl rfl rfl row (lt_of_le_of_ne col_ ne) fit seen

def liveField (W U D X J I:Term k):Formula k:=binary (fun t x=>t && !x) (member W U D J I) (lineBit X I)
theorem read_live (W U D X J I:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst g:ℕ) (used:ℕ→ℕ→Bool) (cut:ℕ→Bool)
    (j:J.eval v<g) (i:I.eval v<U.eval v) (ds:D.eval v+g*U.eval v≤dst) (xs:X.eval v+U.eval v≤dst)
    (data_:Board m (D.eval v) g (U.eval v) used) (bits:Line m (X.eval v) (U.eval v) cut):
    (liveField W U D X J I).Yields v m dst (live (W.eval v) used cut (J.eval v) (I.eval v)):=binary_results _ _ _
      (member_value W U D J I v m dst g used j i ds data_) (line_at X I v m _ dst cut xs i bits)

def gateRead (W U D X C B J:Term k):Formula k:=
  let open_:=liveField W.up U.up D.up X.up J.up (last k)
  let inside_:=nameRead U.up C.up (last k) B.up
  whenEq B U (binary (fun a _=>!a) (Formula.any U open_) (.fixed false)) (Formula.any U (binary (· && ·) open_ inside_))
theorem read_gate (W U D X C B J:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst g:ℕ) (used:ℕ→ℕ→Bool) (cut:ℕ→Bool) (lab:ℕ→ℕ→Bool)
    (j:J.eval v<g) (b:B.eval v≤U.eval v) (ds:D.eval v+g*U.eval v≤dst) (xs:X.eval v+U.eval v≤dst) (cs:C.eval v+U.eval v*U.eval v≤dst)
    (data_:Board m (D.eval v) g (U.eval v) used) (bits:Line m (X.eval v) (U.eval v) cut) (names:Board m (C.eval v) (U.eval v) (U.eval v) lab):
    (gateRead W U D X C B J).Yields v m dst (gateBit (W.eval v) (U.eval v) used cut lab (J.eval v) (B.eval v)):=by
  let open_:=liveField W.up U.up D.up X.up J.up (last k);let pred:=live (W.eval v) used cut (J.eval v)
  have raw (i:ℕ) (hi:i<U.eval v):open_.Yields (CounterCode.Stmt.Emitter.extend v i) m dst (pred i):=by
    let e:=CounterCode.Stmt.Emitter.extend v i
    simpa only [e,open_,pred,Term.lifted,last_value] using read_live W.up U.up D.up X.up J.up (last k) e m dst g used cut
      (by rwa [Term.lifted]) (by rwa [last_value,Term.lifted]) (by simpa only [e,Term.lifted] using ds)
      (by simpa only [e,Term.lifted] using xs) (by simpa only [e,Term.lifted] using data_) (by simpa only [e,Term.lifted] using bits)
  have all_:=any_results U open_ v m dst pred raw
  let pair:=binary (· && ·) open_ (nameRead U.up C.up (last k) B.up)
  have match_:=any_results U pair v m dst (fun i=>pred i && nameBit (U.eval v) lab i (B.eval v)) (by
    intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i;apply binary_results _ _ _ (raw i hi)
    simpa only [e,Term.lifted,last_value] using read_name U.up C.up (last k) B.up e m dst lab
      (by rwa [last_value,Term.lifted]) (by simpa only [e,Term.lifted] using b) (by simpa only [e,Term.lifted] using cs) (by simpa only [e,Term.lifted] using names))
  exact lift_eq B U _ _ (binary_results (fun y _=>!y) _ _ all_ (fixed_yields false v m dst)) match_

def privateRead (U X C B I:Term k):Formula k:=binary (fun n x=>n && !x) (nameRead U C I B) (lineBit X I)
theorem read_private (U X C B I:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (dst:ℕ) (p:Graph w g) (cut:Cut w g) (j:Fin w) (b:Fin (w+g+1))
    (u:U.eval v=w+g) (i:I.eval v=j.val) (block:B.eval v=b.val) (xs:X.eval v+(w+g)≤dst) (cs:C.eval v+(w+g)*(w+g)≤dst)
    (bits:Line m (X.eval v) (w+g) (encodedCut cut)) (lab:Board m (C.eval v) (w+g) (w+g) (firstIn (nameConnection p cut))):
    (privateRead U X C B I).Yields v m dst (privateBits p cut (region w g b.val) j.val):=by
  let s:Signal w g:=.inl j;have ix:I.eval v=addr s:=i;have safe:I.eval v<U.eval v:=by rw [ix,u];exact addr_lt s
  have field:=read_name U C I B v m dst _ safe (by rw [u,block];exact Nat.le_of_lt_succ b.isLt)
    (by rwa [u]) (by rwa [u]);rw [u,ix,block,name_value] at field
  have read_:=line_at X I v m (w+g) dst (encodedCut cut) xs (u ▸ safe) bits;rw [ix,encoded] at read_
  have hit:=binary_results (fun n x=>n && !x) _ _ field read_
  have eq:((decide (label p cut s=region w g b.val)) && !cut s)=privateBits p cut (region w g b.val) j.val:=by
    rw [privateBits,dif_pos j.isLt,Bool.and_comm]
  rw [←eq];exact hit

end Paper7.CircuitBlocks.Feedback.Evaluation
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.read_gate
#print axioms Paper7.CircuitBlocks.Feedback.Evaluation.read_private

