import Paper7.CircuitFeedbackProposal
import Paper7.CircuitFeedbackCommit

namespace Paper7.CircuitBlocks.Feedback.Search
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

structure Layout (k:ℕ) where
  N:Term k
  W:Term k
  G:Term k
  B:Term k
  start:Term k
  found:Term k
  limit:Term k
  height:Term k
  work:Term k

def round (l:Layout k):Family k:=
  .seq (proposal l.N l.W l.G l.B l.start (plus1 l.found) l.limit l.height l.work)
    (commit (unitCount l.W l.G) l.found (Matrix.testCell l.W l.G l.work) (possibleAt l.W l.G l.work) (selectionAt l.W l.G l.work))

structure Valid (l:Layout k) (v:Fin k→ℕ) (w g:ℕ):Prop where
  wi:l.W.eval v=w
  gs:l.G.eval v=g
  cap:w+g≤2^l.B.eval v
  numerals:w+g≤l.N.eval v
  within:l.start.eval v+g*(6+2*l.B.eval v)≤l.N.eval v
  prelude:l.N.eval v≤l.work.eval v
  bank:l.found.eval v+1+(w+g)≤l.work.eval v
  body:l.start.eval v+g*(6+2*l.B.eval v)≤l.found.eval v
  zero:0<l.start.eval v

def Body (l:Layout k) (v:Fin k→ℕ) (p:Graph w g) (m:ℤ→Bool):Prop:=
  view m (l.start.eval v) (g*(6+2*l.B.eval v))=Code.block (l.B.eval v) (table p (fun _=>none))
def Holds (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (xs:List Bool):Prop:=
  Line m (l.found.eval v+1) xs.length (Successor.bit xs)

theorem round_value (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (xs:List Bool)
    (len:xs.length=w+g) (valid:Valid l v w g) (raw:Body l v p m) (flags:Holds l v m xs):
    let out:=rows 0 m ((round l).rows v);let ok:=accepts p (l.height.eval v) (Successor.subset_ w g xs)
    let mv:=Successor.move (l.limit.eval v) xs
    out 0=(ok || !mv.1) ∧ out (l.found.eval v)=ok ∧ Holds l v out (if ok then xs else mv.2) ∧ Body l v p out:=by
  let u:=unitCount l.W l.G;let y:=Matrix.testCell l.W l.G l.work;let p0:=possibleAt l.W l.G l.work;let d:=selectionAt l.W l.G l.work
  let prep:=proposal l.N l.W l.G l.B l.start (plus1 l.found) l.limit l.height l.work
  let m1:=rows 0 m (prep.rows v);let mv:=Successor.move (l.limit.eval v) xs
  let ok:=accepts p (l.height.eval v) (Successor.subset_ w g xs)
  have ue:u.eval v=w+g:=by change l.W.eval v+l.G.eval v=_;rw [valid.wi,valid.gs]
  obtain ⟨words_,yes,more,prefix_⟩:=proposed l.N l.W l.G l.B l.start (plus1 l.found) l.limit l.height l.work v m p xs len
    valid.wi valid.gs valid.cap valid.numerals valid.within valid.prelude valid.bank raw flags
  have Y:l.work.eval v≤y.eval v:=test_above ..
  have M:y.eval v≤p0.eval v:=by
    change y.eval v≤y.eval v+1+(span u).eval v+u.eval v+u.eval v;omega
  have Z:p0.eval v≤d.eval v:=Nat.le_succ _
  have F:0<l.found.eval v:=by have:=valid.body;have:=valid.zero;omega
  have pay:l.found.eval v+1+u.eval v≤y.eval v:=by rw [ue];exact valid.bank.trans Y
  obtain ⟨stop,hit,stored,keep⟩:=committed u l.found y p0 d v m1 F pay (pay.trans M) (pay.trans (M.trans Z))
  simp only [round,Family.rows,rows_append]
  refine ⟨stop.trans (congrArg₂ (fun a b=>a || !b) yes more),hit.trans yes,?_,?_⟩
  · change Holds l v _ (if ok then xs else mv.2)
    have outlen:mv.2.length=xs.length:=Successor.length_move ..
    cases e:ok with
    | false=>
      simp only [Bool.false_eq_true,if_false]
      intro i hi
      have n:i<xs.length:=hi.trans_eq outlen
      have wr:=words_ i n;change m1 (d.eval v+i:ℕ)=(if ok then Successor.bit xs else Successor.bit mv.2) i at wr
      rw [e] at wr;exact (stored i ((n.trans_eq len).trans_eq ue.symm)).trans wr
    | true=>
      simp only [if_true]
      intro i hi;have wr:=words_ i hi;change m1 (d.eval v+i:ℕ)=(if ok then Successor.bit xs else Successor.bit mv.2) i at wr
      rw [e] at wr;exact (stored i ((hi.trans_eq len).trans_eq ue.symm)).trans wr
  · refine (view_congr _ m (l.start.eval v) _ ?_).trans raw
    intro i hi;have pos:=valid.zero;have old:=valid.body;have low:=valid.within.trans valid.prelude
    exact (keep _ (by omega) (by omega)).trans (prefix_ _ (by omega))

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.round_value

