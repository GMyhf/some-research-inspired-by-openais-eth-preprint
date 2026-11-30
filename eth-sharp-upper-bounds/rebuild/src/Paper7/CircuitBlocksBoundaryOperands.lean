import Paper7.CircuitBlocksBoundaryRead
import Paper7.QuadraticVerifierPhysicalPolicyDemand

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation ResidueVerdict
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

def addr : Signal w g→ℕ:=Sum.elim Fin.val (fun j=>w+j.val)
theorem addr_lt (q : Signal w g):addr q<w+g:=by cases q with | inl i=>exact i.isLt.trans_le (Nat.le_add_right ..) | inr i=>exact Nat.add_lt_add_left i.isLt _

def primary (N B a q h : Term k):Family k:=
  both h ((atByte a 1).source h) (ResidueDeclared.code N q (operand a) B (next h))
theorem primary_value (N B a q h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (r : Record)
    (loaded:Read m (a.eval v) (B.eval v) r) (fit:a.eval v+6+B.eval v≤N.eval v)
    (small:q.eval v≤N.eval v) (space:N.eval v≤h.eval v):
    Works (N.eval v) (primary N B a q h) h v m (r.un && decide (r.l=q.eval v)):=by
  have byt:=record_byte a v m r (B.eval v) (N.eval v) loaded (by omega) 1 (by decide)
  have left_:=ResidueVerdict.formula (N.eval v) (atByte a 1) h v m byt.1 space
  have mark:(atByte a 1).value v m=r.un:=byt.2
  rw [mark] at left_
  have right_:=ResidueDeclared.result N q (operand a) B (next h) v m fit small (by change N.eval v≤h.eval v+1;omega)
  change Works _ _ _ _ _ (decide (ExplicitAddress.numeric m (a.eval v+6) (B.eval v)=q.eval v)) at right_
  rw [loaded.left_] at right_
  exact conjunction _ h v m space _ _ _ _ left_ right_

def use (N W B a i q h : Term k):Family k:=
  .branch ((plus1 q).minus W) (.constant 0) (primary N B a q h) (edge N W B a i (q.minus W) h)

def valueAt (p : Program (Gate (Fin w)) g) (k j : ℕ):Bool:=
  if h:k<g then if j<w then (info p ⟨k,h⟩).un && decide ((info p ⟨k,h⟩).l=j) else (info p ⟨k,h⟩).edge w k (j-w) else false

theorem intended (p : Program (Gate (Fin w)) g) (i : Fin g) (s : Signal w g):
    valueAt p i.val (addr s)=reads (Placed.record p i) s:=by
  rw [valueAt,dif_pos i.isLt]
  cases s with
  | inl x=>change (if x.val<w then _ else _)=_;rw [if_pos x.isLt];exact primary_record p i x
  | inr x=>change (if w+x.val<w then _ else _)=_;rw [if_neg (by omega)];change (info p i).edge w i.val (w+x.val-w)=_;rw [Nat.add_sub_cancel_left];exact (adjacent p i x).trans (used_gate p i x)

theorem use_value (N W B a I J h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g)
    (i : Fin g) (wi:W.eval v=w) (index:I.eval v=i.val) (gate:Read m (a.eval v) (B.eval v) (info p i))
    (fit:a.eval v+6+B.eval v+B.eval v≤N.eval v) (small:J.eval v<w+g) (nums:w+g≤N.eval v) (space:N.eval v≤h.eval v):
    Works (N.eval v) (use N W B a I J h) h v m (valueAt p i.val (J.eval v)):=by
  intro old agree_;rw [valueAt,dif_pos i.isLt]
  by_cases input:J.eval v<w
  · have cmp:((plus1 J).minus W).eval v=(.constant 0:Term k).eval v:=by change J.eval v+1-W.eval v=0;omega
    simp only [use,Family.rows,if_pos cmp,if_pos input]
    exact primary_value N B a J h v m _ gate (by omega) (by omega) space old agree_
  · have cmp:((plus1 J).minus W).eval v≠(.constant 0:Term k).eval v:=by change J.eval v+1-W.eval v≠0;omega
    simp only [use,Family.rows,if_neg cmp,if_neg input]
    have rs:=recognized_edge N W B a I (J.minus W) h v m _ gate fit (by change W.eval v+(J.eval v-W.eval v)≤N.eval v;omega) space old agree_
    simpa only [wi,index,Term.minus,Term.eval,Bin.eval] using rs

def unitCount (W G : Term k):=W.plus G
def dependencies (N W G B A H : Term k):Family k:=
  let u:=unitCount W G
  grid G u (use N.up.up W.up.up B.up.up (start A.up.up B.up.up (line k)) (line k) (col k) (numbered H.up.up u.up.up (line k) (col k)))

theorem queried (N W G B A H : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g)
    (wi:W.eval v=w) (gs:G.eval v=g) (cap:w+g≤2^B.eval v) (nums:w+g≤N.eval v)
    (fit:A.eval v+g*(6+2*B.eval v)≤N.eval v) (space:N.eval v≤H.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))):
    Frames m (H.eval v) ((unitCount W G).eval v) (G.eval v) (valueAt p) (rows 0 m ((dependencies N W G B A H).rows v)):=by
  apply built;intro i hi j hj old previous;let u:=inside v i j;let I:Fin g:=⟨i,hi.trans_eq gs⟩
  let key:=start A.up.up B.up.up (line k);let dim:=unitCount W G;let dest:=numbered H.up.up dim.up.up (line k) (col k)
  have d:dim.eval v=w+g:=by change W.eval v+G.eval v=_;rw [wi,gs]
  have ka:key.eval u=A.eval v+i*(6+2*B.eval v):=by simp only [key,u,start_value,twice,li]
  have at_:dest.eval u=H.eval v+i*dim.eval v+j:=by simp only [dest,u,numbered_value,twice,li,co]
  have room:=limit (A.eval v) (6+2*B.eval v) g i I.isLt
  have ready:Read m (key.eval u) (B.up.up.eval u) (info p I):=by rw [ka,twice];exact BarePolicy.read p I m _ _ cap raw
  have call:=use_value N.up.up W.up.up B.up.up key (line k) (col k) dest u m p I ((twice ..).trans wi) (li ..) ready
    (by rw [ka,twice,twice];omega) (by rw [co];exact hj.trans_eq d) (by rwa [twice]) (by rw [at_,twice];omega)
    old (fun i hi=>previous i (hi.trans_le ((twice ..).le.trans space)))
  simpa only [u,co,at_] using call

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.queried

