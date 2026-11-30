import Paper7.QuadraticVerifierPhysicalPolicyDemand
import Paper7.QuadraticVerifierPhysicalPolicyDigits

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def edgeAt (G f : Term k):=f.plus G
def demandAt (G f : Term k):=(edgeAt G f).plus (G.times G)
def numberAt (G f : Term k):=(demandAt G f).plus ((plus1 G).times G)
def finalAt (G B f : Term k):=(numberAt G f).plus (G.times B)
def kernel (N W G B A f : Term k):Family k:=.seq (allFlags G B A f) (.seq (allEdges N W G B A (edgeAt G f))
  (.seq (sweep G f (edgeAt G f) (demandAt G f)) (numerals G B (numberAt G f))))

structure Prepared (p : Program (Gate (Fin w)) g) (m : ℤ→Bool) (B f h a : ℕ):Prop where
  decisions : ∀i : Fin g,(m (f+i.val:ℕ) && m (h+i.val*g+i.val:ℕ))=SelectedPolicy.cut p i
  numerals : ∀i<g,∀j<B,m (a+i*B+j:ℕ)=byte (Code.field B i) j

theorem kernel_value (N W G B A F : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g)
    (wi:W.eval v=w) (sz:G.eval v=g) (cap:w+g≤2^B.eval v) (pos:0<B.eval v)
    (numbers:w+g≤N.eval v) (tableEnd:A.eval v+g*(6+2*B.eval v)≤N.eval v) (space:N.eval v≤F.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))):
    let out:=rows 0 m ((kernel N W G B A F).rows v)
    Prepared p out (B.eval v) (F.eval v) ((demandAt G F).eval v) ((numberAt G F).eval v) ∧ agree (F.eval v) out m:=by
  let E:=edgeAt G F;let H:=demandAt G F;let num:=numberAt G F
  have e:E.eval v=F.eval v+g:=by change F.eval v+G.eval v=_;rw [sz]
  have h:H.eval v=E.eval v+g*g:=by change E.eval v+(G.times G).eval v=_;rw [Term.times_value,sz]
  have a:num.eval v=H.eval v+(g+1)*g:=by change H.eval v+((plus1 G).times G).eval v=_;rw [Term.times_value];change H.eval v+(G.eval v+1)*G.eval v=_;rw [sz]
  let m1:=rows 0 m ((allFlags G B A F).rows v);let m2:=rows 0 m1 ((allEdges N W G B A E).rows v)
  let m3:=rows 0 m2 ((sweep G F E H).rows v);let m4:=rows 0 m3 ((numerals G B num).rows v)
  obtain ⟨mark,keep1⟩:=actual_flags G B A F v m p sz cap (tableEnd.trans space) raw
  have raw1:view m1 (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none)):=(view_stable _ _ _ _ _ keep1 (tableEnd.trans space)).trans raw
  obtain ⟨edge_,keep2⟩:=actual_edges N W G B A E v m1 p wi sz cap numbers tableEnd (by rw [e];omega) raw1
  have m2flag (i : ℕ) (hi:i<g):m2 (F.eval v+i:ℕ)=flags p i:=(keep2 _ (by rw [e];omega)).trans (mark i hi)
  obtain ⟨state,keep3⟩:=sweep_value G F E H v m2 (flags p) (links p) (by rw [sz,h,e];omega) (by rw [sz,h])
    (by rw [sz];exact m2flag) edge_
  obtain ⟨digits,keep4⟩:=numerals_value G B num v m3 pos (by rw [sz];omega)
  simp only [kernel,Family.rows,rows_append]
  change Prepared p m4 _ _ _ _ ∧ agree (F.eval v) m4 m
  constructor
  · constructor
    · intro i;have fi:F.eval v+i.val<E.eval v:=by rw [e];have:=i.isLt;omega
      have low:F.eval v+i.val<H.eval v:=by rw [h];omega
      have m4flag:m4 (F.eval v+i.val:ℕ)=flags p i.val:=(keep4 _ (by rw [a];omega)).trans ((keep3 _ low).trans (m2flag _ i.isLt))
      have near:=within (H.eval v) (g+1) g i.val i.val (i.isLt.trans (Nat.lt_succ_self _)) i.isLt
      rw [←a] at near
      have st:=state i.val (by rw [sz];exact i.isLt.le) i.val (by rw [sz];exact i.isLt)
      rw [sz] at st
      exact (congrArg₂ Bool.and m4flag ((keep4 _ near).trans st)).trans (zero_chosen p i)
    · simpa only [sz] using digits
  · intro j hj
    exact (keep4 j (by rw [a,h,e];omega)).trans ((keep3 j (by rw [h,e];omega)).trans ((keep2 j (by rw [e];omega)).trans (keep1 j hj)))

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.kernel_value

