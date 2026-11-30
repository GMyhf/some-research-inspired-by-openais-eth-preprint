import Paper7.QuadraticVerifierPhysicalPolicyEdges
import Paper7.QuadraticVerifierPhysicalPolicyGrid
import Paper7.QuadraticVerifierPhysicalGateRecords

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation ResidueVerdict
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def start (A B i : Term k):=labelBase A (stepWidth B) i
theorem start_value (A B i : Term k) (v : Fin k→ℕ):(start A B i).eval v=A.eval v+i.eval v*(6+2*B.eval v):=by rw [start,labelBase_value,stepWidth_value]

def allFlags (G B A h : Term k):Family k:=
  let i:=last k
  .each G ((flag (start A.up B.up i)).source (h.up.plus i))

theorem actual_flags (G B A h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g)
    (size:G.eval v=g) (cap:w+g≤2^B.eval v) (fit:A.eval v+g*(6+2*B.eval v)≤h.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))):
    let out:=rows 0 m ((allFlags G B A h).rows v)
    (∀i<g,out (h.eval v+i:ℕ)=flags p i) ∧ agree (h.eval v) out m:=by
  let i:=last k;let a:=start A.up B.up i;let dst:=h.up.plus i
  have run_:=batch G ((flag a).source dst) v m (h.eval v) 1 (fun i _=>flags p i) (by
    intro j hj old keep;let u:=CounterCode.Stmt.Emitter.extend v j;let J:Fin g:=⟨j,hj.trans_eq size⟩
    have addr:a.eval u=A.eval v+j*(6+2*B.eval v):=by simp only [a,u,i,start_value,Term.lifted,last_value]
    have dest:dst.eval u=h.eval v+j:=by change h.up.eval u+i.eval u=_;rw [Term.lifted,last_value]
    have space:a.eval u+6≤h.eval v:=by
      have record_:=limit (A.eval v) (6+2*B.eval v) g j J.isLt;rw [addr];omega
    have data_:Read m (a.eval u) (B.eval v) (info p J):=by rw [addr];exact read p J m _ _ cap raw
    have word:=flag_value a u m (info p J) _ _ data_ space
    have actual:=ResidueVerdict.formula (h.eval v) (flag a) dst u m word.1 (by rw [dest];omega) old keep
    rw [word.2,nonlinear p J,dest] at actual
    refine ⟨?_,?_⟩
    · intro c hc;have z:c=0:=by omega
      simpa only [Nat.mul_one,z,Nat.add_zero] using actual.1
    · simpa only [Nat.mul_one] using actual.2)
  exact ⟨fun i hi=>by simpa only [Nat.mul_one,Nat.add_zero] using run_.1 i (by rwa [size]) 0 Nat.zero_lt_one,run_.2⟩

def allEdges (N W G B A h : Term k):Family k:=
  let i:=line k;let j:=col k
  grid G G (edge N.up.up W.up.up B.up.up (start A.up.up B.up.up i) i j (numbered h.up.up G.up.up i j))

theorem actual_edges (N W G B A h : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g)
    (wi:W.eval v=w) (size:G.eval v=g) (cap:w+g≤2^B.eval v) (numbers:w+g≤N.eval v)
    (fit:A.eval v+g*(6+2*B.eval v)≤N.eval v) (space:N.eval v≤h.eval v)
    (raw:view m (A.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table p (fun _=>none))):
    Frames m (h.eval v) (G.eval v) (G.eval v) (links p) (rows 0 m ((allEdges N W G B A h).rows v)):=by
  apply built;intro i hi j hj old previous
  let e:=inside v i j;let I:Fin g:=⟨i,hi.trans_eq size⟩;let J:Fin g:=⟨j,hj.trans_eq size⟩
  let a:=start A.up.up B.up.up (line k);let b:=numbered h.up.up G.up.up (line k) (col k)
  have position:a.eval e=A.eval v+i*(6+2*B.eval v):=by simp only [a,e,start_value,twice,li]
  have dest:b.eval e=h.eval v+i*G.eval v+j:=by simp only [b,e,numbered_value,twice,li,co]
  have room:=limit (A.eval v) (6+2*B.eval v) g i I.isLt
  have one:=read p I m (A.eval v) (B.eval v) cap raw
  have loaded:Read m (a.eval e) (B.up.up.eval e) (info p I):=by rw [position,twice];exact one
  have trial:=recognized_edge N.up.up W.up.up B.up.up a (line k) (col k) b e m (info p I) loaded
    (by simp only [position,twice,e];omega) (by simp only [e,twice,co,wi];have:=J.isLt;omega)
    (by rw [dest,twice];omega) old (fun z hz=>previous z (hz.trans_le ((twice N v i j).le.trans space)))
  simp only [e,twice,wi,li,co] at trial
  rw [adjacent p I J] at trial
  simpa only [←dest] using trial

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.actual_edges

