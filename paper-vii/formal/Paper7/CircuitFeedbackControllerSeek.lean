import Paper7.CircuitFeedbackControllerModes
import Paper7.CircuitFeedbackEvaluationDrive

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix
open QuadraticVerifier.RankReduction.Physical.GateQueries QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat

theorem search_past (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (xs:List Bool)
    (len:xs.length=w+g) (valid:Search.Valid l v w g) (raw:Search.Body l v p m) (flags:Search.Holds l v m xs):
    let out:=rows 0 m ((Search.round l).rows v);∀i:ℕ,0 < i → i < l.found.eval v → out i=m i:=by
  let u:=unitCount l.W l.G;let y:=testCell l.W l.G l.work;let p0:=Search.possibleAt l.W l.G l.work;let d:=Search.selectionAt l.W l.G l.work
  let prep:=Search.proposal l.N l.W l.G l.B l.start (plus1 l.found) l.limit l.height l.work
  let m1:=rows 0 m (prep.rows v)
  have ue:u.eval v=w+g:=congrArg₂ Nat.add valid.wi valid.gs
  obtain ⟨_,_,_,pre⟩:=Search.proposed l.N l.W l.G l.B l.start (plus1 l.found) l.limit l.height l.work v m p xs len
    valid.wi valid.gs valid.cap valid.numerals valid.within valid.prelude valid.bank raw flags
  have Y:l.work.eval v≤y.eval v:=Search.test_above ..
  have M:y.eval v≤p0.eval v:=by change y.eval v≤y.eval v+1+(span u).eval v+u.eval v+u.eval v;omega
  have Z:p0.eval v≤d.eval v:=Nat.le_succ _
  have F:0<l.found.eval v:=by have:=valid.body;have:=valid.zero;omega
  have pay:l.found.eval v+1+u.eval v≤y.eval v:=by rw [ue];exact valid.bank.trans Y
  have keep:=(Search.committed u l.found y p0 d v m1 F pay (pay.trans M) (pay.trans (M.trans Z))).2.2.2
  simp only [Search.round,Family.rows,rows_append]
  intro i pos below;exact (keep i pos below).trans (pre i (by have:=valid.bank;omega))

def initializeCounts (l:Search.Layout k):Family k:=
  .seq (lineWrite (ceiling l) (total l) (.fixed false)) (.seq (gateTemplate l.found l.found (flag l) (fun x _=>x))
    (gateTemplate (.constant 0) l.found (.constant 0) (fun x y=>x && !y)))
def seek (l:Search.Layout k):Family k:=.seq (Search.round l) (initializeCounts l)
def Cleared (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool):Prop:=∀i:ℕ,(total l).eval v ≤ i → i < (ceiling l).eval v → m i=false

theorem initialized (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (positive:0<l.found.eval v):
    let out:=rows 0 m ((initializeCounts l).rows v)
    out 0=(m 0 && !m (l.found.eval v)) ∧ out ((flag l).eval v)=m (l.found.eval v) ∧
    (∀i:ℕ,0 < i → i < (flag l).eval v → out i=m i) ∧ Cleared l v out:=by
  let n:=(ceiling l).eval v;let a:=(total l).eval v;let b:=(flag l).eval v;let f:=l.found.eval v
  let F:=lineWrite (ceiling l) (total l) (.fixed false);let m1:=rows 0 m (F.rows v)
  let G:=gateTemplate l.found l.found (flag l) (fun x _=>x);let m2:=rows 0 m1 (G.rows v)
  let J:=gateTemplate (.constant 0) l.found (.constant 0) (fun x y=>x && !y);let m3:=rows 0 m2 (J.rows v)
  have lt:f<b:=by change f<f+1+(names l).eval v;omega
  have band:a=b+1:=rfl
  have base:0<f:=positive
  obtain ⟨line,pre⟩:=line_result (ceiling l) (total l) (.fixed false) v m (fun _=>false) (fun _ _=>fixed_yields ..)
  have pass (j:ℕ) (hj:j<a):m1 j=m j:=pre j hj
  have g (j:ℕ):m2 j=(if j=b then m1 f else m1 j):=Search.gateAt ..
  have e (j:ℕ):m3 j=(if j=0 then m2 0 && !m2 f else m2 j):=Search.gateAt ..
  simp only [initializeCounts,Family.rows,rows_append]
  change m3 0=(m 0 && !m f) ∧ m3 b=m f ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · have end0:m3 0=(m2 0 && !m2 f):=by simpa using e 0
    have mid0:m2 0=m1 0:=by simpa only [Int.natCast_zero,if_neg (show 0≠b by omega)] using g 0
    have first0:m1 0=m 0:=pass 0 (by omega)
    rw [end0,mid0,first0,g f,if_neg (by omega),pass f (by omega)]
  · rw [e,if_neg (by omega),g,if_pos rfl,pass f (by omega)]
  · intro i pos hi;change i < b at hi;change m3 i=m i;rw [e,if_neg (by omega),g,if_neg (by omega),pass i (by omega)]
  · intro i lo hi;change a ≤ i at lo;change i < n at hi;change m3 i=false
    rw [e,if_neg (by omega),g,if_neg (by omega)]
    have z:=line (i-a) (by change i-a<n;omega)
    change m1 (a+(i-a):ℕ)=false at z;rwa [Nat.add_sub_of_le lo] at z

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.search_past
#print axioms Paper7.CircuitBlocks.Feedback.Controller.initialized

