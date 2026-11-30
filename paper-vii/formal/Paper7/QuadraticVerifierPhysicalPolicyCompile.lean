import Paper7.QuadraticVerifierPhysicalPolicySource
import Paper7.QuadraticVerifierPhysicalPolicyOutput

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def slots (N : Term k):=(plus1 N).times N
def saved (N : Term k):=plus1 N
def guardAt (N : Term k):=(saved N).plus ((slots N).plus (slots N))
def workAt (N : Term k):=plus1 (guardAt N)
def sourceStep (N W G B : Term k):Family k:=kernel N W G B (address W B) (workAt N)
def rendering (N W G B : Term k):Family k:=
  let f:=workAt N
  paint G B (sizeOf N W) (src W) f (demandAt G f) (numberAt G f) N (finalAt G B f)
def run (N W G B : Term k):Family k:=
  .seq (sourceStep N W G B) (.seq (rendering N W G B) (capture (slots N) ((plus1 G).times N) (finalAt G B (workAt N)) (saved N)))

theorem common_values (N : Term k) (v : Fin k→ℕ):
    (saved N).eval v=N.eval v+1 ∧ (slots N).eval v=(N.eval v+1)*N.eval v ∧
    (guardAt N).eval v=(saved N).eval v+2*(slots N).eval v ∧ (workAt N).eval v=(guardAt N).eval v+1:=by
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [slots,Term.times_value];rfl
  · change _+((slots N).eval v+(slots N).eval v)=_;rw [Nat.two_mul]

theorem storage (G B F : Term k) (v : Fin k→ℕ) (size:G.eval v=g):
    let h:=(demandAt G F).eval v;let a:=(numberAt G F).eval v;let d:=(finalAt G B F).eval v
    F.eval v+g≤d ∧ h+g*g≤d ∧ a+g*B.eval v=d:=by
  dsimp only;unfold finalAt numberAt demandAt edgeAt
  simp only [plus1,Term.plus,Term.eval,Bin.eval,Term.times_value,size];constructor
  · exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
  · constructor
    · have h:g*g≤(g+1)*g:=Nat.mul_le_mul_right g (Nat.le_succ g);omega
    · trivial

theorem run_result (N W G B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (p : Program (Gate (Fin w)) g) (o : Fin g)
    (len:N.eval v=(bare p o).prefix_) (names:(bare p o).Named (W.eval v) (G.eval v) 0 (B.eval v)) (old:(bare p o).Original m):
    let out:=rows 0 m ((run N W G B).rows v)
    textAt out ((saved N).eval v) ((slots N).eval v)=(marked p o).spelling ∧ agree (N.eval v) out m:=by
  let F:=workAt N;let H:=demandAt G F;let A:=numberAt G F;let D:=finalAt G B F;let xs:=Code.write (circuit p o)
  obtain ⟨sw,sN,numbers,tableEnd,bhigh,code,raw⟩:=raw_layout N W G B v m p o len names old
  obtain ⟨wi,size,_,B_⟩:=names
  obtain ⟨saved_,slots_,tag_,high⟩:=common_values N v;have nfit:N.eval v≤F.eval v:=by change N.eval v≤(workAt N).eval v;omega
  obtain ⟨flagEnd,demandEnd,numberEnd⟩:=storage G B F v size
  have edge:N.eval v≤D.eval v:=by exact nfit.trans ((Nat.le_add_right _ g).trans flagEnd)
  have pos:0<B.eval v:=B_ ▸ Nat.zero_lt_succ _
  have cap:w+g≤2^B.eval v:=by rw [B_];have h:=Code.room w g;omega
  let m1:=rows 0 m ((sourceStep N W G B).rows v);let m2:=rows 0 m1 ((rendering N W G B).rows v)
  obtain ⟨ready,keep⟩:=kernel_value N W G B (address W B) F v m p wi size cap pos numbers tableEnd nfit raw
  have xs1:NativeBinary.view m1 ((src W).eval v) xs.length=xs:=(view_stable _ _ _ _ _ keep (sN.le.trans nfit)).trans code
  obtain ⟨cells_,same⟩:=painted G B (sizeOf N W) (src W) F H A N D v m1 p xs size sw
    (sN.le.trans edge) flagEnd demandEnd numberEnd.le xs1 ready
  have file_:=sheet_file m2 (D.eval v) (N.eval v) (B.eval v) xs (SelectedPolicy.cut p) ((Nat.le_add_left _ _).trans sN.le) bhigh cells_
  have enough:((plus1 G).times N).eval v≤(slots N).eval v:=by rw [Term.times_value,slots_];apply Nat.mul_le_mul_right;change G.eval v+1≤N.eval v+1;omega
  have below:(saved N).eval v+2*(slots N).eval v≤D.eval v:=by rw [←tag_];apply (Nat.le_succ _).trans;change (workAt N).eval v≤D.eval v;exact (Nat.le_add_right _ g).trans flagEnd
  obtain ⟨copy_,past⟩:=captured (slots N) ((plus1 G).times N) D (saved N) v m2 enough below
  rw [Term.times_value,show (plus1 G).eval v=g+1 from congrArg (·+1) size,file_,B_] at copy_
  simp only [run,Family.rows,rows_append]
  exact ⟨copy_,fun i hi=>(past _ (by rw [saved_];omega)).trans ((same _ (hi.trans_le edge)).trans (keep _ (hi.trans_le nfit)))⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.run_result

