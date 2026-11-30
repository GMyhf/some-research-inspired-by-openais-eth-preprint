import Paper7.NormalBarrierSparseWalshCITapeSortPrepare

/-! Stable sorting of an ordinary file of arbitrary short variable-size
key/payload records. The complete sorting machine consumes the runtime
width from that same file and returns standard self-delimiting payloads. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSort
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open TapeRadix (Record_)
theorem clock {D:Decider} {o:Fin D.k} {s y:Input} {t w:ℕ} (run:FileCall.Returns D o s y t w):FileCall.Returns D o s y t t:=
  FileCall.from_clock D o s y t ⟨run.1,run.2.1,run.2.2.1⟩
theorem sort_size (k:ℕ) (rs:List Record_) (eq_:∀r∈rs,r.1.length=k):
    (TapeRadix.file (TapeRadix.order rs k)).length=(TapeRadix.file rs).length := by
  rw [←TapeRadix.sorted k rs eq_]
  clear eq_
  induction k with | zero=>rfl | succ k ih=>rw [TapeRadix.passes,TapeRadix.pass_size,ih]

def output (k:ℕ) (rs:List Record_):=Scratch.Map.records ((TapeRadix.order rs k).map Prod.snd)

theorem sorted : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(k M:ℕ) (rs:List Record_),
    k≤M→(∀r∈rs,r.1.length=k ∧ r.2.length≤M)→
    let x:=TapeFold.file setup k rs
    let l:=(TapeRadix.file rs).length
    ∃t≤(l+k+1)*(A*(M+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word (output k rs)) t t := by
  obtain ⟨P,i,A,e,prepare⟩:=physical
  obtain ⟨F,j,B,filter⟩:=SortedRows.physical
  let R:=RadixInput.realMachine;let a:=RadixInput.outTape
  let S:=call P i R
  let h:=slot i a
  have poly:PolyBound (fun M=>A*(M+1)^e+(9*M+40)+(2*B)+2):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,rate⟩:=poly
  refine ⟨call S h F,slot h j,C,c,?_⟩
  intro k M rs width rows
  let l:=(TapeRadix.file rs).length
  let y:=TapeRadix.order rs k
  let s:=TapeFold.file setup k rs
  have unif:∀r∈rs,r.1.length=k:=fun r h=>(rows r h).1
  have fits:∀r∈rs,r.1.length≤M ∧ r.2.length≤M:=fun r h=>⟨(unif r h).le.trans width,(rows r h).2⟩
  obtain ⟨t,pt,st⟩:=prepare k M rs width fits
  obtain ⟨u,pu,su⟩:=RadixInput.packed_sort k rs unif
  obtain ⟨v,pv,sv⟩:=filter y
  obtain ⟨w,pw,sw⟩:=FileCall.executed P i R a _ _ _ t u _ _ st su
  obtain ⟨z,pz,sz⟩:=FileCall.executed S h F j _ _ _ w v _ _ sw sv
  change u≤RadixInput.costAll k l at pu
  have native_ (k n:ℕ):RadixInput.costAll k n≤(n+k+1)*(9*k+40):=by
    dsimp only [RadixInput.costAll,RadixInput.cost,RadixInput.sortedCost];nlinarith [Nat.zero_le (k*k)]
  have rt:=pu.trans ((native_ k l).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 9 width) 40)))
  have len:(RadixInput.packed (TapeRadix.file y)).length=2*l:=by rw [packed_size,sort_size k rs unif]
  change v≤((RadixInput.packed (TapeRadix.file y)).length+1)*B at pv
  rw [len] at pv
  have vt:v≤(l+k+1)*(2*B):=pv.trans (by rw [←Nat.mul_assoc];apply Nat.mul_le_mul_right;omega)
  change t≤(l+k+1)*(A*(M+1)^e) at pt
  refine ⟨z,le_trans ?_ (Nat.mul_le_mul_left (l+k+1) (rate M)),clock sz⟩
  change z≤(l+k+1)*(A*(M+1)^e+(9*M+40)+2*B+2)
  rw [Nat.mul_add (l+k+1) _ 2,Nat.mul_add (l+k+1) _ (2*B),Nat.mul_add (l+k+1) _ (9*M+40)]
  omega

end Paper7.NormalBarrier.SparseWalshCI.TapeSort
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSort.sorted

