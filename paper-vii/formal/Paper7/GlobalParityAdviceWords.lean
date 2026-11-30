import Paper7.GlobalParityMomentPrepare
import Paper7.GlobalParityTrialBytes
import Paper7.NativePhysicalStreamFile
import Paper7.NativeDfsFileArguments

/-! Store the common advice as a single flat bit string. Each advice
row consists of the point followed by its dual coefficients. The
ordinary slice reader generates its offset and copies the entire row. -/
noncomputable section
namespace Paper7.GlobalParityAdvice
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialBytes
open NativeBinary NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def flat {i:ℕ} (r:Fin k→RawPair i):Word:=List.ofFn (fun j:Fin (k*(2*width i))=>
  let p:Fin k×Fin (2*width i):=finProdFinEquiv.symm j
  (block (r p.1)).get (Fin.cast (block_length (r p.1)).symm p.2))
theorem flat_length {i:ℕ} (r:Fin k→RawPair i):(flat r).length=k*(2*width i):=List.length_ofFn
theorem part {i:ℕ} (r:Fin k→RawPair i) (j:Fin k):
    view (memory (flat r)) (j.val*(2*width i)) (2*width i)=block (r j):=by
  rw [view_ofFn];rw [←List.ofFn_get (block (r j))]
  apply List.ext_getElem
  · simp only [List.length_ofFn,block_length]
  · intro t left right;rw [List.getElem_ofFn,List.getElem_ofFn]
    have ht:t<2*width i:=by simpa only [List.length_ofFn] using left
    let a:Fin (2*width i):=⟨t,ht⟩;let id:=finProdFinEquiv (j,a)
    have num:id.val=j.val*(2*width i)+t:=by simp [id,finProdFinEquiv,a,Nat.mul_comm,Nat.add_comm]
    rw [←num,memory_at _ ⟨id.val,by rw [flat_length];exact id.isLt⟩]
    simp only [flat,List.get_eq_getElem,List.getElem_ofFn]
    change (block (r (finProdFinEquiv.symm id).1))[(finProdFinEquiv.symm id).2.val]'(by rw [block_length];exact (finProdFinEquiv.symm id).2.isLt)=_
    rw [show finProdFinEquiv.symm id=(j,a) from finProdFinEquiv.symm_apply_apply _]
theorem read_interval {α:Type} (a:α→Word) (lo n:α→ℕ) (x:α→Word)
    (lo_:Prints a (fun z=>tally (lo z))) (n_:Prints a (fun z=>tally (n z))) (data:Prints a x):
    Prints a (fun z=>view (memory (x z)) (lo z) (n z)):=by
  let v:=fun z=>![lo z,n z]
  let lim:Term 2:=(Term.var 1).plus (.constant 1);let cap:Term 2:=(Term.var 0).plus (.var 1)
  have raw:Prints a (fun z=>Fields.bits (RawFamily.binarySource (by decide:2≤252) (v z) (x z))):=by
    apply Files.frame a _ v _ _ data;intro t;fin_cases t;exact lo_;exact n_
  obtain ⟨D,o,b,C,e,clk,out⟩:=physical (by decide:2≤252) .empty (interval (.var 0) (.var 1)) lim cap
  apply raw.raw clk;intro z
  have eq:=out (v z) (x z) (Nat.zero_lt_succ _)
  refine eq.trans ?_
  change text_ (n z+1) (memory (x z)) (lo z+n z) (interval (.var 0) (.var 1)) (v z)=_
  exact interval_ _ _ _ _ _ _ (Nat.le_succ _) le_rfl
#print axioms read_interval
end Paper7.GlobalParityAdvice
end
