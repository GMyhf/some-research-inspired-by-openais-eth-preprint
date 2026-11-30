import Paper7.NormalBarrierTracePhysicalAllSlices

/-! Scale the strict-majority slice count by 2^w/2^k on the actual file
by aligned bit reads. Both shifts, including k>w, use the same circuit.
The output has w+1 occupied cells and can represent the full cube. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting.Scale
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile NativeBinary PermissionBareRecordRelation
open PermissionBarePhysicalField QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local instance] Classical.propDecidable
def dims (k w:ℕ):Fin 2→ℕ:=![k,w]
def K:Term 2:=.var 0
def W:Term 2:=.var 1
def dest:Term 2:=K.plus (.constant 1)
def count:Term 2:=W.plus (.constant 1)
def shift:Term 3:=K.up.plus index
def address:Term 3:=shift.minus W.up
def wanted:Rel 3:=.and (.pure_ (less W.up (shift.plus (.constant 1)))) (.read address)
def code:Family 2:=NativeGraphCounter.fill count dest dest wanted

def number (k w n:ℕ):=n*2^w/2^k
theorem bit_ (k w n i:ℕ):(number k w n).testBit i=(decide (w≤k+i) && n.testBit (k+i-w)):=by
  rw [number,←Nat.shiftLeft_eq,←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]
theorem word_ (k w n:ℕ) (bound:n≤2^k):
    let v:=dims k w;let m:=memory (mask (k+1) n)
    view (rows 0 m (code.rows v)) (k+1) (w+1)=mask (w+1) (number k w n):=by
  let v:=dims k w;let m:=memory (mask (k+1) n)
  have data:view m 0 (k+1)=mask (k+1) n:=by simpa only [size] using memory_view (mask (k+1) n)
  have emit:=NativeGraphCounter.filled count dest dest wanted v m le_rfl
  apply (bit_view ..).mpr;intro i
  have position:i.val<count.eval v:=i.isLt
  have row:=emit.2 i.val position
  apply row.trans;apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,bit_,Bool.and_eq_true,decide_eq_true_eq]
  let u:=extend v i.val
  have index_:shift.eval u=k+i.val:=by change K.up.eval (extend v i.val)+index.eval (extend v i.val)=_;rw [Term.lifted,index_value];rfl
  have w_:W.up.eval u=w:=Term.lifted .. 
  have addr:address.eval u=k+i.val-w:=by change shift.eval u-W.up.eval u=_;rw [index_,w_]
  change (less W.up (shift.plus (.constant 1))).holds u ∧ address.eval u<k+1 ∧ m (address.eval u)=true ↔ _
  rw [less_,addr,w_,show (shift.plus (.constant 1)).eval u=k+i.val+1 from congrArg (·+1) index_]
  constructor
  · rintro ⟨h,fits,bit⟩
    have got: m (k+i.val-w:ℕ)=n.testBit (k+i.val-w):=by simpa only [Nat.zero_add] using (bit_view m 0 (k+1) n).mp data ⟨_,fits⟩
    exact ⟨by omega,got.symm.trans bit⟩
  · rintro ⟨h,bit⟩
    have fits:k+i.val-w<k+1:=by
      by_contra! high
      have p:n<2^(k+1):=by
        rw [pow_succ]
        have pos:0<(2:ℕ)^k:=by positivity
        omega
      have no:=Nat.testBit_lt_two_pow (p.trans_le (Nat.pow_le_pow_right (by decide) high))
      rw [bit] at no;contradiction
    have got: m (k+i.val-w:ℕ)=n.testBit (k+i.val-w):=by simpa only [Nat.zero_add] using (bit_view m 0 (k+1) n).mp data ⟨_,fits⟩
    exact ⟨by omega,fits,got.trans bit⟩
theorem file {α:Type} {s:α→Word} (k w n:α→ℕ) (bound:∀x,n x≤2^k x)
    (degree:Prints s (fun x=>tally (k x))) (width:Prints s (fun x=>tally (w x)))
    (bits:Prints s (fun x=>mask (k x+1) (n x))):Prints s (fun x=>mask (w x+1) (number (k x) (w x) (n x))):=by
  let v:=fun x=>dims (k x) (w x);let data:=fun x=>mask (k x+1) (n x)
  have fields (i:Fin 2):Prints s (fun x=>tally (v x i)):=by fin_cases i <;>first|exact degree|exact width
  have req:=Files.frame s (by decide:2≤252) v data fields bits
  obtain ⟨D,o,F,A,e,clock,record⟩:=PermissionExposedSliceFile.ordinary code (by decide:2≤252) dest count
  apply req.raw clock;intro x;exact (record (v x) (data x)).trans (word_ _ _ _ (bound x))
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting.Scale
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.Scale.file

