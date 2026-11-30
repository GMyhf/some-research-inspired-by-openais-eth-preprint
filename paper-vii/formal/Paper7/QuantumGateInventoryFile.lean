import Paper7.QuantumMeasuredParameters
import Paper7.QuantumGateDimensions
import Paper7.NativePhysicalStreamMap

/-! Print both the exact chronological instruction count and the
original H/CH denominator exponent from the complete gate stream.
Only the actual source bits and their original length are read. -/
noncomputable section
namespace Paper7.QuantumGateInventory
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateFlags QuantumEndpointBank
open NativePhysicalSlots.Stream NativeBinary PermissionExposedShiftMachine PermissionExposedCompactRank
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public PermissionBareRecordRelation
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def pos (L j:Term k):Term k:=cellT (PermissionBarePrefixMachine.gridA L L) (PermissionBarePrefixMachine.wide L) L j
def pick:Rel 2:=.and (.pure_ (PermissionBarePhysicalField.less index (QuantumEndpointScan.inc lengthT.up))) (.read (pos lengthT.up index))
def plan:Plan 1:=select_ pick (many index true)
def cap:Term 1:=lengthT.plus (.constant 2)
theorem at_ (L j:Term k) (v:Fin k→ℕ):(pos L j).eval v=atCount (L.eval v) (L.eval v) (j.eval v):=by
  rw [pos,located];simp only [atCount,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.wide,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.base,Term.plus,Term.eval,Bin.eval,two_mul]
theorem rank_small (b:ℕ→Bool) (n:ℕ):rank b n≤n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [PermissionExposedCompactRank.step];cases b n <;>simp <;>omega
theorem original (keys:List ℕ) (gs:List (Gate n)) (x z:Basis n):
    let xs:=write gs x z;let l:=xs.length;let u:=fun _:Fin 1=>l;let m:=rows 0 (memory xs) ((ranking keys).rows u)
    text_ (cap.eval u) m (boundary.eval u) plan u=tally (rank (flag keys gs) l):=by
  let xs:=write gs x z;let l:=xs.length;let u:=fun _:Fin 1=>l;let m:=rows 0 (memory xs) ((ranking keys).rows u)
  let a:=rank (flag keys gs) l;let C:=boundary.eval u;let U:=cap.eval u
  have lim:U=l+2:=rfl;have small:a≤l:=rank_small .. 
  have only_ (j:ℕ) (_:j<U):pick.holds (extend u j) m C↔j=a:=by
    let v:=extend u j;have lx:lengthT.up.eval v=l:=(Term.lifted ..).trans rfl;have idx:index.eval v=j:=index_value ..
    change ((PermissionBarePhysicalField.less index _).holds v ∧ (_<C∧m _=true))↔_
    rw [PermissionBarePhysicalField.less_,idx,at_,lx,idx,show (QuantumEndpointScan.inc lengthT.up).eval v=l+1 from congrArg (·+1) lx]
    by_cases h:j≤l
    · rw [and_iff_right (Nat.lt_succ_of_le h),and_iff_right (QuantumEndpointBank.covered l l j le_rfl h)]
      have eq:m (atCount l l j)=decide (j=a):=counted keys gs x z l j le_rfl h
      rw [eq,decide_eq_true_eq]
    · simp only [Nat.lt_succ_iff,h,false_and];exact (iff_false_intro (by omega)).symm
  dsimp only;rw [plan,selected_ _ _ _ _ _ a _ (by omega) only_,many_ _ _ _ _ _ _ (by rw [index_value];omega),index_value];rfl
abbrev Q:=QuantumMeasuredParameters.Input
def raw (i:Q):=write i.gs i.x i.z
theorem count_ (keys:List ℕ):Prints raw (fun i=>tally (rank (flag keys i.gs) (raw i).length)):=by
  obtain ⟨D,o,f,A,e,clk,out⟩:=CircuitBlocks.Boundary.Emit.plain_plan (ranking keys) plan cap boundary
  refine ⟨D,o,f,A,e,clk,?_⟩;intro i
  have h:=out (Fields.word (raw i)) (show 0<(raw i).length+2 by omega)
  simp only [Fields.bits_word] at h;exact (Fields.word_bits _).symm.trans (congrArg Fields.word (h.trans (original keys i.gs i.x i.z)))
theorem occurrences:Prints raw (fun i=>tally i.gs.length) ∧ Prints raw (fun i=>tally (denom i.gs)):=by
  let keys:=List.range 12
  have all_ {n:ℕ} (g:Gate n):(decide (tag g∈keys)).toNat=1:=by
    cases g with | single i g=>cases g <;>rfl | double i j h g=>cases g <;>rfl
  constructor
  · apply (count_ keys).congr;intro i;have n:i.gs.length≤(raw i).length:=(QuantumMatrixPass.bounds i.gs i.x i.z).2
    rw [prefixes keys i.gs (fun _=>1) all_ (raw i).length,List.take_of_length_le n]
    simp
  · apply (count_ denomKeys).congr;intro i;have n:i.gs.length≤(raw i).length:=(QuantumMatrixPass.bounds i.gs i.x i.z).2
    rw [prefixes denomKeys i.gs QuantumCircuit.number (fun g=>(kinds g).2) (raw i).length,List.take_of_length_le n,denom]
#print axioms occurrences
end Paper7.QuantumGateInventory
end
