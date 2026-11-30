import Paper7.QuantumKernelWindows
import Paper7.QuantumLocalPreviousBits

/-! Source and target basis bits retain their original positions in the
incidence archive. No basis values arrive as extra local arguments. -/
noncomputable section
namespace Paper7.QuantumKernelRequest
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumLocalArchive
open QuantumEndpointScan NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
theorem source_prefix (q:Query s):agree (length q.i) q.m (memory (raw q.i)):=by
  let l:=length q.i;let R:=ranks q.i;let v:=fun _:Fin 1=>l
  have size:=file_size QuantumEndpointBank.shared QuantumEndpointBank.bound q.i
  change R.length=QuantumEndpointBank.bound.eval v at size
  have room:l≤R.length:=by rw [size];change l≤l+_;omega
  have old:= (QuantumEndpointBank.content q.i.gs q.i.x q.i.z).1
  have file_:agree R.length (memory R) (QuantumEndpointBank.readM q.i.gs q.i.x q.i.z):=by
    rw [size];exact QuantumMatrixPass.cell_file _ _
  intro j hj;have in_:j<R.length:=hj.trans_le room
  have keep:=at_file [] R (q.mask++(q.ports++(matrices q.i++gates q.i))) j in_
  exact (by simpa only [List.nil_append,List.length_nil,Nat.zero_add] using keep :
    q.m j=memory R j).trans ((file_ j in_).trans (old j hj))
def basisAt (out:Bool) (n:ℕ):=if out then 2*n+1 else n+1
theorem original_basis (gs:List (Gate n)) (x z:Basis n) (out:Bool) (i:Fin n):
    let l:=(write gs x z).length;let a:=basisAt out n+i.val
    a<l ∧ memory (write gs x z) (a:ℕ)=(if out then z i else x i):=by
  let pre:=List.replicate n true++[false];let a:=List.ofFn x;let b:=List.ofFn z;let last_:=gs.flatMap record
  have total:(write gs x z).length=3*n+1+gs.length*(4+2*n.size):=length_ ..
  have lp:pre.length=n+1:=by simp [pre]
  cases out with
  | false=>
    have point:=at_file pre a (b++last_) i.val (show i.val<a.length by simpa only [a,List.length_ofFn] using i.isLt)
    rw [lp,memory_at a ⟨i.val,by simpa only [a,List.length_ofFn] using i.isLt⟩] at point
    refine ⟨?_,?_⟩
    · rw [total];change n+1+i.val<_;have h:=i.isLt;omega
    · simpa only [QuantumCircuitFile.write,pre,a,b,last_,basisAt,Bool.false_eq_true,↓reduceIte,List.append_assoc,List.get_eq_getElem,List.getElem_ofFn] using point
  | true=>
    have la:(pre++a).length=2*n+1:=by simp only [List.length_append,lp,a,List.length_ofFn];omega
    have point:=at_file (pre++a) b last_ i.val (show i.val<b.length by simpa only [b,List.length_ofFn] using i.isLt)
    rw [la,memory_at b ⟨i.val,by simpa only [b,List.length_ofFn] using i.isLt⟩] at point
    refine ⟨?_,?_⟩
    · rw [total];change 2*n+1+i.val<_;have h:=i.isLt;omega
    · simpa only [QuantumCircuitFile.write,pre,a,b,last_,basisAt,↓reduceIte,List.append_assoc,List.get_eq_getElem,List.getElem_ofFn] using point
theorem basis (q:Query s) (out:Bool) (i:Fin q.i.n):
    let a:=basisAt out q.i.n+i.val;a<q.medium.length ∧ q.m (a:ℕ)=(if out then q.i.z i else q.i.x i):=by
  obtain ⟨within,value⟩:=original_basis q.i.gs q.i.x q.i.z out i
  have size:=file_size QuantumEndpointBank.shared QuantumEndpointBank.bound q.i
  change (ranks q.i).length=length q.i+_ at size
  change basisAt out q.i.n+i.val<length q.i at within
  refine ⟨?_,((source_prefix q) _ within).trans value⟩
  simp only [Query.medium,List.length_append,size];omega
#print axioms basis
end Paper7.QuantumKernelRequest
end
