import Paper7.GlobalLayoutCompleteFile
import Paper7.WordClassAdvice

/-! The charged input contains only an explicit chart, separated points,
sample coordinates and ordinary row fields. Expanding these public
records has polynomial size, including the copied multiplication tables. -/
noncomputable section
namespace Paper7.GlobalLayout.FileBudget
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin NativeDfsOrigin.Table NativeDfsLagrange
open NativeBinary NativeJetStore NativeOrder PermissionCoordinateInput CircuitLanguages WordSimulation.MultiTape
open CounterCode.Stmt.Emitter NormalBarrier.QuotientRecovery WordClass.Advice
open scoped Classical BigOperators
set_option maxHeartbeats 750000

theorem header {k:ℕ} (ns:Fin k→ℕ) (L:ℕ) (cap:∀j,ns j≤L) (n:ℕ) (hk:n≤k):
    (RawFamily.header ns n hk).length≤n*L:=by
  induction n with
  | zero=>simp [RawFamily.header]
  | succ n ih=>
    simp only [RawFamily.header,List.length_append,List.length_replicate]
    rw [Nat.succ_mul];exact Nat.add_le_add (ih (by omega)) (cap _)

theorem raw {k:ℕ} (hk:k≤252) (ns:Fin k→ℕ) (xs:List Bool) (L:ℕ) (cap:∀j,ns j≤L):
    (rawSource hk ns xs).length≤(k*L+xs.length+1)*8:=by
  have h:=header ns L cap k le_rfl
  simp only [rawSource,Fields.bits,List.length_ofFn,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,
    List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem payload (p:PointRead.Job):
    (PointRead.body p).length=p.w*((p.n+1)*(p.n+1)*(p.n+1))+
      p.w*(p.ell*(p.n+1))*(2+p.N+p.N):=by
  unfold PointRead.body PointsFile.source
  rw [List.length_append,vector_length]
  have h:((PermissionCoordinateInput.table p.w (p.n+1)
      (PermissionJetRingRegisters.table (n:=p.n) p.f p.w))).length=(p.n+1)* (p.n+1)*(p.n+1)*p.w:=bytes ..
  rw [h];unfold NativeJetStore.size base;ring

def localCost (L:ℕ):=L*(L*L*L)+L*(L*L)*(2+L+L)
def rowCost (L:ℕ):=2*((11*L+1)*8)+(5*L+localCost L+1)*8+1
def bound (L:ℕ):=2*((7*L+1)*8)+L*(2*rowCost L+1)+1

theorem local_bound (p:PointRead.Job) (L:ℕ) (ident:p.n+1≤L) (dims:∀i,PointRead.dims p i≤L):
    (PointRead.file p).length≤(5*L+localCost L+1)*8:=by
  apply (raw _ _ _ L dims).trans
  rw [payload]
  have w:p.w≤L:=dims 0;have e:p.ell≤L:=dims 1;have n:p.N≤L:=dims 3
  have h:p.w*((p.n+1)*(p.n+1)*(p.n+1))≤L*(L*L*L):=
    Nat.mul_le_mul w (Nat.mul_le_mul (Nat.mul_le_mul ident ident) ident)
  have k:p.w*(p.ell*(p.n+1))*(2+p.N+p.N)≤L*(L*L)*(2+L+L):=
    Nat.mul_le_mul (Nat.mul_le_mul w (Nat.mul_le_mul e ident)) (by omega)
  unfold localCost;omega

theorem total (a:Words.Instance) (L:ℕ) (labels:∀i,(CompleteFile.parent a).params i≤L)
    (rows:(CompleteFile.jobs a).length≤L) (costs:∀r∈CompleteFile.jobs a,(∀i,r.params i≤L) ∧
      r.local_.n+1≤L ∧ ∀i,PointRead.dims r.local_ i≤L):(CompleteFile.file a).length≤bound L:=by
  have par:=raw (by decide:7≤252) (CompleteFile.parent a).params [] L labels
  have stack:=frames_small ((CompleteFile.jobs a).map CompleteFile.request) (rowCost L) (by
    intro q hq;obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hq
    obtain ⟨fields,ident,dims⟩:=costs r hr
    have hd:=raw (by decide:11≤252) r.params [] L fields
    have bd:=local_bound r.local_ L ident dims
    simp only [List.length_nil,Nat.add_zero] at hd
    rw [CompleteFile.request,NativeDfsLeaf.Product.pair_size]
    change 2*(rawSource (by decide:11≤252) r.params []).length+_+1≤_
    unfold rowCost;omega)
  simp only [List.length_nil,Nat.add_zero] at par
  simp only [List.length_map] at stack
  change (pair (CompleteFile.parent a).source (FoldFiles.frames ((CompleteFile.jobs a).map CompleteFile.request))).length≤_
  rw [NativeDfsLeaf.Product.pair_size]
  have rs:=Nat.mul_le_mul_right (2*rowCost L+1) rows
  unfold Parent.source at *;unfold bound;omega

theorem polynomial:ReductionLanguages.PolyBound bound:=by
  unfold bound rowCost localCost
  repeat' first|exact ReductionLanguages.PolyBound.identity|apply ReductionLanguages.PolyBound.constant|
    apply ReductionLanguages.PolyBound.add|apply ReductionLanguages.PolyBound.mul
end Paper7.GlobalLayout.FileBudget
#print axioms Paper7.GlobalLayout.FileBudget.total
#print axioms Paper7.GlobalLayout.FileBudget.polynomial
