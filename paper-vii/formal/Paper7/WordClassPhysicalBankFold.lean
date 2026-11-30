import Paper7.WordClassPhysicalRow

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def capacity (P:ℕ) (d:OpRow):=arity (tag d.opcode) (min d.width P) (min d.targetWidth P)
def extent (P n:ℕ) (ds:List OpRow):=n+(ds.map (capacity P)).sum

theorem evaluated_slots (P:ℕ) (v:Values) (ds:List OpRow) : (evaluateRows P ds v).slots=extent P v.slots ds := by
  induction ds generalizing v with
  | nil=>simp [evaluateRows,extent]
  | cons d ds ih=>
    change (evaluateRows P ds (executeRow P v d)).slots=_
    rw [ih];simp [extent,capacity,executeRow,Nat.add_assoc]

theorem extent_bound (P n:ℕ) (ds:List OpRow) : extent P n ds≤n+ds.length*(2*P+1) := by
  induction ds with
  | nil=>simp [extent]
  | cons d ds ih=>
    have fee:=arity_bound (tag d.opcode) (min d.width P) (min d.targetWidth P) P (min_le_right ..) (min_le_right ..)
    simp only [extent,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    dsimp only [capacity]
    omega

def instructionList (P n:ℕ) (pos:0<n) (ds:List OpRow) := List.ofFn (fun j:Fin ds.length=>
  rowRecord P (extent P n (ds.take j.val)) (Nat.add_pos_left pos _) ds[j])

structure Sweep where
  P : ℕ
  v : Values
  ds : List OpRow

namespace Sweep

def instructions (s:Sweep):=instructionList s.P s.v.slots s.v.nonempty s.ds
def part (s:Sweep) (j:ℕ):=evaluateRows s.P (s.ds.take j) s.v
def state (s:Sweep) (j:ℕ):=pair (tally s.P) (values (part s j))

theorem step (s:Sweep) (j:Fin s.ds.length):part s (j.val+1)=executeRow s.P (part s j) s.ds[j] := by
  simp only [part,evaluateRows,List.take_succ_eq_append_getElem j.isLt,List.foldl_append,List.foldl_cons,List.foldl_nil,Fin.getElem_fin]

def point (p:FoldFiles.Live instructions) : Call :=
  ⟨p.1.P,part p.1 p.2.val,p.1.ds[p.2.val]'(by simpa [instructions,instructionList] using p.2.isLt)⟩

theorem record_at (p:FoldFiles.Live instructions) :
    (instructions p.1)[p.2.val]=rowRecord p.1.P (point p).state.slots (point p).state.nonempty (point p).row := by
  simp only [instructions,instructionList,List.getElem_ofFn,point,part,evaluated_slots,Fin.getElem_fin]

theorem next : Computes (FoldFiles.ask instructions state) (FoldFiles.got instructions state) := by
  let src:=FoldFiles.ask instructions state
  have packed:Prints src (Call.source ∘ point):=
    ((copy src).first.both (copy src).second.second).congr (fun p=>by
      change pair ((instructions p.1)[p.2.val]) _=_
      rw [record_at];rfl)
  have finish:=packed.then_ (pushed.reindex point)
  apply ((copy src).second.first.both finish).computes.congr
  intro p
  change pair _ (values (executeRow p.1.P (part p.1 p.2.val) _))=pair _ (values (part p.1 (p.2.val+1)))
  rw [step p.1 ⟨p.2.val,by simpa [instructions,instructionList] using p.2.isLt⟩];rfl

theorem short (s:Sweep) (j:ℕ) (_limit:j≤(instructions s).length) :
    (state s j).length≤5*((FoldFiles.base instructions state s).length+1)^2 := by
  have len:(instructions s).length=s.ds.length:=by simp [instructions,instructionList]
  have count:=FoldFiles.length_ (instructions s)
  have bound:=extent_bound s.P s.v.slots (s.ds.take j)
  have sub:(s.ds.take j).length≤s.ds.length:=by simp
  have h:=Nat.mul_le_mul_right (2*s.P+1) sub
  let N:=(FoldFiles.base instructions state s).length
  have cap : N=2*(FoldFiles.frames (instructions s)).length+1+(2*s.P+s.v.slots+1) := by
    simp [N,FoldFiles.base,state,NativeDfsLeaf.Product.pair_size,values,tally,part,evaluateRows]
    omega
  have cp:s.P≤N:=by omega
  have cn:s.v.slots≤N:=by omega
  have cd:s.ds.length≤N:=by omega
  have bil:=Nat.mul_le_mul cd (show 2*s.P+1≤2*N+1 by omega)
  change (state s j).length≤5*(N+1)^2
  simp only [state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,values,List.length_ofFn,part,evaluated_slots]
  nlinarith [Nat.zero_le (N*N)]

theorem run : Prints (FoldFiles.base instructions state) (fun s=>values (evaluateRows s.P s.ds s.v)) := by
  have go:=Capped.totalize (FoldFiles.polynomial instructions state next 5 2 short)
  apply go.second.congr
  intro s
  simp [instructions,instructionList,part]

end Sweep
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.Sweep.run
