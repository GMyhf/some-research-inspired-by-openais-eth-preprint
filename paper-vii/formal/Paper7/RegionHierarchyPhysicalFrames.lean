import Paper7.RegionHierarchyPhysicalTrace
import Paper7.RegionHierarchyRate

namespace Paper7.RegionHierarchy
open WordSimulation.MultiTape ReductionCalls
variable {D:Diagram n} {a:Fin n→ℕ} {P:Code D a S} {M:Machine q k B}

structure Housing (P:Code D a S) (M:Machine q k B) (C:Type) where
  pack:C→S→Config q k B
  push:(v:Fin n)→Interface a v→C→S→Request D a v→C
  base:C→ℕ
  frame:(v:Fin n)→Interface a v→ℕ

def Housing.start_ (H:Housing P M C) (v:Fin n) (x:Interface a v) (c:C):=H.pack c (start (P.body v x))
def Housing.end_ (H:Housing P M C) (v:Fin n) (x:Interface a v) (c:C):=H.pack c (finish P.answer (P.body v x))

/-- Local compilation conditions are genuine individual machine transitions.
The call clause has no hypothesis about the time or result of its subrun. -/
def Housing.Linked (H:Housing P M C) (v:Fin n) (x:Interface a v) (c:C):Plan S (Request D a v) (List Bool) (List Bool)→Prop
  | .done state _=>Inside (H.base c+H.frame v x) (H.pack c state)
  | .localStep state next=>Inside (H.base c+H.frame v x) (H.pack c state) ∧
     step M (H.pack c state)=H.pack c (start next) ∧ H.Linked v x c next
  | .call state j resume=>
    let cc:=H.push v x c state j;let next:=resume (P.answer j)
    Inside (H.base c+H.frame v x) (H.pack c state) ∧ H.base cc≤H.base c+H.frame v x ∧
    step M (H.pack c state)=H.start_ j.dst j.bits cc ∧
    step M (H.end_ j.dst j.bits cc)=H.pack c (start next) ∧ H.Linked v x c next

def ticks (P:Code D a S) {v:Fin n} (r:Plan S (Request D a v) (List Bool) (List Bool)):ℕ:=
  let qs:=queries P.answer r;localWork P.answer r+2*qs.length+(qs.map (fun j=>P.fee j.dst j.bits)).sum

theorem HostingPlan (H:Housing P M C) (v:Fin n) (x:Interface a v) (c:C) (r:Plan S (Request D a v) (List Bool) (List Bool))
    (bound:ℕ) (ok:H.Linked v x c r) (room:H.base c+H.frame v x≤bound)
    (callee:∀state j,j∈queries P.answer r → H.base (H.push v x c state j)≤H.base c+H.frame v x →
      let cc:=H.push v x c state j;Slice M bound (H.start_ j.dst j.bits cc) (H.end_ j.dst j.bits cc) (P.fee j.dst j.bits)):
    Slice M bound (H.pack c (start r)) (H.pack c (finish P.answer r)) (ticks P r):=by
  induction r with
  | done state value=>exact Slice.zero (ok.enlarge room)
  | localStep state r ih=>
    obtain ⟨safe,edge,tail⟩:=ok
    have s:=Slice.before (safe.enlarge room) edge (ih tail callee)
    have clock:ticks P (.localStep state r)=ticks P r+1:=by simp only [ticks,localWork,queries];omega
    rw [clock];exact s
  | call state j resume ih=>
    obtain ⟨safe,cc,enter,leave,rest⟩:=ok
    let tail:=resume (P.answer j);let cost:=P.fee j.dst j.bits
    have body:=callee state j (List.mem_cons_self ..) cc
    have end_:=ih (P.answer j) rest (fun st jj h le=>callee st jj (List.mem_cons_of_mem _ h) le)
    have path:=Slice.before (safe.enlarge room) enter (body.then_ (Slice.before body.last leave end_))
    have clock:ticks P (.call state j resume)=(cost+(ticks P tail+1))+1:=by
      simp only [ticks,queries,localWork,List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one,tail,cost];omega
    rw [clock];exact path

theorem Housing.run (H:Housing P M C) (linked:∀v x c,H.Linked v x c (P.body v x)) (v:Fin n) (x:Interface a v) (c:C):
    Slice M (H.base c+P.space H.frame v x) (H.start_ v x c) (H.end_ v x c) (P.fee v x):=by
  generalize eq:v.val=j
  induction j using Nat.strong_induction_on generalizing v c with
  | h j ih=>
    let qs:=queries P.answer (P.body v x)
    let maxChild:=largest (fun z:Request D a v=>P.space H.frame z.dst z.bits) qs
    have space_:P.space H.frame v x=H.frame v x+maxChild:=by conv_lhs=>rw [Code.space]
    have count:P.fee v x=ticks P (P.body v x):=by
      conv_lhs=>rw [Code.fee]
      rfl
    rw [count,space_];apply HostingPlan H v x c (P.body v x) _ (linked v x c) (by omega)
    intro state z mem_ le;let cc:=H.push v x c state z
    have inner:=ih z.dst.val (eq ▸ D.earlier _ _ z.edge) z.dst z.bits cc rfl
    have cap:P.space H.frame z.dst z.bits≤maxChild:=largest_dominates (fun t:Request D a v=>P.space H.frame t.dst t.bits) mem_
    exact inner.weaken (by change H.base cc≤H.base c+H.frame v x at le;omega)

end Paper7.RegionHierarchy
#print axioms Paper7.RegionHierarchy.Housing.run

