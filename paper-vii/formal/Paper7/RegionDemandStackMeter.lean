import Paper7.NativeDfsStackOrdinary
import Paper7.NativeDfsStackSpace
import Paper7.NativeDfsFiniteDispatch
import Paper7.RegionDeploymentMeasured
/-! Whole bare-file execution of a flat stack with a different physical cost
at every event. The sum permits expensive private calculations only at their
actual sites, including when depths and runtimes differ between branches. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.StackMeter
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open NativeDfsControl.Routines CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def atRow:List Response→ℕ→Response
  | [],_=>⟨.complete [],[],[]⟩
  | r::_,0=>r
  | _::rs,j+1=>atRow rs j

theorem exact_row {takes:Word→Event→Prop} {a b:Word} {rs:List Response} (p:StackFile.Path takes a rs b)
    (j:ℕ) (valid:j<rs.length):let r:=atRow rs j
    r∈rs ∧ takes r.caller r.event ∧ wordAt rs b j=StackFile.current r.caller r.prior ∧ wordAt rs b (j+1)=r.out:=by
  induction p generalizing j with
  | empty=>exact False.elim (Nat.not_lt_zero _ valid)
  | step r h tail ih=>
    cases j with
    | zero=>exact ⟨List.mem_cons_self,h,rfl,first_word tail⟩
    | succ j=>
      obtain ⟨mem,act,src,dst⟩:=ih j (Nat.lt_of_succ_lt_succ valid)
      exact ⟨List.mem_cons_of_mem _ mem,act,src,dst⟩

theorem summed (rs:List Response) (g:Response→ℝ):
    (∑j∈Finset.range rs.length,g (atRow rs j))=(rs.map g).sum:=by
  induction rs with
  | nil=>simp
  | cons r rs ih=>
    simp only [List.length_cons,Finset.sum_range_succ',atRow,List.map_cons,List.sum_cons,ih,add_comm]

def time (D:Routine) (W:ℕ) (src:Word) (ev:Event):ℕ:=by
  classical
  exact if h:∃t,D.takes src ev.code t W then Nat.find h else 0

theorem time_le {D:Routine} {W t:ℕ} {src:Word} {ev:Event} (a:D.takes src ev.code t W):time D W src ev≤t:=by
  classical
  unfold time;rw [dif_pos ⟨t,a⟩];exact Nat.find_min' _ a

theorem timed {D:Routine} {W:ℕ} {src:Word} {ev:Event} (a:∃t,D.takes src ev.code t W):D.takes src ev.code (time D W src ev) W:=by
  classical
  unfold time;rw [dif_pos a];exact Nat.find_spec a

def Legal (D:Routine) (M W:ℕ) (src:Word) (ev:Event):Prop:=
  src.length≤M ∧ ev.code.length≤M ∧ ∃t,D.takes src ev.code t W

def bill {takes:Word→Event→Prop} {q y:Word} (D:Routine) (W:ℕ):Evaluation takes q y→ℕ
  | .returned (q:=s) (y:=v) _=>1+time D W s (.complete v)
  | .advanced (q:=s) (next:=v) _ rest=>1+time D W s (.advance v)+bill D W rest
  | .descended (q:=s) (child:=v) (parent:=p) _ child rest=>1+time D W s (.descend v p)+bill D W child+bill D W rest

theorem bill_events {takes:Word→Event→Prop} {q y:Word} (D:Routine) (W:ℕ) (ev:Evaluation takes q y) (prior:List Word):
    ((ev.events prior).map (fun r=>1+time D W r.caller r.event)).sum=bill D W ev:=by
  induction ev generalizing prior with
  | returned=>simp [Evaluation.events,bill]
  | advanced a rest ih=>simp [Evaluation.events,bill,ih]
  | descended a child rest ic ir=>simp [Evaluation.events,bill,ic,ir,add_assoc]

theorem legal_width {D:Routine} {M W:ℕ} {q y:Word} (ev:Evaluation (Legal D M W) q y):ev.width≤M:=by
  induction ev with
  | returned a=>exact max_le a.1 a.2.1
  | advanced a _ ih=>exact max_le (max_le a.1 a.2.1) ih
  | @descended q ch p arg y a _ _ ic ir=>
    have h:=a.2.1
    change (false::true::pair ch p).length≤M at h
    simp only [List.length_cons,NativeDfsLeaf.Product.pair_size] at h
    exact max_le (max_le (max_le a.1 a.2.1) (by omega)) (max_le ic ir)

theorem run (D:Routine):∃Z:Routine,∃A e:ℕ,∀{c y:Word} (M W depth:ℕ) (ev:Evaluation (Legal D M W) c y),
    y.length≤M→ev.depth≤depth→let L:=(depth+1)*(2*M+2);let P:=A*(L+1)^e
    ∃t≤P*(bill D W ev+1),Z.takes c y t (P+16*W):=by
  obtain ⟨F,f,B,b,one⟩:=StackFile.frame D.device D.out
  obtain ⟨Q,q,H,h,loop⟩:=measured_iteration F f
  have ini:Prints id (fun a:Word=>pair a []):=(copy (id:Word→Word)).both (constant id [])
  obtain ⟨Z,z,J,l,load⟩:=forward ini Q q
  let fee:=fun n:ℕ=>B*(2*n+1)^b
  have poly:PolyBound (fun n=>J*(n+1)^l+1+H*(n+1)^h+116*(n+1)+28*fee n+28):=by
    dsimp only [fee]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨Z,z⟩,A,e,?_⟩
  intro c y M W depth ev out depthBound
  let L:=(depth+1)*(2*M+2);let P:=A*(L+1)^e;let C:=fee L;let rs:=ev.events [];let n:=rs.length;let x:=payloadAt rs y
  let g:Response→ℕ:=fun r=>time D W r.caller r.event
  have path:StackFile.Path (Legal D M W) (StackFile.current c []) rs (true::y):=ev.routed []
  have cap:(ev.depth+1)*(2*M+2)≤L:=Nat.mul_le_mul_right _ (Nat.add_le_add_right depthBound 1)
  have size_ (r) (hr:r∈rs):(StackFile.current r.caller r.prior).length≤L ∧ r.event.code.length≤L:=by
    obtain ⟨i,j⟩:=ev.physical_extent M (legal_width ev) r hr;exact ⟨i.trans cap,j.trans cap⟩
  have M0:M≤L:=(show M≤2*M+2 by omega).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ depth))
  have first:x 0=pair c []:=congrArg List.tail (first_word path)
  have end_:x n=y:=congrArg List.tail (last_word rs (true::y))
  have pos:0<n:=by cases ev <;> exact Nat.zero_lt_succ _
  have caps:∀j≤n,(x j).length≤L:=fun j hj=>max_payload path j L hj (out.trans M0) (fun r hr=>(size_ r hr).1)
  let rate:=fun j:ℕ=>((C+g (atRow rs j):ℕ):ℝ)
  have steps (j:ℕ) (hj:j<n):∃t:ℕ,(t:ℝ)≤rate j ∧ FileCall.Returns F f (Fields.word (false::x j))
      (Fields.word (decide (j+1=n)::x (j+1))) t (C+W):=by
    let r:=atRow rs j;obtain ⟨hr,allowed,src,dst⟩:=exact_row path j hj
    have real:=timed allowed.2.2
    obtain ⟨v,hv,ret⟩:=one r (g r) W real
    have sm:=size_ r hr
    have m:B*((StackFile.current r.caller r.prior).length+r.event.code.length+1)^b≤C:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
    have p0:=tagged path j hj.le;rw [decide_eq_false (Nat.ne_of_lt hj)] at p0
    have p1:=tagged path (j+1) hj
    rw [←p0,←p1,src,dst]
    have bound:v≤C+g r:=hv.trans (Nat.add_le_add_right m _)
    exact ⟨v,Nat.cast_le.mpr bound,space_mono ret (Nat.add_le_add_right m _)⟩
  obtain ⟨v,hv,ret⟩:=loop n x L (C+W) rate pos caps steps
  rw [first,end_] at ret
  obtain ⟨u,hu,final⟩:=load c _ v _ ret
  have cap0:=caps 0 (Nat.zero_le n);rw [first,NativeDfsLeaf.Product.pair_size] at cap0
  have cc:c.length≤L:=by omega
  have cs:J*(c.length+1)^l≤J*(L+1)^l:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cc 1) _)
  have paid:J*(L+1)^l+1+H*(L+1)^h+116*(L+1)+28*C+28≤P:=pay L
  have line (r:Response):((116*(L+1):ℕ):ℝ)+28*((C+g r:ℕ):ℝ)≤(P:ℝ)*((1+g r:ℕ):ℝ):=by
    have fixed_:116*(L+1)+28*C≤P:=by omega
    have mult:=Nat.mul_le_mul_right (g r) (show 28≤P by omega)
    exact_mod_cast (show 116*(L+1)+28*(C+g r)≤P*(1+g r) by rw [Nat.mul_add 28 C,Nat.mul_add P 1,Nat.mul_one];omega)
  have total:(∑j∈Finset.range n,(((116*(L+1):ℕ):ℝ)+28*rate j))≤(P:ℝ)*(bill D W ev:ℝ):=by
    calc _≤∑j∈Finset.range n,(P:ℝ)*((1+g (atRow rs j):ℕ):ℝ):=Finset.sum_le_sum (fun j _=>line _)
         _=(P:ℝ)*(rs.map (fun r:Response=>1+g r)).sum:=by
           rw [←Finset.mul_sum];congr 1
           rw [summed rs (fun r:Response=>((1+g r:ℕ):ℝ))]
           simp only [Nat.cast_list_sum,List.map_map,Function.comp_def]
         _=_:=by rw [show (rs.map (fun r:Response=>1+g r)).sum=bill D W ev from bill_events D W ev []]
  have mid:(v:ℝ)≤((H*(L+1)^h:ℕ):ℝ)+(P:ℝ)*(bill D W ev:ℝ):=hv.trans (add_le_add_left total _)
  have midN:v≤H*(L+1)^h+P*bill D W ev:=by exact_mod_cast mid
  change u≤J*(c.length+1)^l+1+v at hu
  refine ⟨u,?_,space_mono final ?_⟩
  · change u≤P*(bill D W ev+1);rw [Nat.mul_add,Nat.mul_one];omega
  · change max (J*(c.length+1)^l) (H*(L+1)^h+16*(C+W))≤P+16*W;omega

end Paper7.RegionHierarchy.Deployment.Demand.StackMeter
#print axioms Paper7.RegionHierarchy.Deployment.Demand.StackMeter.run
