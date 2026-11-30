import Paper7.RegionRamProcessor
/-! Execution of a whole regional query by the actual finite frame
controller. Its cost is linear in the sum of different event times
up to a polynomial in the occupied flat stack. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.RamFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines

theorem width_bound {p:Port} {R:Routine} {M W:ℕ} {q y:Word} (v:Evaluation (Legal p R M W) q y):v.width≤M:=by
  induction v with
  | returned a=>exact max_le a.1 a.2.1
  | advanced a _ ih=>exact max_le (max_le a.1 a.2.1) ih
  | @descended q c s arg y a _ _ ic ir=>
    have bytes:=a.2.1;change (false::true::pair c s).length≤M at bytes
    simp only [List.length_cons,NativeDfsLeaf.Product.pair_size] at bytes
    exact max_le (max_le (max_le a.1 a.2.1) (by omega)) (max_le ic ir)

theorem events_charge (p:Port) (R:Routine) (W:ℕ) {L:Word→Event→Prop} {q y:Word} (ev:Evaluation L q y) (prior:List Word):
    ((ev.events prior).map (fun r=>1+time p R W r.caller r.event)).sum=bill p R W ev:=by
  induction ev generalizing prior with
  | returned=>simp [Evaluation.events,bill]
  | advanced a rest ih=>simp only [Evaluation.events,List.map_cons,List.sum_cons,ih,bill]
  | descended a child rest ic ir=>simp only [Evaluation.events,List.map_cons,List.sum_cons,List.map_append,List.sum_append,ic,ir,bill,Nat.add_assoc]

end Paper7.RegionHierarchy.Deployment.Demand.RamFrames
namespace Paper7.RegionHierarchy.Deployment.Demand.RamEngine
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines

theorem chain {load:ℕ} (h:Handler) (op:Routine) (r:Reader load) (m:Tables.Memory) (cells M W L:ℕ)
    {q y:Word} {rs:List Response} (a:StackFile.Path (RamFrames.Legal (r.port m cells) op M W) q rs y)
    (small:∀v∈rs,(StackFile.current v.caller v.prior).length≤L ∧ v.event.code.length≤L):
    let P:=shell h L
    ∃t≤P*(rs.map (fun v=>1+RamFrames.time (r.port m cells) op W v.caller v.event)).sum,
    Path h op r.device m cells (P+W) q y t:=by
  induction a with
  | empty=>simp only [List.map_nil,List.sum_nil,Nat.mul_zero];exact ⟨0,le_rfl,.empty _⟩
  | step v act rest ih=>
    have size:=small _ List.mem_cons_self
    obtain ⟨u,hu,now⟩:=tick h op r m cells W M L v size.1 size.2 act
    obtain ⟨t,ht,tail⟩:=ih (fun a ha=>small a (List.mem_cons_of_mem _ ha))
    refine ⟨u+t,?_,.step now tail⟩
    rw [List.map_cons,List.sum_cons,Nat.mul_add];exact Nat.add_le_add hu ht

theorem flatten {load:ℕ} (h:Handler) (op:Routine) (r:Reader load) (m:Tables.Memory) (cells M W K depth:ℕ) {q y:Word}
    (run_:RamFrames.Run (r.port m cells) op M W K depth q y):
    let L:=(depth+1)*(2*M+2);let P:=shell h L
    ∃t≤P*K,Path h op r.device m cells (P+W) (StackFile.current q []) (true::y) t:=by
  obtain ⟨a,paid,height⟩:=run_;let L:=(depth+1)*(2*M+2)
  have src:=a.routed []
  have cap:(a.depth+1)*(2*M+2)≤L:=Nat.mul_le_mul_right _ (Nat.add_le_add_right height 1)
  have extent (v:Response) (mem:v∈a.events []):(StackFile.current v.caller v.prior).length≤L ∧ v.event.code.length≤L:=by
    obtain ⟨l,r⟩:=a.physical_extent M (RamFrames.width_bound a) v mem;exact ⟨l.trans cap,r.trans cap⟩
  obtain ⟨t,ht,ret⟩:=chain h op r m cells M W L src extent
  rw [RamFrames.events_charge] at ht
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _ paid),ret⟩

theorem Bus.space {formatter:Routine} {m:Tables.Memory} {cells W S:ℕ} {q flag out:Word} {t:ℕ}
    (v:Bus formatter m cells W q flag out t) (le:W≤S):Bus formatter m cells S q flag out t:=by
  cases v with
  | ordinary _ nz=>exact .ordinary _ nz
  | read wire j act range_=>exact .read wire j (space_mono act le) range_

theorem Move.space {h:Handler} {op fmt:Routine} {m:Tables.Memory} {cells W S t:ℕ} {a b:Word}
    (v:Move h op fmt m cells W a b t) (le:W≤S):Move h op fmt m cells S a b t:=by
  obtain ⟨flag,q,cmd,ans,i,j,io,k,head,run_,bus,close,price⟩:=v
  exact ⟨flag,q,cmd,ans,i,j,io,k,space_mono head le,space_mono run_ le,bus.space le,space_mono close le,price⟩

theorem Path.space {h:Handler} {op fmt:Routine} {m:Tables.Memory} {cells W S t:ℕ} {a b:Word}
    (v:Path h op fmt m cells W a b t) (le:W≤S):Path h op fmt m cells S a b t:=by
  induction v with
  | empty=>exact .empty _
  | step move_ _ ih=>exact .step (move_.space le) ih

end Paper7.RegionHierarchy.Deployment.Demand.RamEngine
#print axioms Paper7.RegionHierarchy.Deployment.Demand.RamEngine.flatten
