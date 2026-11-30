import Paper7.RegionDemandCallback
import Paper7.RegionDeploymentDialogue
/-! A complete adaptive dialogue with real addressed successor calls. Each
continuation reads the word obtained for its own requested interface. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def queryFile (origin:Word) (q:Key U):Word:=pair origin (pair (tally q.vertex) q.ports)
def current (origin:Word) (a:Dialogue U) (j:ℕ):Word:=if j<a.count then pair origin (a.cur j) else a.reply

theorem dialogue (D:Decider) (d:Fin D.k) (V:Decider) (v:Fin V.k):∃Z:Decider,∃o:Fin Z.k,∃A e:ℕ,
    ∀{U} (origin:Word) (a:Dialogue U) (value:Key U→Word) (M J T W K S:ℕ),
    a.count≤J→a.Extent M→a.Runs D d T W→a.Uses value→
    (∀j,j+1<a.count→∃s≤K,FileCall.Returns V v (Fields.word (queryFile origin (a.op j).key))
      (Fields.word (value (a.op j).key)) s S)→
    let P:=A*(origin.length+M+J+1)^e
    ∃t≤P*(1+T+K),FileCall.Returns Z o (Fields.word (pair origin (began a.source)))
        (Fields.word a.reply) t (P+16*max W S):=by
  obtain ⟨R,r,H,h,move⟩:=Move.routine D d V v;obtain ⟨Z,o,B,b,traverse⟩:=Exchange.Controller.bounded R r
  let len:=fun n:ℕ=>3*(n+1);let part:=fun n:ℕ=>H*(6*(n+1)+1)^h
  let fee:=fun n:ℕ=>B*(len n+1)^b+116*(len n+1)+28*part n
  have poly:PolyBound (fun n=>fee n+(n+1)*(fee n+28)+16*part n):=by
    dsimp only [fee,len,part]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,?_⟩;intro U origin a value M J T W K S count extent runs uses children
  let N:=origin.length+M+J;let L:=len N;let P:=A*(N+1)^e;let H₀:=part N;let F:=B*(L+1)^b
  have orig:origin.length≤N:=by dsimp only [N];omega
  have mN:M≤N:=by dsimp only [N];omega
  have jN:a.count≤N:=by dsimp only [N];omega
  have sizes (j:ℕ): (current origin a j).length≤L:=by
    unfold current;split
    · rw [Product.pair_size];have small:=(extent.2.2 j ‹_›).1;change _≤3*(N+1);omega
    · have small:=extent.2.1;change _≤3*(N+1);omega
  have steps (j:ℕ) (hj:j<a.count):∃u≤H₀+T+K,FileCall.Returns R r (Fields.word (false::current origin a j))
      (Fields.word (decide (j+1=a.count)::current origin a (j+1))) u (H₀+max W S):=by
    let reply:=if j+1<a.count then value (a.op j).key else []
    let m:Move:=⟨U,origin,a.cur j,a.op j,reply⟩
    have flag:m.op.finish=decide (j+1=a.count):=a.status j hj
    have before:m.input=false::current origin a j:=by rw [current,if_pos hj];rfl
    have replySize:m.reply.length≤M:=by
      change reply.length≤M;dsimp only [reply];split
      · rename_i yes;have bound:=(extent.2.2 (j+1) yes).1;rw [uses j yes,continued,List.length_cons,Product.pair_size] at bound;omega
      · exact Nat.zero_le _
    have store:m.extent≤6*(N+1):=by
      have input_:m.input.length≤L+1:=by rw [before,List.length_cons];exact Nat.add_le_add_right (sizes _) _
      have wire:m.op.wire.length≤M:=(extent.2.2 j hj).2
      unfold Move.extent;change _≤6*(N+1);change m.input.length≤3*(N+1)+1 at input_;omega
    have bound:H*(m.extent+1)^h≤H₀:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right store 1) h)
    have returned:∃s≤K,m.op.finish=false→FileCall.Returns V v (Fields.word m.request) (Fields.word m.reply) s S:=by
      by_cases yes:j+1<a.count
      · obtain ⟨s,hs,ret⟩:=children j yes;refine ⟨s,hs,fun _=>?_⟩;change FileCall.Returns V v _ (Fields.word reply) s S
        rw [show reply=value (a.op j).key from if_pos yes];exact ret
      · refine ⟨0,Nat.zero_le _,fun empty=>?_⟩;rw [flag,decide_eq_true (show j+1=a.count by omega)] at empty;contradiction
    have end_:m.result=decide (j+1=a.count)::current origin a (j+1):=by
      rw [Move.result,flag];by_cases last:j+1=a.count
      · rw [decide_eq_true last,if_pos rfl,current,if_neg (by omega)]
        change true::(a.op j).value=true::a.reply
        have eq:j=a.count-1:=by omega
        rw [eq,a.last]
      · have yes:j+1<a.count:=by omega
        rw [decide_eq_false last,if_neg Bool.false_ne_true,current,if_pos yes,uses j yes]
        change false::pair origin (continued (a.op j).value reply)=_;rw [show reply=value (a.op j).key from if_pos yes]
    obtain ⟨s,hs,child⟩:=returned;obtain ⟨t,ht,act⟩:=runs j hj
    obtain ⟨u,hu,done_⟩:=move m t W s S act child
    have mem:=space_mono done_ (Nat.add_le_add_right bound (max W S));rw [before,end_] at mem
    exact ⟨u,hu.trans (Nat.add_le_add (Nat.add_le_add bound ht) hs),mem⟩
  obtain ⟨u,hu,ret⟩:=traverse a.count (current origin a) L (H₀+T+K) (H₀+max W S) a.positive (fun j _=>sizes j) steps
  have init:current origin a 0=pair origin (began a.source):=by rw [current,if_pos a.positive,a.first]
  have end_:current origin a a.count=a.reply:=if_neg (Nat.lt_irrefl _)
  rw [init,end_] at ret
  have cap:fee N+(N+1)*(fee N+28)+16*H₀≤P:=pay N
  have hfee:F+116*(L+1)+28*H₀=fee N:=rfl
  have single:116*(L+1)+28*(H₀+T+K)≤(fee N+28)*(1+T+K):=by
    have le:116*(L+1)+28*H₀≤fee N:=by omega
    have x:28*T≤(fee N+28)*T:=Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    have y:28*K≤(fee N+28)*K:=Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    simp only [Nat.mul_add,Nat.mul_one];omega
  have many:=Nat.mul_le_mul jN single
  have count':N*(fee N+28)≤(N+1)*(fee N+28):=Nat.mul_le_mul_right _ (Nat.le_succ _)
  have extra:F≤F*(1+T+K):=Nat.le_mul_of_pos_right _ (by omega)
  have total:=Nat.mul_le_mul_right (1+T+K) (show F+N*(fee N+28)≤P by omega)
  rw [Nat.add_mul,Nat.mul_assoc N] at total
  change u≤F+a.count*(116*(L+1)+28*(H₀+T+K)) at hu
  refine ⟨u,show u≤P*(1+T+K) by omega,space_mono ret ?_⟩
  change F+16*(H₀+max W S)≤P+16*max W S;omega

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.dialogue
