import Paper7.RegionDemandSuspend
import Paper7.RegionDemandStackMeter
import Paper7.RegionDemandDialogue
/-! Composing one real adaptive ground dialogue on the shared physical
stack, including every outgoing raw address, every return, and the final
ground word. Charges sum over actual visits and saved words use flat space. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Suspend
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open StackMeter

def One (R:Routine) (M W K:ℕ) (q:Word) (e:Event):Prop:=
  Legal R M W q e ∧ 1+time R W q e≤K

def Run (R:Routine) (M W K height:ℕ) (q reply:Word):Prop:=
  ∃ev:Evaluation (Legal R M W) q reply,bill R W ev≤K ∧ ev.depth≤height

theorem One.of_return {R:Routine} {M W t:ℕ} {q:Word} {e:Event} (src:q.length≤M) (dst:e.code.length≤M)
    (go:R.takes q e.code t W):One R M W (1+t) q e:=
  ⟨⟨src,dst,t,go⟩,Nat.add_le_add_left (time_le go) 1⟩

theorem One.weaken {R:Routine} {M W K K':ℕ} {q:Word} {e:Event} (h:One R M W K q e) (le:K≤K'):
    One R M W K' q e:=⟨h.1,h.2.trans le⟩

theorem Run.weaken {R:Routine} {M W K K' b b':ℕ} {q y:Word} (h:Run R M W K b q y) (t:K≤K') (s:b≤b'):
    Run R M W K' b' q y:=by obtain ⟨e,et,es⟩:=h;exact ⟨e,et.trans t,es.trans s⟩

theorem done {R:Routine} {M W K:ℕ} {q y:Word} (h:One R M W K q (.complete y)):Run R M W K 0 q y:=
  ⟨.returned h.1,h.2,le_rfl⟩

theorem advance {R:Routine} {M W K T d:ℕ} {q n y:Word} (h:One R M W K q (.advance n)) (tail:Run R M W T d n y):
    Run R M W (K+T) d q y:=by
  obtain ⟨a,at_,ad⟩:=tail;exact ⟨.advanced h.1 a,Nat.add_le_add h.2 at_,ad⟩

theorem descend {R:Routine} {M W K T c V d:ℕ} {q s p u y:Word} (h:One R M W K q (.descend s p))
    (child:Run R M W T c s u) (tail:Run R M W V d (StackFile.resume p u) y):
    Run R M W (K+T+V) (max (c+1) d) q y:=by
  obtain ⟨a,at_,ad⟩:=child;obtain ⟨b,bt,bd⟩:=tail
  exact ⟨.descended h.1 a b,Nat.add_le_add (Nat.add_le_add h.2 at_) bt,max_le_max (Nat.add_le_add_right ad _) bd⟩

def move (origin:Word) (a:Dialogue U) (j:ℕ):Move:=⟨U,origin,a.cur j,a.op j,[]⟩

theorem played (R:Routine) (M W K S F d:ℕ) (origin:Word) (a:Dialogue U) (value:Key U→Word)
    (uses:a.Uses value)
    (act:∀j (_hj:j<a.count),let m:=move origin a j;One R M W K (ground origin (a.cur j)) (event m))
    (restore:∀j (_hj:j+1<a.count),let m:=move origin a j;let reply:=value m.op.key
      One R M W S (resumed origin m.op.value reply) (.advance (ground origin (continued m.op.value reply))))
    (child:∀j (_hj:j+1<a.count),let m:=move origin a j;Run R M W F d (fresh m.request) (value m.op.key)):
    Run R M W (a.count*(K+S+F)) (d+1) (ground origin (began a.source)) a.reply:=by
  let charge:=K+S+F
  have rest (j b:ℕ) (remain:a.count-j=b) (live:j<a.count):
      Run R M W (b*charge) (d+1) (ground origin (a.cur j)) a.reply:=by
    induction b generalizing j with
    | zero=>omega
    | succ b ih=>
      let m:=move origin a j;let answer:=value m.op.key
      have action:=act j live
      by_cases last:j+1=a.count
      · have flag:m.op.finish=true:=(a.status j live).trans (decide_eq_true last)
        have fin:m.op.value=a.reply:=by
          change (a.op j).value=a.reply;rw [show j=a.count-1 by omega,a.last]
        have output:event m=.complete a.reply:=by rw [event,if_pos flag,fin]
        change One R M W K _ (event m) at action;rw [output] at action
        have length:b=0:=by omega
        subst b;exact (done action).weaken (by simp only [Nat.zero_add,Nat.one_mul];dsimp only [charge];omega) (Nat.zero_le _)
      · have more:j+1<a.count:=by omega
        have flag:m.op.finish=false:=(a.status j live).trans (decide_eq_false last)
        have push_:event m=.descend (fresh m.request) (save origin m.op.value):=if_neg (Bool.eq_false_iff.mp flag)
        change One R M W K _ (event m) at action;rw [push_] at action
        have back:=restore j more;have inside:=child j more
        have next:=ih (j+1) (by omega) more
        rw [uses j more] at next
        have joined:=descend action inside (advance back next)
        refine joined.weaken ?_ (max_le le_rfl le_rfl)
        rw [Nat.succ_mul];dsimp only [charge];omega
  have result:=rest 0 a.count (Nat.sub_zero _) a.positive
  rw [a.first] at result;exact result

structure Driver (D:Decider) (d:Fin D.k) (enter:Routine) where
  device:Routine
  A:ℕ
  e:ℕ
  enter_:∀(q:Word) (ev:Event) (t W:ℕ),enter.takes q ev.code t W→let P:=A*(q.length+1)^e
    ∃u≤P+t,device.takes (fresh q) ev.code u (P+W)
  ground_:∀(m:Move) (t W:ℕ),FileCall.Returns D d (Fields.word m.cur) (Fields.word m.op.wire) t W→
    let P:=A*((source m).length+m.op.wire.length+1)^e
    ∃u≤P+t,device.takes (ground m.origin m.cur) (event m).code u (P+W)
  resume_:∀r:Return,let P:=A*(r.body.length+1)^e
    ∃u≤P,device.takes (resumed r.origin r.ctx r.answer) r.event.code u P

theorem exists_driver (D:Decider) (d:Fin D.k) (enter:Routine):Nonempty (Driver D d enter):=by
  obtain ⟨R,A,e,f,g,h⟩:=dispatcher D d enter;exact ⟨R,A,e,f,g,h⟩

theorem message_size (m:Message U):m.value.length+(tally m.key.vertex).length+m.key.ports.length≤m.wire.length:=by
  simp only [Message.wire,NativeDfsLeaf.Product.pair_size];omega

theorem measured_dialogue {D:Decider} {d:Fin D.k} {enter:Routine} (dr:Driver D d enter)
    (origin:Word) (a:Dialogue U) (value:Key U→Word) (M J T W B S F level:ℕ)
    (count:a.count≤J) (sizes:a.Extent M) (runs:a.Runs D d T W) (uses:a.Uses value)
    (frame:30*(origin.length+M+1)≤B) (space_:dr.A*(30*(origin.length+M+1)+1)^dr.e+W≤S)
    (child:∀j (_hj:j+1<a.count),let m:=move origin a j;Run dr.device B S F level (fresh m.request) (value m.op.key)):
    let P:=dr.A*(30*(origin.length+M+1)+1)^dr.e
    Run dr.device B S (J*((1+P+T)+(1+P)+F)) (level+1) (ground origin (began a.source)) a.reply:=by
  let N:=30*(origin.length+M+1);let P:=dr.A*(N+1)^dr.e
  have ground_ (j:ℕ) (live:j<a.count):let m:=move origin a j
      One dr.device B S (1+P+T) (ground origin (a.cur j)) (event m):=by
    let m:=move origin a j
    have cur:(a.cur j).length≤M:=(sizes.2.2 j live).1
    have wire:m.op.wire.length≤M:=(sizes.2.2 j live).2
    have fields:=message_size m.op;have in_: (ground origin (a.cur j)).length≤N:=by
      simp only [ground,List.length_cons,NativeDfsLeaf.Product.pair_size];dsimp only [N];omega
    have out:(event m).code.length≤N:=by
      unfold event;split
      · change m.op.value.length+1≤_;dsimp only [N];omega
      · change (false::true::pair (fresh m.request) (save origin m.op.value)).length≤N
        simp only [fresh,save,Move.request,NativeDfsLeaf.Product.pair_size,List.length_cons]
        change 2*(2*origin.length+(2*(tally m.op.key.vertex).length+m.op.key.ports.length+1)+1+1+1)+(2*origin.length+m.op.value.length+1+1)+1+1+1≤N
        dsimp only [N];omega
    have amount:(source m).length+m.op.wire.length≤N:=by
      change (pair origin (a.cur j)).length+m.op.wire.length≤N;rw [NativeDfsLeaf.Product.pair_size];dsimp only [N];omega
    have fee:=Nat.mul_le_mul_left dr.A (Nat.pow_le_pow_left (Nat.add_le_add_right amount 1) dr.e)
    obtain ⟨t,ht,actual⟩:=runs j live;obtain ⟨u,hu,go⟩:=dr.ground_ m t W actual
    have use:=space_mono go ((Nat.add_le_add_right fee W).trans space_)
    exact (One.of_return (in_.trans frame) (out.trans frame) use).weaken (show 1+u≤1+P+T by change u≤dr.A*(_+1)^dr.e+t at hu;dsimp only [P];omega)
  have resume_ (j:ℕ) (live:j+1<a.count):let m:=move origin a j;let v:=value m.op.key
      One dr.device B S (1+P) (resumed origin m.op.value v) (.advance (ground origin (continued m.op.value v))):=by
    let m:=move origin a j;let v:=value m.op.key;let r:Return:=⟨origin,m.op.value,v⟩
    have next: (continued m.op.value v).length≤M:=by
      have h:=(sizes.2.2 (j+1) live).1;rw [uses j live] at h;exact h
    have childLen:m.op.value.length+v.length≤M:=by
      simp only [continued,List.length_cons,NativeDfsLeaf.Product.pair_size] at next;omega
    have paid:r.body.length+1≤N:=by
      change (pair (save origin m.op.value) v).length+1≤N
      simp only [save,List.length_cons,NativeDfsLeaf.Product.pair_size];dsimp only [N];omega
    have fee:=Nat.mul_le_mul_left dr.A (Nat.pow_le_pow_left (show r.body.length+1≤N+1 by omega) dr.e)
    have out:r.event.code.length≤N:=by
      change (false::false::ground origin (continued m.op.value v)).length≤N
      simp only [ground,List.length_cons,NativeDfsLeaf.Product.pair_size];dsimp only [N];omega
    obtain ⟨u,hu,go⟩:=dr.resume_ r
    have use:=space_mono go (fee.trans ((Nat.le_add_right _ W).trans space_))
    apply (One.of_return (paid.trans frame) (out.trans frame) use).weaken
    change u≤dr.A*(r.body.length+1)^dr.e at hu;dsimp only [P];omega
  have chain:=played dr.device B S (1+P+T) (1+P) F level origin a value uses ground_ resume_ child
  exact chain.weaken (Nat.mul_le_mul_right _ count) le_rfl

end Paper7.RegionHierarchy.Deployment.Demand.Suspend
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Suspend.measured_dialogue
