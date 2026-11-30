import Paper7.RegionDeploymentLookupStep
import Paper7.NativeDfsMeasuredIteration
import Paper7.NativeDfsLeafProductLoop
/-! Replace every original local successor visit by an actual physical
lookup. The ordinary transition program runs only once on each entry or
continuation; the same physical work origin is used on each return. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Dialogue (U:ℕ) where
  count:ℕ
  positive:0<count
  cur:ℕ→Word
  op:ℕ→Message U
  source:Word
  reply:Word
  first:cur 0=began source
  status:∀j<count,(op j).finish=decide (j+1=count)
  last:(op (count-1)).value=reply

def Dialogue.Uses (a:Dialogue U) (answer:Key U→Word):Prop:=
  ∀j,j+1<a.count→a.cur (j+1)=continued (a.op j).value (answer (a.op j).key)
def Dialogue.Runs (a:Dialogue U) (D:Decider) (o:Fin D.k) (T W:ℕ):Prop:=
  ∀j<a.count,∃t≤T,FileCall.Returns D o (Fields.word (a.cur j)) (Fields.word (a.op j).wire) t W
def Dialogue.Extent (a:Dialogue U) (M:ℕ):Prop:=
  U≤M ∧ a.reply.length≤M ∧ ∀j<a.count,(a.cur j).length≤M ∧ (a.op j).wire.length≤M
def Dialogue.state (a:Dialogue U) (s:Sheet U) (j:ℕ):Word:=
  if j<a.count then pack U (bank s) (a.cur j) else a.reply

theorem actual_dialogue (D:Decider) (o:Fin D.k):∃Z:Decider,∃z:Fin Z.k,∃A e:ℕ,∀ {U} (a:Dialogue U) (s:Sheet U) (value:Key U→Word) (M T W:ℕ),
    a.Uses value→(∀j,j+1<a.count→fetched (a.op j).key s=value (a.op j).key)→
    a.Extent M→a.Runs D o T W→
    let P:=A*((bank s).length+M+1)^e
    ∃t≤(a.count+1)*(P+28*T),FileCall.Returns Z z (Fields.word (pack U (bank s) (began a.source))) (Fields.word a.reply) t (P+16*W):=by
  obtain ⟨R,r,H,h,part⟩:=LookupStep.routine D o
  obtain ⟨Z,z,B,b,loop⟩:=Exchange.Controller.bounded R r
  let l:=fun n:ℕ=>5*n+4;let step_:=fun n:ℕ=>H*(l n+n+2)^h
  have fee:PolyBound (fun n=>B*(l n+1)^b+116*(l n+1)+28*step_ n+16*step_ n):=by
    dsimp only [l,step_];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee;refine ⟨Z,z,A,e,?_⟩
  intro U a s value M T W uses ready fit runs_
  let n:=(bank s).length+M;let L:=l n;let J:=step_ n;let P:=A*(n+1)^e
  have area (j:ℕ) (_:j≤a.count):(a.state s j).length≤L:=by
    by_cases yes:j<a.count
    · rw [Dialogue.state,if_pos yes,pack,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size]
      simp only [tally,List.length_replicate]
      have dim:=fit.1;have bound:=(fit.2.2 j yes).1;change _≤5*((bank s).length+M)+4;omega
    · rw [Dialogue.state,if_neg yes];have bound:=fit.2.1;change _≤5*((bank s).length+M)+4;omega
  have steps (j:ℕ) (hj:j<a.count):∃t≤J+T,FileCall.Returns R r (Fields.word (false::a.state s j))
      (Fields.word (decide (j+1=a.count)::a.state s (j+1))) t (J+W):=by
    let c:LookupStep:=⟨U,s,a.cur j,a.op j⟩
    obtain ⟨t,ht,old⟩:=runs_ j hj;obtain ⟨v,hv,ret⟩:=part c t W old
    have original:c.state=a.state s j:=by rw [Dialogue.state,if_pos hj];rfl
    have lf:c.input.length=c.state.length+1:=rfl
    have measured:c.state.length≤L:=original ▸ area j hj.le
    have xs:c.answer.length≤M:=(fit.2.2 j hj).2
    have room:H*(c.input.length+c.answer.length+1)^h≤J:=by
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      change c.input.length+c.answer.length+1≤L+n+2
      have mn:M≤n:=Nat.le_add_left ..
      omega
    have outcome:c.result=decide (j+1=a.count)::a.state s (j+1):=by
      by_cases last:j+1=a.count
      · have key:j=a.count-1:=by omega
        rw [LookupStep.result,show c.op.finish=true from (a.status _ hj).trans (decide_eq_true last),if_pos rfl,decide_eq_true last,Dialogue.state,if_neg (by omega)]
        change true::(a.op j).value=true::a.reply;rw [key,a.last]
      · have more:j+1<a.count:=by omega
        rw [LookupStep.result,show c.op.finish=false from (a.status _ hj).trans (decide_eq_false last),if_neg Bool.false_ne_true,decide_eq_false last,Dialogue.state,if_pos more]
        change false::pack U (bank s) (continued (a.op j).value (fetched (a.op j).key s))=false::pack U (bank s) (a.cur (j+1))
        rw [ready j more,uses j more]
    rw [outcome] at ret
    have start_:c.input=false::a.state s j:=congrArg (false::·) original
    have final:=space_mono ret (Nat.add_le_add_right room W)
    rw [start_] at final;exact ⟨v,hv.trans (Nat.add_le_add room ht),final⟩
  obtain ⟨t,ht,ret⟩:=loop a.count (a.state s) L (J+T) (J+W) a.positive area steps
  have init:a.state s 0=pack U (bank s) (began a.source):=by rw [Dialogue.state,if_pos a.positive,a.first]
  have last:a.state s a.count=a.reply:=by rw [Dialogue.state,if_neg (Nat.lt_irrefl _)]
  rw [init,last] at ret
  have price:B*(L+1)^b+116*(L+1)+28*J+16*J≤P:=pay n
  have hstep:116*(L+1)+28*(J+T)≤P+28*T:=by omega
  have mul:=Nat.mul_le_mul_left a.count hstep
  refine ⟨t,?_,space_mono ret (by change B*(L+1)^b+16*(J+W)≤P+16*W;omega)⟩
  change t≤(a.count+1)*(P+28*T);rw [Nat.add_mul,Nat.one_mul];omega

end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.actual_dialogue
