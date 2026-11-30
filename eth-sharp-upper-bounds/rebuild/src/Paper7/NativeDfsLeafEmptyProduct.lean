import Paper7.NativeDfsLeafProductLoop
import Paper7.NativeDfsFileForward
import Paper7.NativeDfsBranchExecution
/-! The zero-vertex case returns the initialized accumulator and
issues no vertex evaluation. The common machine decides this case
from the real remaining-vertices field. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.Product
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

structure Job where
  ctx:List Bool
  s:ℕ
  w:ℕ
  ell:ℕ
  N:ℕ
  initial:Element s w ell
def Job.start (a:Job):List Bool:=state a.ctx a.s a.w a.ell 0 a.N a.initial

theorem taggedInput:Prints Job.start (fun a=>decide (a.N=0)::a.start):=by
  have source:=copy Job.start
  have measure:=source.second.second.first
  apply ((measure.ifEmpty (constant Job.start [true]) (constant Job.start [false])).append source).congr
  intro a;by_cases h:a.N=0 <;> simp [tally,h]

theorem emptyResult:Prints (fun a:Job=>true::a.start) (fun a=>block a.s a.w a.ell a.initial):=
  (dropOne (fun _:Job=>true) Job.start).second.second.second

theorem any (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(a:Job) (at_:ℕ→Element a.s a.w a.ell) (T W:ℕ),
      (∀j<a.N,∃u≤T,FileCall.Returns D d (Fields.word (pair a.ctx (tally j))) (Fields.word (block a.s a.w a.ell (at_ j))) u W)→
      let P:=C*(scale a.ctx a.s a.w a.ell a.N+1)^e
      ∃u≤(a.N+1)*(P+28*T),FileCall.Returns Z o (Fields.word a.start) (Fields.word (block a.s a.w a.ell (total a.initial at_ a.N))) u (P+16*W):=by
  obtain ⟨L,l,A,i,nonempty⟩:=positive D d
  obtain ⟨Left_,li,B,j,left⟩:=forward (dropOne (fun _:Job=>false) Job.start) L l
  obtain ⟨Right_,ri,H,g,right⟩:=emptyResult.returns
  let M:=Choice.program Left_ li Right_ ri;let m:=Choice.output Left_ li Right_ ri
  obtain ⟨Z,o,K,k,before⟩:=forward taggedInput M m
  have poly_:PolyBound (fun n=>A*(n+1)^i+B*(10*(n+1))^j+H*(10*(n+1))^g+K*(10*(n+1))^k+30*(n+1)+12):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,poly⟩:=poly_;refine ⟨Z,o,C,e,?_⟩;intro a at_ T W entries
  let n:=scale a.ctx a.s a.w a.ell a.N;let X:=Fields.word a.start;let Y:=Fields.word (block a.s a.w a.ell (total a.initial at_ a.N))
  let P:=A*(n+1)^i;let U:=B*(10*(n+1))^j;let V:=H*(10*(n+1))^g;let F:=K*(10*(n+1))^k;let cap:=C*(n+1)^e
  have pay:P+U+V+F+30*(n+1)+12≤cap:=poly n
  have sz:a.start.length≤8*(n+1):=by rw [Job.start,state_size];unfold n scale;omega
  have fix_:K*(a.start.length+1)^k≤F:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  let mark:=decide (a.N=0)
  let x:=Fields.word (mark::a.start)
  have small:x.1=a.start.length+1:=rfl
  obtain ⟨v,hv,checked⟩:∃v≤(a.N+1)*(P+28*T)+U+V+1+3*x.1+7,FileCall.Returns M m x Y v (max (3*x.1+5) (P+U+V+16*W)):=by
    have shorter:∃u≤(a.N+1)*(P+28*T)+U+V+1,if Choice.Ports.observed x then FileCall.Returns Right_ ri x Y u (P+U+V+16*W) else FileCall.Returns Left_ li x Y u (P+U+V+16*W):=by
      rw [show Choice.Ports.observed x=mark from Choice.observed_bit ..]
      by_cases none_:a.N=0
      · have yes:mark=true:=decide_eq_true none_;rw [yes];change ∃u≤_,FileCall.Returns Right_ ri x Y u _
        obtain ⟨u,hu,hit⟩:=right a
        have same:Y=Fields.word (block a.s a.w a.ell a.initial):=by simp [Y,none_,total]
        have cost:H*((true::a.start).length+1)^g≤V:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change a.start.length+1+1≤10*(n+1);omega) _)
        have real:FileCall.Returns Right_ ri x Y u u:=by rw [same];simpa only [x,yes] using hit
        exact ⟨u,by omega,space_mono real (by omega)⟩
      · have no:mark=false:=decide_eq_false none_;rw [no];change ∃u≤_,FileCall.Returns Left_ li x Y u _
        obtain ⟨t,ht,ps⟩:=nonempty a.ctx a.s a.w a.ell a.N a.initial at_ T W (Nat.pos_of_ne_zero none_) entries
        obtain ⟨u,hu,done_⟩:=left a Y t (P+16*W) ps
        have cost:B*((false::a.start).length+1)^j≤U:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change a.start.length+1+1≤10*(n+1);omega) _)
        change t≤(a.N+1)*(P+28*T) at ht
        have real:FileCall.Returns Left_ li x Y u (max (B*((false::a.start).length+1)^j) (P+16*W)):=by simpa only [x,no] using done_
        exact ⟨u,by omega,space_mono real (by omega)⟩
    obtain ⟨u,hu,branch⟩:=shorter
    obtain ⟨v,hv,used⟩:=Choice.selected Left_ li Right_ ri x Y u (P+U+V+16*W) branch
    exact ⟨v,by omega,used⟩
  obtain ⟨t,ht,full⟩:=before a Y v _ checked
  change ∃u≤(a.N+1)*(cap+28*T),FileCall.Returns Z o X Y u (cap+16*W)
  refine ⟨t,?_,space_mono full (by omega)⟩
  have base:U+V+F+3*x.1+12≤cap-P:=by omega
  have gain:(cap-P)≤(a.N+1)*(cap-P):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have val_:cap=P+(cap-P):=by omega
  have cut:(a.N+1)*(cap+28*T)=(a.N+1)*(P+28*T)+(a.N+1)*(cap-P):=by rw [←Nat.mul_add];congr 1;omega
  rw [cut];omega
end Paper7.NativeDfsLeaf.Product
#print axioms Paper7.NativeDfsLeaf.Product.any
