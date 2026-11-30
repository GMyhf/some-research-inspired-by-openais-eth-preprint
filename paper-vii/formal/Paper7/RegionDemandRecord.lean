import Paper7.RegionDeploymentStorage
import Paper7.NativeDfsPolynomialFiles
/-! On-demand regional addressing walks the original variable-length records.
An arbitrary full interface goes directly to its named region without
constructing the other addresses of that region. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Token where
  missing:ℕ
  first:Region
  rest:List Region

def Token.body (a:Token):Word:=pair (tally a.missing) (tailFile (a.first::a.rest))
def Token.input (a:Token):Word:=false::a.body
def Token.next (a:Token):Word:=if a.missing=0 then true::a.first.file else false::pair (tally (a.missing-1)) (tailFile a.rest)

theorem token_step:Prints Token.input Token.next:=by
  let rd:=dropOne (fun _:Token=>false) Token.body
  have remaining:Prints Token.input (fun a=>tally a.missing):=rd.first
  have pred:Prints Token.input (fun a=>tally (a.missing-1)):=by
    apply term Token.input (by decide:1≤252) (fun a=>![a.missing]) _ ((WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Term.var 0).minus (.constant 1))
    intro i;fin_cases i;exact remaining
  let done_:=rd.second.first.tag true
  let again:=(pred.both rd.second.second).tag false
  apply (remaining.ifEmpty done_ again).congr;intro a;simp only [tally,List.length_replicate];rfl

structure Address where
  x:Source
  v:ℕ
  live:v<x.rows.length

def Address.file (q:Address):Word:=pair (tally q.v) (tailFile q.x.rows)
def Address.word (q:Address):Word:=(q.x.region q.v).file
def Address.state (q:Address) (t:ℕ):Word:=if t<q.v+1 then pair (tally (q.v-t)) (tailFile (q.x.rows.drop t)) else q.word

theorem record:Computes Address.file Address.word:=by
  obtain ⟨S,i,H,h,step_⟩:=token_step.computes
  obtain ⟨Z,o,B,b,loop⟩:=Exchange.Controller.bounded S i
  let own:=fun N:ℕ=>H*(N+2)^h;let fixed:=fun N:ℕ=>B*(N+1)^b
  have poly:PolyBound (fun N=>fixed N+(N+1)*(116*(N+1)+28*own N)+16*own N):=by
    dsimp only [fixed,own]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨Z,o,A,e,?_⟩;intro q
  let N:=q.file.length;let P:=A*(N+1)^e
  have input:N=2*q.v+(tailFile q.x.rows).length+1:=by
    change (pair (tally q.v) (tailFile q.x.rows)).length=_;rw [Product.pair_size];simp only [tally,List.length_replicate]
  have word:q.word.length≤(tailFile q.x.rows).length:=by
    have eq:q.x.region q.v=q.x.rows[q.v]'q.live:=by simp [Source.region,q.live]
    change (q.x.region q.v).file.length≤_;rw [eq]
    exact member_charge _ _ (List.mem_map.mpr ⟨_,List.getElem_mem q.live,rfl⟩)
  have size (t:ℕ): (q.state t).length≤N:=by
    unfold Address.state;split
    · rw [Product.pair_size];simp only [tally,List.length_replicate];have tail:=Source.tail_length q.x.rows t;omega
    · omega
  have steps (t:ℕ) (ht:t<q.v+1):∃u≤own N, FileCall.Returns S i (Fields.word (false::q.state t))
      (Fields.word (decide (t+1=q.v+1)::q.state (t+1))) u (own N):=by
    have live:t<q.x.rows.length:=by have:=q.live;omega
    let a:Token:=⟨q.v-t,q.x.region t,q.x.rows.drop (t+1)⟩
    have before:a.input=false::q.state t:=by rw [Address.state,if_pos ht,q.x.region_at live];rfl
    have after_:a.next=decide (t+1=q.v+1)::q.state (t+1):=by
      by_cases end_:t=q.v
      · subst t;change (if q.v-q.v=0 then _ else _)=_;rw [if_pos (Nat.sub_self _),decide_eq_true rfl,Address.state,if_neg (Nat.lt_irrefl _)];rfl
      · have more:t+1<q.v+1:=by omega
        change (if q.v-t=0 then _ else false::pair (tally (q.v-t-1)) (tailFile (q.x.rows.drop (t+1))))=_
        rw [if_neg (by omega),decide_eq_false (Nat.ne_of_lt more),Address.state,if_pos more,Nat.sub_sub]
    obtain ⟨u,hu,ret⟩:=step_ a
    have measured:H*(a.input.length+1)^h≤own N:=by
      rw [before,List.length_cons];apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;have:=size t;omega
    have paid:=space_mono ret measured;rw [before,after_] at paid;exact ⟨u,hu.trans measured,paid⟩
  obtain ⟨u,hu,ret⟩:=loop (q.v+1) q.state N (own N) (own N) (Nat.zero_lt_succ _) (fun j _=>size j) steps
  have start_:q.state 0=q.file:=by rw [Address.state,if_pos (Nat.zero_lt_succ _),Nat.sub_zero,List.drop_zero];rfl
  have end_:q.state (q.v+1)=q.word:=if_neg (Nat.lt_irrefl _)
  rw [start_,end_] at ret
  have bound:fixed N+(N+1)*(116*(N+1)+28*own N)+16*own N≤P:=pay N
  have hl:q.v+1≤N+1:=by omega
  have mul:=Nat.mul_le_mul_right (116*(N+1)+28*own N) hl
  change u≤fixed N+(q.v+1)*(116*(N+1)+28*own N) at hu
  exact ⟨u,show u≤P by omega,space_mono ret (show fixed N+16*own N≤P by omega)⟩

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.record
