import Paper7.NativeBarrierHardPinRunner
import Paper7.NativeBarrierHardPinDFS
namespace Paper7.NativeHardPins.Physical
open CircuitEncoding

def job (w g:ℕ) (ps:Pins w) (gs:List RAM.Gate) (out:ℕ):Choices.Scan:=
  let t:=prepare w g ps gs out;let Q:=Choices.missing ps;let W:=Q.length+1
  let r:=Choices.run W (leaf w gs t.1) Q (Choices.seed ps)
  ⟨r.result,t.2+8*w+5+r.steps,r.leaves⟩

def wordWidth (S:ℕ):ℕ:=2*(S+2).log2+20
theorem storage (S i:ℕ) (h:i≤65536*(S+2)^2):i<2^wordWidth S:=by
  have e:S+2<2^((S+2).log2+1):=Nat.lt_log2_self
  have bound:(S+2)^2<(2^((S+2).log2+1))^2:=Nat.pow_lt_pow_left e (by decide)
  apply h.trans_lt
  calc
    65536*(S+2)^2 <65536*(2^((S+2).log2+1))^2:=Nat.mul_lt_mul_of_pos_left bound (by decide)
    _≤2^wordWidth S:=by
      rw [←Nat.pow_mul,show 65536=2^16 by decide,←Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold wordWidth;omega)

theorem job_value (c:Circuit (Fin w)) (ps:Pins w):
    let j:=(free ps).card;let run:=job w c.gates ps (RAM.code c.table) (RAM.address c.output)
    run.result=BitStream.low (j+1) (count c ps) [] ∧ run.leaves=2^j ∧ count c ps<2^(j+1):=by
  let f:=leaf w (RAM.code c.table) (compiled c ps).1;let Q:=Choices.missing ps
  have votes:Choices.answers f Q (Choices.seed ps)=count c ps:=by
    rw [←Choices.sum];unfold Choices.answers;apply Finset.sum_congr rfl;intro a _
    have legal:Agrees ps (fun i:Fin w=>Choices.install (Choices.seed ps) Q a i.val):=by rw [Choices.materialized];exact fill_fixed ps _ 
    exact congrArg Bool.toNat (leaf_value c ps _ legal)
  have r:=Choices.returned (Q.length+1) f Q (Choices.seed ps)
  have total:=Choices.range f Q (Choices.seed ps)
  rw [votes] at r total
  have j:Q.length=(free ps).card:=Choices.slots_size ps
  change (Choices.run (Q.length+1) f Q (Choices.seed ps)).result=_ ∧ (Choices.run (Q.length+1) f Q (Choices.seed ps)).leaves=_ ∧ _
  rw [r.1,r.2,j];rw [j] at total
  refine ⟨rfl,rfl,?_⟩;rw [pow_succ];have pos:0<2^(free ps).card:=by positivity
  omega

theorem job_cost (c:Circuit (Fin w)) (ps:Pins w):
    let S:=records c;let j:=(free ps).card;let r:=job w c.gates ps (RAM.code c.table) (RAM.address c.output)
    r.steps≤2^j*(27000*S) ∧ r.steps*wordWidth S≤2^j*(540000*S)*((S+2).log2+1):=by
  let S:=records c;let Q:=Choices.missing ps;let j:=Q.length
  let f:=leaf w (RAM.code c.table) (compiled c ps).1
  have per:∀m,(f m).2≤7000*S:=leaf_cost c ps
  have branch:=Choices.cost (j+1) (7000*S) f per Q (Choices.seed ps)
  have pre: (compiled c ps).2≤19000*S:=preparation c ps
  have small:j≤w:=Choices.missing_le ps
  have nw:w+c.gates+1=S:=rfl
  have one:1≤2^j:=Nat.one_le_two_pow
  have bd:7000*S+12*(j+1)+10≤7030*S:=by omega
  have enlarge:=Nat.mul_le_mul_left (2^j) bd
  have first:(compiled c ps).2+8*w+5≤19970*S:=by omega
  have fee:19970*S≤2^j*(19970*S):=Nat.le_mul_of_pos_left _ one
  let res:=job w c.gates ps (RAM.code c.table) (RAM.address c.output)
  have result:res.steps≤2^j*(27000*S):=by
    change (compiled c ps).2+8*w+5+(Choices.run (j+1) f Q (Choices.seed ps)).steps≤_
    change (Choices.run (j+1) f Q (Choices.seed ps)).steps+(8*(j+1)+8)≤2^j*(7000*S+12*(j+1)+10) at branch
    rw [show 27000*S=7030*S+19970*S by omega,Nat.mul_add];omega
  have word:wordWidth S≤20*((S+2).log2+1):=by unfold wordWidth;omega
  change res.steps≤_ ∧ res.steps*wordWidth S≤_
  rw [←Choices.slots_size ps]
  refine ⟨result,(Nat.mul_le_mul result word).trans_eq ?_⟩
  ring

theorem full (c:Circuit (Fin w)) (x:Fin w→Bool):
    let ps:Pins w:=fun i=>some (x i);let r:=job w c.gates ps (RAM.code c.table) (RAM.address c.output)
    r.result=[c.eval x] ∧ r.leaves=1 ∧ r.steps*wordWidth (records c)≤540000*records c*((records c+2).log2+1):=by
  let ps:Pins w:=fun i=>some (x i);have h:=job_value c ps;have fee:=(job_cost c ps).2
  have j:(free ps).card=0:=by simp [ps,free]
  have c_:count c ps=(c.eval x).toNat:=pinned_count c x
  dsimp only at h fee ⊢;rw [j,c_] at h;rw [j,pow_zero,one_mul] at fee
  change _ ∧ _ ∧ _;refine ⟨h.1.trans ?_,by simpa using h.2.1,fee⟩
  cases c.eval x <;>rfl

end Paper7.NativeHardPins.Physical
#print axioms Paper7.NativeHardPins.Physical.job_value
#print axioms Paper7.NativeHardPins.Physical.job_cost
#print axioms Paper7.NativeHardPins.Physical.full

