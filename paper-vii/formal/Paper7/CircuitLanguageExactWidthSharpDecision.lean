import Paper7.CircuitLanguageExactWidthSharpPrint
import Paper7.CircuitLanguageExactWidthEnumerateMachine
import Paper7.CircuitLanguageExactWidthCNFOriginal

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape ReductionLanguages CircuitEncoding

theorem single_bound (xs : Word) (w K d : ℕ) (enough:w≤xs.length) (q : Word) (member:q∈Exhaust.questions xs w):
    Scratch.Map.charge q.length (K*(q.length+1)^d+5+3) 1≤Exhaust.bodyFee K d xs.length:=by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp member
  let n:=xs.length
  have len:(Exhaust.query xs w j).length=n+1+n+w:=by
    simp only [Exhaust.query,Counter.Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,Code.field_length,n];omega
  have cap:(Exhaust.query xs w j).length≤Exhaust.qbound n:=by rw [len];unfold Exhaust.qbound n at *;omega
  have pow:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) d)
  dsimp only [n] at cap pow
  unfold Scratch.Map.charge Exhaust.bodyFee;omega

theorem all_bound (xs : Word) (w K d : ℕ) (enough:w≤xs.length):
    Exhaust.anyFee (Exhaust.questions xs w) (fun n=>K*(n+1)^d)≤2^w*(Exhaust.bodyFee K d xs.length+24):=by
  let qs:=Exhaust.questions xs w
  have len:qs.length=2^w:=by simp [qs,Exhaust.questions]
  have total:=Batch.sum_le qs _ _ (single_bound xs w K d enough)
  rw [len] at total
  have ready:0<2^w:=Nat.two_pow_pos _
  change _≤2^w*(Exhaust.bodyFee K d xs.length+24)
  unfold Exhaust.anyFee Batch.fee;change (qs.map (fun q=>Scratch.Map.charge q.length (K*(q.length+1)^d+5+3) 1)).sum+3*qs.length+2+1+(3*qs.length+6+1+1)+5≤_
  rw [len,Nat.mul_add];omega

def perList (K d n : ℕ):=18*n+16+(Exhaust.bodyFee K d n+24)
theorem perList_poly (K d : ℕ):PolyBound (perList K d):=by
  let init:=((PolyBound.constant 18).mul PolyBound.identity).add (PolyBound.constant 16)
  exact init.add ((Exhaust.body_poly K d).add (PolyBound.constant 24))

theorem listed:∃M : Decider,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),let z:=ExplicitFile.word c
    ExactWidth.Decision M (Fields.word z) (∃y,c.eval y=true) (2^w*(K*(z.length+1)^d)):=by
  obtain ⟨a,b,test⟩:=Exhaust.pointwise
  obtain ⟨K,d,price⟩:=perList_poly a b
  refine ⟨call device port (Exhaust.anyMachine (ExplicitFile.checker true)),K,d,?_⟩;intro w c
  let z:=ExplicitFile.word c;let qs:=Exhaust.questions z w;let E:=2^w
  have width_:w≤z.length:=by simp [z,ExplicitFile.word,Fields.unary]
  have positive:0<E:=Nat.two_pow_pos _
  have verify:=Exhaust.any_run (ExplicitFile.checker true) qs Exhaust.response (fun n=>a*(n+1)^b) (fun q _=>test q)
  obtain ⟨u,lu,stop,bit⟩:=verify
  have decision:ExactWidth.Decision (Exhaust.anyMachine (ExplicitFile.checker true)) (Fields.word (Scratch.Map.records qs))
      (∃y,c.eval y=true) (E*(Exhaust.bodyFee a b z.length+24)):=by
    exact ⟨u,lu.trans (all_bound z w a b width_),stop,(congrArg (fun b:Bool=>b=true) bit).to_iff.trans (Exhaust.covered c)⟩
  obtain ⟨t,lt,valid⟩:=ExactWidth.through (printed w (Code.write c)) decision Iff.rfl
  have initial:3*w+5≤E*(3*z.length+5):=(by omega : 3*w+5≤3*z.length+5).trans (Nat.le_mul_of_pos_left _ positive)
  have rest:E*(10*z.length+5*w+10)≤E*(15*z.length+10):=Nat.mul_le_mul_left _ (by omega)
  have add:=Nat.add_le_add initial rest
  have clock:work z.length w+1+E*(Exhaust.bodyFee a b z.length+24)≤E*perList a b z.length:=by
    have merge:E*(3*z.length+5)+E*(15*z.length+10)=E*(18*z.length+15):=by
      rw [←Nat.mul_add];exact congrArg (E*·) (by omega)
    rw [merge] at add
    have bound:=add.trans (Nat.mul_le_mul_left E (show 18*z.length+15≤18*z.length+16 by omega))
    have line:work z.length w+1≤E*(18*z.length+16):=by
      change 3*w+4+E*(10*z.length+5*w+10)+1≤_;omega
    exact (Nat.add_le_add_right line _).trans_eq (Nat.mul_add ..).symm
  exact ⟨t,(lt.trans clock).trans (Nat.mul_le_mul_left _ (price z.length)),valid⟩

theorem original_decision:∃M : Decider,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),let xs:=Code.write c
    ExactWidth.Decision M (Fields.word xs) (∃y,c.eval y=true) (2^w*(K*(xs.length+w+2)^d)):=by
  obtain ⟨D,a,b,solve⟩:=listed
  let base:=PolyBound.identity.add (PolyBound.constant 1)
  let F:=fun n : ℕ=>100*(n+1)^2+1+a*(n+1)^b
  have poly:PolyBound F:=(((PolyBound.constant 100).mul (base.pow 2)).add (PolyBound.constant 1)).add ((PolyBound.constant a).mul (base.pow b))
  obtain ⟨K,d,ub⟩:=poly
  refine ⟨call Listings.machine Listings.out D,K,d,?_⟩;intro w c
  let n:=(Code.write c).length+w+1
  have sz:(ExplicitFile.word c).length=n:=by simp [ExplicitFile.word,Fields.unary,n];omega
  obtain ⟨t,lt,actual⟩:=ExactWidth.through (Listings.listed c) (solve c) Iff.rfl
  rw [sz] at lt
  have first:100*(n+1)^2+1≤2^w*(100*(n+1)^2+1):=Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have total:=Nat.add_le_add_right first (2^w*(a*(n+1)^b))
  rw [←Nat.mul_add] at total
  exact ⟨t,(lt.trans total).trans (Nat.mul_le_mul_left _ (ub n)),actual⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.original_decision

