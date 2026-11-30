import Paper7.CircuitLanguageExactWidthSharpCountCalls

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape ReductionLanguages CircuitEncoding

theorem work_le (n w : ℕ) (small:w≤n):work n w≤2^w*(18*n+14):=by
  let E:=2^w
  have pos:0<E:=Nat.two_pow_pos _
  have left:3*w+4≤E*(3*n+4):=(by omega : 3*w+4≤3*n+4).trans (Nat.le_mul_of_pos_left _ pos)
  have right:=Nat.mul_le_mul_left E (show 10*n+5*w+10≤15*n+10 by omega)
  have all_:=Nat.add_le_add left right
  rw [←Nat.mul_add,show 3*n+4+(15*n+10)=18*n+14 by omega] at all_;exact all_

def countCost (K d n : ℕ):=18*n+14+1+(Exhaust.bodyFee K d n+5)+1+foldCost n
theorem count_poly (K d : ℕ):PolyBound (countCost K d):=by
  let I:=PolyBound.identity;let one:=PolyBound.constant 1
  let pre:=((PolyBound.constant 18).mul I).add (PolyBound.constant 14)
  let back:=(((PolyBound.constant 200).mul ((I.add (PolyBound.constant 2)).pow 2)).add ((PolyBound.constant 2).mul I)).add (PolyBound.constant 12)
  exact ((((pre.add one).add ((Exhaust.body_poly K d).add (PolyBound.constant 5))).add one).add back)

theorem listed_count:∃M : Decider,∃out : Fin M.k,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),let z:=ExplicitFile.word c
    Decoder.At M out (Fields.word z) (Fields.word (Fields.natField (acceptingCount c))) (2^w*(K*(z.length+1)^d)):=by
  obtain ⟨K,d,verify⟩:=Exhaust.pointwise
  obtain ⟨a,b,P⟩:=count_poly K d
  let V:=ExplicitFile.checker true;let Map:=Batch.driver V
  let stage:=call device port Map;let port':=Preparation.slot port (Batch.out V)
  refine ⟨call stage port' Tally.tallier,Preparation.slot port' Tally.tallyPort,a,b,?_⟩;intro w c
  let z:=ExplicitFile.word c;let qs:=Exhaust.questions z w;let ys:=votes c;let E:=2^w;let n:=z.length
  have enough:w≤n:=by simp [z,n,ExplicitFile.word,Fields.unary]
  have pos:0<E:=Nat.two_pow_pos _
  have fee (q : Word) (hq:q∈qs):Scratch.Map.charge q.length (K*(q.length+1)^d+3) 1≤Exhaust.bodyFee K d n:=by
    have h:=single_bound z w K d enough q hq
    unfold Scratch.Map.charge at h ⊢;change _≤Exhaust.bodyFee K d z.length;omega
  have first:=printed w (Code.write c)
  have map_:=answers V (fun n=>K*(n+1)^d) Exhaust.response qs (Exhaust.bodyFee K d n) (fun q _=>verify q) fee
  have third:=Tally.file ys
  have total:=Decoder.thenAt (Decoder.thenAt first map_) third
  have count:ys.count true=acceptingCount c:=vote_count ..
  rw [count] at total
  have eq:qs.length=E:=by simp [qs,E,Exhaust.questions]
  have eq':ys.length=E:=vote_length c
  have W:work n w≤E*(18*n+14):=work_le n w enough
  have M:E*Exhaust.bodyFee K d n+3*E+2≤E*(Exhaust.bodyFee K d n+5):=by rw [Nat.mul_add];omega
  have F:=fold_bound ys w eq'
  have mon:foldCost w≤foldCost n:=by unfold foldCost;gcongr
  have finish:=F.trans (Nat.mul_le_mul_left E mon);rw [count] at finish
  obtain ⟨t,lt,actual⟩:=total
  change t≤work n w+1+(qs.length*Exhaust.bodyFee K d n+3*qs.length+2)+1+
    (3*ys.length+2+numberFee (acceptingCount c) (Fields.width (acceptingCount c))+(Fields.natField (acceptingCount c)).length+4) at lt
  rw [eq] at lt
  have budget:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add W (show 1≤E*1 by omega)) M) (show 1≤E*1 by omega)) finish
  rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add,←Nat.mul_add] at budget
  exact ⟨t,(lt.trans budget).trans (Nat.mul_le_mul_left _ (P n)),actual⟩

theorem original_count:∃M : Decider,∃out : Fin M.k,∃K d : ℕ,∀{w : ℕ} (c : Circuit (Fin w)),let xs:=Code.write c
    Decoder.At M out (Fields.word xs) (Fields.word (Fields.natField (acceptingCount c))) (2^w*(K*(xs.length+w+2)^d)):=by
  obtain ⟨D,o,a,b,solve⟩:=listed_count
  let base:=PolyBound.identity.add (PolyBound.constant 1)
  let F:=fun n : ℕ=>100*(n+1)^2+1+a*(n+1)^b
  have poly:PolyBound F:=(((PolyBound.constant 100).mul (base.pow 2)).add (PolyBound.constant 1)).add ((PolyBound.constant a).mul (base.pow b))
  obtain ⟨K,d,ub⟩:=poly
  refine ⟨call Listings.machine Listings.out D,Preparation.slot Listings.out o,K,d,?_⟩;intro w c
  let n:=(Code.write c).length+w+1
  have sz:(ExplicitFile.word c).length=n:=by simp [ExplicitFile.word,Fields.unary,n];omega
  obtain ⟨t,lt,actual⟩:=Decoder.thenAt (Listings.listed c) (solve c)
  rw [sz] at lt
  have first:100*(n+1)^2+1≤2^w*(100*(n+1)^2+1):=Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have total:=Nat.add_le_add_right first (2^w*(a*(n+1)^b))
  rw [←Nat.mul_add] at total
  exact ⟨t,(lt.trans total).trans (Nat.mul_le_mul_left _ (ub n)),actual⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.original_count

