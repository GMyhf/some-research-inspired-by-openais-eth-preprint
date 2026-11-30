import Paper7.CircuitLanguageExactWidthSharpMass
import Paper7.CircuitLanguageExactWidthSharpTally

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape Counter ReductionLanguages CircuitEncoding

def foldCost (w : ℕ):=200*(w+2)^2+2*w+12
theorem fold_bound (ys : Word) (w : ℕ) (size_:ys.length=2^w):
    3*ys.length+2+numberFee (ys.count true) (Fields.width (ys.count true))+(Fields.natField (ys.count true)).length+4≤2^w*foldCost w:=by
  let n:=ys.count true;let E:=2^w
  have count:n≤E:=(List.count_le_length (a:=true) (l:=ys)).trans size_.le
  have Epos:0<E:=Nat.two_pow_pos _
  have b:=digit_bound n w count
  have first:=numeral_budget n (Fields.width n)
  have big:100*(n+1)*(Fields.width n+1)^2≤E*(200*(w+2)^2):=calc
    _ ≤ 100*(2*E)*(w+2)^2:=Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 2)
    _ = _:=by ring
  have bits_:(Fields.natField n).length≤2*w+3:=by rw [Fields.field_size];omega
  have extra:2*w+12≤E*(2*w+12):=Nat.le_mul_of_pos_left _ Epos
  have countBase:3*E+2*w+9≤E*(2*w+12):=by
    rw [Nat.mul_add];have lo:2*w≤E*(2*w):=Nat.le_mul_of_pos_left _ Epos;omega
  change 3*ys.length+2+numberFee n (Fields.width n)+(Fields.natField n).length+4≤E*foldCost w
  rw [size_];change 3*E+2+_+_+4≤_
  unfold foldCost;rw [show 200*(w+2)^2+2*w+12=200*(w+2)^2+(2*w+12) by omega,Nat.mul_add];omega

theorem answers (D : Decider) (T : ℕ→ℕ) (f : Word→Bool) (qs : List Word) (B : ℕ)
    (run_:∀q∈qs,Exhaust.Actual D (Fields.word q) (f q) (T q.length))
    (each:∀q∈qs,Scratch.Map.charge q.length (T q.length+3) 1≤B):
    Decoder.At (Batch.driver D) (Batch.out D) (Fields.word (Scratch.Map.records qs)) (Fields.word (Batch.encoded (qs.map f)))
      (qs.length*B+3*qs.length+2):=by
  let ys:=qs.map f
  have valid (q : Word) (mem:q∈qs):Scratch.Map.Valid (DecisionOutput.device D) (DecisionOutput.destination D)
      id (fun z=>[f z]) (fun z=>T z.length+3) q:=by
    obtain ⟨u,le,stop,answer⟩:=run_ q mem
    obtain ⟨v,lv,done,head,file⟩:=DecisionOutput.printed D (Fields.word q) u stop
    rw [answer] at file
    exact ⟨v,lv.trans (Nat.add_le_add_right le 3),done,head,file⟩
  obtain ⟨v,lv,done,home,bytes⟩:=Scratch.Map.executes (DecisionOutput.device D) (DecisionOutput.destination D)
    qs id (fun z=>[f z]) (fun z=>T z.length+3) valid
  have raw:Scratch.Map.media id qs=Scratch.Map.records qs:=by simp [Scratch.Map.media]
  have result:Scratch.Map.media (fun z=>[f z]) qs=Batch.encoded ys:=by simp [Batch.encoded,Scratch.Map.media,ys,List.map_map,Function.comp_def]
  rw [raw] at done home bytes
  rw [result] at bytes
  rw [result,Batch.length,show ys.length=qs.length from List.length_map f] at lv
  have sum_:=Batch.sum_le qs _ B each
  change v≤(qs.map (fun q=>Scratch.Map.charge q.length (T q.length+3) 1)).sum+3*qs.length+2 at lv
  exact ⟨v,by omega,done,home,bytes⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.answers
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.fold_bound

