import Paper7.CircuitLanguageExactWidthEnumeratePrinter
import Paper7.CircuitLanguageExactWidthEnumerateCost
import Paper7.CircuitLanguageExactWidthEquivalence

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open ReductionLanguages Relativized WordSimulation.MultiTape

def padFee (n : ℕ):=3*n+5+1+30*(n+n+2)^2+1+(5*n+2*n+6)

theorem pad_poly:PolyBound padFee:=by
  let I:=PolyBound.identity
  let one:=PolyBound.constant 1
  let three:=(PolyBound.constant 3).mul I
  let post:=(((PolyBound.constant 5).mul I).add ((PolyBound.constant 2).mul I)).add (PolyBound.constant 6)
  let exp_:=(PolyBound.constant 30).mul (((I.add I).add (PolyBound.constant 2)).pow 2)
  let prepare:=((three.add (PolyBound.constant 5)).add one).add exp_
  exact (prepare.add one).add post

theorem exhaustive:∃M : Decider,∃C d : ℕ,∀(w : ℕ) (c : CircuitEncoding.Circuit (Fin w)),
    let x:=Fields.word (ExplicitFile.word c)
    ExactWidth.Decision M x (∃y,c.eval y=true) (C*(x.1+2^w+2)^d):=by
  obtain ⟨P,i,a,b,print⟩:=printer
  obtain ⟨K,j,run_⟩:=pointwise
  let middle:=fun n : ℕ=>a*(3*n+2)^b
  let total:=fun n : ℕ=>padFee n+1+middle n+1+batchFee K j n
  have poly:PolyBound total:=by
    let one:=PolyBound.constant 1
    let m:=(PolyBound.constant a).mul ((((PolyBound.constant 3).mul PolyBound.identity).add (PolyBound.constant 2)).pow b)
    exact ((((pad_poly.add one).add m).add one).add (batch_poly K j))
  obtain ⟨C,d,paid⟩:=poly
  refine ⟨call (call pairMachine pairPort P) (slot pairPort i) (anyMachine (ExplicitFile.checker true)),C,d,?_⟩
  intro w c
  let z:=ExplicitFile.word c
  let x:=Fields.word z
  let E:=2^w
  let n:=x.1+E+1
  let ss:=Fields.word (source w z)
  let qs:=questions z w
  have length_:x.1=z.length:=rfl
  have uh:w≤x.1:=by change w≤(Fields.unary w++CircuitEncoding.Code.write c).length;simp [Fields.unary]
  have en:E≤n:=by unfold n;omega
  have zn:x.1≤n:=(Nat.le_add_right x.1 E).trans (Nat.le_succ _)
  have cap:w≤n:=uh.trans zn
  have padEnough:3*x.1+5+1+30*(E+w+2)^2+1+(5*E+2*x.1+6)≤padFee n:=by
    have h:30*(E+w+2)^2≤30*(n+n+2)^2:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    unfold padFee;omega
  have first:Decoder.At pairMachine pairPort x ss (padFee n):=by
    obtain ⟨t,ht,rest⟩:=source_file w (CircuitEncoding.Code.write c)
    exact ⟨t,ht.trans padEnough,rest⟩
  have sourceSize:ss.1≤3*n+1:=by change (source w z).length≤_;rw [source_parts,List.length_append,prefix_size];change 2*E+1+z.length≤_;omega
  have room:a*(ss.1+1)^b≤middle n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have list_:Decoder.At P i ss (Fields.word (Scratch.Map.records qs)) (middle n):=by
    obtain ⟨u,hu,rest⟩:=print w (CircuitEncoding.Code.write c)
    exact ⟨u,hu.trans room,rest⟩
  have decision:ExactWidth.Decision (anyMachine (ExplicitFile.checker true)) (Fields.word (Scratch.Map.records qs)) (∃y,c.eval y=true) (batchFee K j n):=by
    obtain ⟨t,ht,stop,answer⟩:=any_run (ExplicitFile.checker true) qs response (fun sz=>K*(sz+1)^j) (fun q _=>run_ q)
    have limit:=batch_paid w z K j n cap (length_ ▸ zn) en
    exact ⟨t,ht.trans limit,stop,(congrArg (fun q:Bool=>q=true) answer).to_iff.trans (covered c)⟩
  obtain ⟨t,ht,halt⟩:=ExactWidth.through (Decoder.thenAt first list_) decision Iff.rfl
  exact ⟨t,ht.trans (paid n),halt⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.exhaustive

