import Paper7.NativeDfsPolynomialChoice
import Paper7.NativeDfsFileForward

/-! A false public flag skips an external program entirely. A true flag runs it
once. The source-dependent polynomial is independent of its clock and space. -/
namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem guarded {α:Type u} (src:α→Word) (gate:α→Bool) (flag:Prints src (fun x=>[gate x])) (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀x y t W,
      (gate x=true→FileCall.Returns D d (Fields.word (src x)) (Fields.word y) t W)→
      let P:=C*((src x).length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word (src x)) (Fields.word (if gate x then y else [])) u (P+W):=by
  let on:=fun x=>true::src x;let off:=fun x=>false::src x;let marked:=fun x=>gate x::src x
  obtain ⟨R,r,A,a,apply_⟩:=forward (dropOne (fun _:α=>true) src) D d
  obtain ⟨L,l,B,b,skip⟩:=(constant off []).returns
  have marked_:Prints src marked:=flag.append (copy src)
  obtain ⟨Z,o,J,j,to_⟩:=forward marked_ (Choice.program L l R r) (Choice.output L l R r)
  have fee:PolyBound (fun n=>J*(n+1)^j+1+3*(n+1)+7+A*(n+2)^a+1+B*(n+2)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,bound⟩:=fee;refine ⟨Z,o,C,e,?_⟩
  intro x y t W live
  let n:=(src x).length;let Q:=A*(n+2)^a+1+B*(n+2)^b;let P:=C*(n+1)^e
  let answer:=if gate x then y else []
  have branches:∃u≤Q+t,if Choice.Ports.observed (Fields.word (marked x)) then
      FileCall.Returns R r (Fields.word (marked x)) (Fields.word answer) u (Q+W)
    else FileCall.Returns L l (Fields.word (marked x)) (Fields.word answer) u (Q+W):=by
    rw [show Choice.Ports.observed (Fields.word (marked x))=gate x from Choice.observed_bit ..]
    cases h:gate x with
    | false=>
      obtain ⟨v,hv,done_⟩:=skip x
      have ltime:v≤B*(n+2)^b:=hv
      refine ⟨v,by dsimp only [Q];omega,?_⟩
      change FileCall.Returns L l (Fields.word (marked x)) (Fields.word answer) v (Q+W)
      simp only [marked,answer,h,Bool.false_eq_true,if_false]
      exact space_mono done_ (by dsimp only [Q];omega)
    | true=>
      obtain ⟨v,hv,done_⟩:=apply_ x (Fields.word y) t W (live h)
      change v≤A*(n+2)^a+1+t at hv
      refine ⟨v,by dsimp only [Q];omega,?_⟩
      change FileCall.Returns R r (Fields.word (marked x)) (Fields.word answer) v (Q+W)
      simp only [marked,answer,h,if_true]
      apply space_mono done_;change max (A*(n+2)^a) W≤Q+W;dsimp only [Q];omega
  obtain ⟨u,hu,ok⟩:=branches
  obtain ⟨v,hv,joined⟩:=Choice.selected L l R r (Fields.word (marked x)) (Fields.word answer) u (Q+W) ok
  obtain ⟨z,hz,done_⟩:=to_ x _ v _ joined
  have bill:J*(n+1)^j+1+3*(n+1)+7+Q≤P:=by dsimp only [Q,P];simpa only [Nat.add_assoc] using bound n
  change v≤3*(n+1)+7+u at hv
  change z≤J*(n+1)^j+1+v at hz
  refine ⟨z,by change z≤P+t;omega,space_mono done_ ?_⟩
  change max (J*(n+1)^j) (max (3*(n+1)+5) (Q+W))≤P+W;omega

end Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.guarded
