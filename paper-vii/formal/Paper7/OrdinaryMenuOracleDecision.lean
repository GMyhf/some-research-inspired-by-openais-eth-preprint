import Paper7.OrdinaryMenuOracleClock
import Paper7.CircuitOracleRelativeClasses

/-! Polynomially bounded adaptive computation is a fixed deterministic
oracle machine on its original binary input. The first ordinary call
writes the complete initial state. Its cost and every later round are
charged in a single polynomial in the original input length. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages Relativized OracleHost NormalBarrier Scratch.Map
attribute [local irreducible] Handoff.call OracleHost.device
set_option maxHeartbeats 600000
def PolynomialDecision (A:Files.Word→Bool) (L:Language):Prop:=
  ∃V:Complexity.Verifier A,∀x,L x↔Complexity.Accept A V.device x
variable {A:Files.Word→Bool} {T:Input→ℕ} {S:Input→ℕ→Files.Word} {answer:Input→Bool}
theorem decision (init:Prints Fields.bits (fun x=>S x 0)) (positive:∀x,0<T x)
    (clock:∃a b,∀x,T x≤a*(x.1+1)^b)
    (space:∃a b,∀x j,j≤T x→(S x j).length≤a*(x.1+1)^b)
    (B:Bank A T S answer):PolynomialDecision A (fun x=>answer x=true):=by
  obtain ⟨E⟩:=engine B
  obtain ⟨c,e,small⟩:=space
  obtain ⟨a,b,short⟩:=clock
  obtain ⟨d,m,listed⟩:=prepared_size B
  let input:=fun x=>Fields.word (record (start (S x 0)))
  have ready:Prints Fields.bits (fun x=>record (start (S x 0))):=
    (NativeValueOracle.as_record (((init.tag false).tag false).tag true))
  obtain ⟨D,o,f,C,p,pre,meaning⟩:=ready
  let R:=OracleHost.device E.program E.port
  let M:=Handoff.call D o R
  let H:=fun n=>c*(n+1)^e
  let Q:=fun n=>d*(H n+2)^m
  let J:=fun n=>a*(n+1)^b
  let cost:=fun n=>J n*((1+2*Q n)*E.price (fileCapacity (H n) (Q n)))+10
  have bounded:PolyBound (fun n=>C*(n+1)^p+1+cost n):=by
    have index_:PolyBound (fun n=>n+1):=PolyBound.identity.add (PolyBound.constant 1)
    have hs:PolyBound H:=(PolyBound.constant c).mul (index_.pow e)
    have qs:PolyBound Q:=(PolyBound.constant d).mul ((hs.add (PolyBound.constant 2)).pow m)
    have js:PolyBound J:=(PolyBound.constant a).mul (index_.pow b)
    let cap:=fun n=>fileCapacity (H n) (Q n)
    have sizes:PolyBound cap:=(PolyBound.constant 8).mul ((hs.add qs).add (PolyBound.constant 5))
    have budget:PolyBound (fun n=>E.budget (cap n)):=
      (PolyBound.constant E.coefficient).mul ((sizes.add (PolyBound.constant 1)).pow E.degree)
    have fees:PolyBound (fun n=>E.price (cap n)):=(PolyBound.constant 256).mul ((sizes.add budget).add (PolyBound.constant 1))
    have rounds:=((PolyBound.constant 1).add ((PolyBound.constant 2).mul qs)).mul fees
    exact (((PolyBound.constant C).mul (index_.pow p)).add (PolyBound.constant 1)).add
      ((js.mul rounds).add (PolyBound.constant 10))
  obtain ⟨l,s,bound⟩:=bounded
  have all_ (x:Input):∃t≤l*(x.1+1)^s,
      let z:=M.execute A 0 (M.initial x) t
      M.command z=.halt ∧ M.readout z=answer x:=by
    let n:=x.1
    have hsrc:∀j≤T x,(S x j).length≤H n:=small x
    have hbatch (j:Fin (T x)):(records (B.queries ⟨x,j⟩)).length≤Q n:=
      (listed ⟨x,j⟩).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hsrc _ j.isLt.le) 2) _))
    obtain ⟨t,ct,stop_,reply⟩:=E.halted x (H n) (Q n) (positive x) hsrc hbatch
    have duration:t≤cost n:=ct.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (short x)) 10)
    obtain ⟨u,cu,halt,head,data⟩:=pre x
    have arg:f x=input x:=by simpa only [Fields.word_bits] using meaning x
    rw [arg] at data
    obtain ⟨v,cv,done,correct⟩:=Handoff.called D o R A x (input x) u t halt head data stop_
    refine ⟨v,le_trans ?_ (bound n),done,correct.trans reply⟩
    exact cv.trans (Nat.add_le_add (Nat.add_le_add_right cu 1) duration)
  let V:Complexity.Verifier A:=⟨_,_,M,l,s,fun x=>by obtain ⟨t,ht,hw,_⟩:=all_ x;exact ⟨t,ht,hw⟩⟩
  refine ⟨V,fun x=>?_⟩
  obtain ⟨t,_,stop_,word⟩:=all_ x
  change answer x=true ↔ Complexity.Accept A M x
  rw [←word]
  exact Complexity.observed x t stop_
theorem from_post (init:Prints Fields.bits (fun x=>S x 0)) (positive:∀x,0<T x)
    (clock:∃a b,∀x,T x≤a*(x.1+1)^b)
    (space:∃a b,∀x j,j≤T x→(S x j).length≤a*(x.1+1)^b)
    (step:Post A (TraceClock.from_ T S) (TraceClock.into T S))
    (readout:Prints (fun x=>S x (T x)) (fun x=>[answer x])):PolynomialDecision A (fun x=>answer x=true):=by
  obtain ⟨B⟩:=bank step readout
  exact decision init positive clock space B
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.decision
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.from_post
