import Paper7.OrdinaryMenuOracleDecision

/-! A single genuine nonadaptive batch and its ordinary continuation
give a polynomial-time decision by the public finite oracle machine.
The sole transition writes the answer before the verifier halts. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
open ReductionLanguages Relativized NormalBarrier
variable {A:Files.Word→Bool} (answer:Input→Bool)
private theorem post_reindex {α β:Type} {s v:α→Files.Word} (h:Post A s v) (f:β→α):
    Post A (s∘f) (v∘f):=by
  obtain ⟨reply,⟨qs,prepare,equal⟩,finish⟩:=h
  exact ⟨reply∘f,⟨qs∘f,prepare.reindex f,fun x=>equal (f x)⟩,finish.reindex f⟩
private def oneTime (_:Input):ℕ:=1
private def oneState (x:Input) (j:ℕ):Files.Word:=if j=0 then Fields.bits x else [answer x]
theorem one_round (p:Post A Fields.bits (fun x=>[answer x])):PolynomialDecision A (fun x=>answer x=true):=by
  let S:=oneState answer
  have orig (v:Visit oneTime):TraceClock.from_ oneTime S v=false::Fields.bits v.1:=by
    simp [TraceClock.from_,S,oneState]
  have final_ (v:Visit oneTime):TraceClock.into oneTime S v=true::[answer v.1]:=by
    simp [TraceClock.into,S,oneState,oneTime]
  let src:=TraceClock.from_ oneTime S
  have bare:Prints src (fun v=>Fields.bits v.1):=by
    have same:src=(fun v:Visit oneTime=>false::Fields.bits v.1):=funext orig
    rw [same];exact dropOne (fun _=>false) _
  have task:Post A src (fun v=>[answer v.1]):=
    Post.before bare (post_reindex p (fun v:Visit oneTime=>v.1))
  have step:Post A src (TraceClock.into oneTime S):=
    (task.after ((copy (fun v:Visit oneTime=>[answer v.1])).tag true).computes).congr (fun v=>(final_ v).symm)
  have read:Prints (fun x=>S x (oneTime x)) (fun x=>[answer x]):=copy _
  apply from_post (T:=oneTime) (S:=S) (copy Fields.bits) (fun _=>Nat.zero_lt_one) _ _ step read
  · exact ⟨1,0,fun x=>by simp [oneTime]⟩
  · refine ⟨1,1,fun x j _=>?_⟩
    simp only [S,oneState,pow_one,one_mul]
    split
    · simp [Fields.bits]
    · simp
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.one_round
