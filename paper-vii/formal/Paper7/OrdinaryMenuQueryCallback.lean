import Paper7.OrdinaryMenuQueryWipe

/-! The physical callback returns an ordinary framed state. Its first
payload bit records that the call finished. Its second payload bit
is the answer to the exact submitted word. -/
namespace Paper7.OrdinaryMenuPublic.QueryReturn
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized
open Relativized.Counter Relativized.WitnessEditor Scratch.Map FiniteOracle
private abbrev saved (p b:Bool) (x:Word) := record (p::b::x)
theorem replyWritten (A:Word→Bool) (t:ℕ) (x:Word) (b:Bool) :
    Runs A t 5 (frame 4 b (saved false false x) [] [] 1 0 0)
      (frame 9 b (saved true b x) [] [] 0 0 0) := by
  let e:Edit:=⟨5,b,.right,.stay,.stay,.set true,.keep,.keep⟩
  have tag:Writes (saved false false x) (saved true false x) 1 (.set true):=
    replaceAt [true] (true::false::(pairs x++[false])) false true
  have s₁:Runs A t 1 (frame 4 b (saved false false x) [] [] 1 0 0)
      (frame 5 b (saved true false x) [] [] 2 0 0):=by
    apply FiniteOracle.Goes.one
    simpa [e,Move.int,Move.code,displacement] using moved A t 4 b _ [] [] _ [] [] 1 0 0 e rfl tag (kept _ _) (kept _ _)
  let f:Edit:=⟨6,b,.right,.stay,.stay,.keep,.keep,.keep⟩
  have s₂ (u:ℕ):Runs A u 1 (frame 5 b (saved true false x) [] [] 2 0 0)
      (frame 6 b (saved true false x) [] [] 3 0 0):=by
    apply FiniteOracle.Goes.one
    simpa [f,Move.int,Move.code,displacement] using moved A u 5 b _ [] [] _ [] [] 2 0 0 f rfl (kept _ _) (kept _ _) (kept _ _)
  let g:Edit:=⟨7,b,.left,.stay,.stay,.set b,.keep,.keep⟩
  have answer:Writes (saved true false x) (saved true b x) 3 (.set b):=
    replaceAt [true,true,true] (pairs x++[false]) false b
  have s₃ (u:ℕ):Runs A u 1 (frame 6 b (saved true false x) [] [] 3 0 0)
      (frame 7 b (saved true b x) [] [] 2 0 0):=by
    apply FiniteOracle.Goes.one
    simpa [g,Move.int,Move.code,displacement] using moved A u 6 b _ [] [] _ [] [] 3 0 0 g rfl answer (kept _ _) (kept _ _)
  let h:Edit:=⟨8,b,.left,.stay,.stay,.keep,.keep,.keep⟩
  have s₄ (u:ℕ):Runs A u 1 (frame 7 b (saved true b x) [] [] 2 0 0)
      (frame 8 b (saved true b x) [] [] 1 0 0):=by
    apply FiniteOracle.Goes.one
    simpa [h,Move.int,Move.code,displacement] using moved A u 7 b _ [] [] _ [] [] 2 0 0 h rfl (kept _ _) (kept _ _) (kept _ _)
  let j:Edit:=⟨9,b,.left,.stay,.stay,.keep,.keep,.keep⟩
  have s₅ (u:ℕ):Runs A u 1 (frame 8 b (saved true b x) [] [] 1 0 0)
      (frame 9 b (saved true b x) [] [] 0 0 0):=by
    apply FiniteOracle.Goes.one
    simpa [j,Move.int,Move.code,displacement] using moved A u 8 b _ [] [] _ [] [] 1 0 0 j rfl (kept _ _) (kept _ _) (kept _ _)
  let f₁:=frame 4 b (saved false false x) [] [] 1 0 0
  let f₂:=frame 5 b (saved true false x) [] [] 2 0 0
  let f₃:=frame 6 b (saved true false x) [] [] 3 0 0
  let f₄:=frame 7 b (saved true b x) [] [] 2 0 0
  let f₅:=frame 8 b (saved true b x) [] [] 1 0 0
  let f₆:=frame 9 b (saved true b x) [] [] 0 0 0
  have p₂:Runs A t 2 f₁ f₃:=FiniteOracle.Goes.then_ (R:=device) (A:=A) (elapsed:=t)
    (t:=1) (u:=1) (x:=f₁) (y:=f₂) (z:=f₃) s₁ (s₂ _)
  have p₃:Runs A t 3 f₁ f₄:=FiniteOracle.Goes.then_ (R:=device) (A:=A) (elapsed:=t)
    (t:=2) (u:=1) (x:=f₁) (y:=f₃) (z:=f₄) p₂ (s₃ _)
  have p₄:Runs A t 4 f₁ f₅:=FiniteOracle.Goes.then_ (R:=device) (A:=A) (elapsed:=t)
    (t:=3) (u:=1) (x:=f₁) (y:=f₄) (z:=f₅) p₃ (s₄ _)
  exact FiniteOracle.Goes.then_ (R:=device) (A:=A) (elapsed:=t)
    (t:=4) (u:=1) (x:=f₁) (y:=f₅) (z:=f₆) p₄ (s₅ _)

theorem callback (A:Word→Bool) (t:ℕ) (x q:Word) :
    Runs A t (5*q.length+8) (frame 0 false (record (false::false::x)) (record q) [] 0 0 0)
      (frame 9 (A q) (record (true::A q::x)) [] [] 0 0 0) := by
  have actual:=first_half A t (saved false false x) q
  have clean:=actual.then_ (wiped A _ (saved false false x) (pairs q) q (A q))
  have final_:=clean.then_ (replyWritten A _ x (A q))
  simpa only [pairs_size,show 2*q.length+1+(2*q.length+q.length+2)+5=5*q.length+8 by omega] using final_
end Paper7.OrdinaryMenuPublic.QueryReturn
#print axioms Paper7.OrdinaryMenuPublic.QueryReturn.callback
