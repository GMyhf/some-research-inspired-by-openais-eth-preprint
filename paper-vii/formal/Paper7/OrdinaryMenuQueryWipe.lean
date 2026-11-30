import Paper7.OrdinaryMenuQuerySubmit

/-! After the genuine oracle transition both auxiliary media return
to their initial blank contents. Each occupied byte is cleared by
one physical transition. -/
namespace Paper7.OrdinaryMenuPublic.QueryReturn
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized
open Relativized.Counter Relativized.WitnessEditor Scratch.Map FiniteOracle
theorem eraseSource (A:Word→Bool) (t:ℕ) (x y q:Word) (b:Bool) :
    Runs A t y.length (frame 2 b x y q 0 ((y.length:ℤ)-1) q.length)
      (frame 2 b x [] q 0 (-1) q.length) := by
  induction y using List.reverseRecOn generalizing t with
  | nil=>rfl
  | append_singleton y v ih=>
    let e:Edit:=⟨2,b,.stay,.left,.stay,.keep,.clear,.keep⟩
    have tag:media (y++[v]) y.length 1=true:=(before y v []).1
    have first:Runs A t 1 (frame 2 b x (y++[v]) q 0 y.length q.length)
        (frame 2 b x y q 0 ((y.length:ℤ)-1) q.length):=by
      apply FiniteOracle.Goes.one
      simpa [e,Move.int,Move.code,displacement,sub_eq_add_neg] using
        moved A t 2 b x (y++[v]) q x y q 0 y.length q.length e
          (by simp [selected,route,tag,e]) (kept _ _) (removed y v) (kept _ _)
    simpa [Nat.add_comm] using first.then_ (ih (t+1))

theorem erasePort (A:Word→Bool) (t:ℕ) (x q:Word) (b:Bool) :
    Runs A t q.length (frame 3 b x [] q 0 0 ((q.length:ℤ)-1))
      (frame 3 b x [] [] 0 0 (-1)) := by
  induction q using List.reverseRecOn generalizing t with
  | nil=>rfl
  | append_singleton q v ih=>
    let e:Edit:=⟨3,b,.stay,.stay,.left,.keep,.keep,.clear⟩
    have tag:media (q++[v]) q.length 1=true:=(before q v []).1
    have first:Runs A t 1 (frame 3 b x [] (q++[v]) 0 0 q.length)
        (frame 3 b x [] q 0 0 ((q.length:ℤ)-1)):=by
      apply FiniteOracle.Goes.one
      simpa [e,Move.int,Move.code,displacement,sub_eq_add_neg] using
        moved A t 3 b x [] (q++[v]) x [] q 0 0 q.length e
          (by simp [selected,route,tag,e]) (kept _ _) (kept _ _) (removed q v)
    simpa [Nat.add_comm] using first.then_ (ih (t+1))

theorem wiped (A:Word→Bool) (t:ℕ) (x y q:Word) (b:Bool) :
    Runs A t (y.length+q.length+2) (frame 2 b x y q 0 ((y.length:ℤ)-1) q.length)
      (frame 4 b x [] [] 1 0 0) := by
  let e:Edit:=⟨3,b,.stay,.right,.left,.keep,.keep,.keep⟩
  have turn (s:ℕ):Runs A s 1 (frame 2 b x [] q 0 (-1) q.length)
      (frame 3 b x [] q 0 0 ((q.length:ℤ)-1)):=by
    apply FiniteOracle.Goes.one
    simpa [e,Move.int,Move.code,displacement,sub_eq_add_neg] using
      moved A s 2 b x [] q x [] q 0 (-1) q.length e
        (by simp [selected,route,WitnessEditor.left_blank,e]) (kept _ _) (kept _ _) (kept _ _)
  let f:Edit:=⟨4,b,.right,.stay,.right,.keep,.keep,.keep⟩
  have begin_ (s:ℕ):Runs A s 1 (frame 3 b x [] [] 0 0 (-1)) (frame 4 b x [] [] 1 0 0):=by
    apply FiniteOracle.Goes.one
    simpa [f,Move.int,Move.code,displacement] using
      moved A s 3 b x [] [] x [] [] 0 0 (-1) f
        (by simp [selected,route,WitnessEditor.left_blank,f]) (kept _ _) (kept _ _) (kept _ _)
  have start:=eraseSource A t x y q b
  have crossing:=start.then_ (turn _)
  have done_:=crossing.then_ (erasePort A _ x q b)
  have restored:=done_.then_ (begin_ _)
  simpa only [show y.length+1+q.length+1=y.length+q.length+2 by omega] using restored
end Paper7.OrdinaryMenuPublic.QueryReturn
#print axioms Paper7.OrdinaryMenuPublic.QueryReturn.wiped
