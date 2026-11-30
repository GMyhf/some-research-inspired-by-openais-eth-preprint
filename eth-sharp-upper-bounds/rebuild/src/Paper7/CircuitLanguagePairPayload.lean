import Paper7.CircuitLanguagePairPasses
import Paper7.CircuitOracleTaggedVerifier

/-! Copy each payload cell from each independent tape. The two words
need not have equal lengths and either may be empty. -/
namespace Paper7.CircuitLanguages.Preparation.PairMedia
open Relativized Counter WordSimulation.MultiTape

theorem x_step (x y out : Word) (i : ℕ) (hi : i<x.length) :
    Travels (atEnd x y out 2 i 0) (atEnd x y (out++[x[i]]) 2 (i+1) 0) 1 := by
  let e : Edit := ⟨2,.right,.stay,.right,some x[i]⟩
  have H : choice x y out 2 i 0 out.length=some e := by simp +decide [choice,route,e,(present_bit x i hi).1,(present_bit x i hi).2]
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement] using one x y out 2 i 0 out.length e H (by simp)

theorem y_step (x y out : Word) (i : ℕ) (hi : i<y.length) :
    Travels (atEnd x y out 3 x.length i) (atEnd x y (out++[y[i]]) 3 x.length (i+1)) 1 := by
  let e : Edit := ⟨3,.stay,.right,.right,some y[i]⟩
  have H : choice x y out 3 x.length i out.length=some e := by simp +decide [choice,route,e,(present_bit y i hi).1,(present_bit y i hi).2]
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement] using one x y out 3 x.length i out.length e H (by simp)

theorem x_pass (x y out : Word) (h : ℕ) (hi : h≤x.length) :
    Travels (atEnd x y out 2 0 0) (atEnd x y (out++x.take h) 2 h 0) h := by
  induction h with
  | zero=>simp [Travels,run]
  | succ h ih=>
    have live : h<x.length := by omega
    have P := join (ih (by omega)) (x_step x y (out++x.take h) h live)
    simpa only [Nat.cast_succ,List.take_succ_eq_append_getElem live,List.append_assoc] using P

theorem y_pass (x y out : Word) (h : ℕ) (hi : h≤y.length) :
    Travels (atEnd x y out 3 x.length 0) (atEnd x y (out++y.take h) 3 x.length h) h := by
  induction h with
  | zero=>simp [Travels,run]
  | succ h ih=>
    have live : h<y.length := by omega
    have P := join (ih (by omega)) (y_step x y (out++y.take h) h live)
    simpa only [Nat.cast_succ,List.take_succ_eq_append_getElem live,List.append_assoc] using P

theorem swap (x y out : Word) : Travels (atEnd x y out 2 x.length 0) (atEnd x y out 3 x.length 0) 1 := by
  let e : Edit := ⟨3,.stay,.stay,.stay,none⟩
  have H : choice x y out 2 x.length 0 out.length=some e := by simp +decide [choice,route,e,blank]
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement] using one x y out 2 x.length 0 out.length e H (by simp [e])

theorem filled (x y : Word) : Travels (atEnd x y [] 0 0 0)
    (atEnd x y (Tagged.pairWord x y) 3 x.length y.length) (3*x.length+y.length+3) := by
  let prefix_:=Fields.unary x.length
  have A := first x y
  have B := x_pass x y prefix_ x.length le_rfl
  have C := swap x y (prefix_++x)
  have D := y_pass x y (prefix_++x) y.length le_rfl
  rw [List.take_length] at B D
  have E := join (join (join A B) C) D
  simpa only [Tagged.pairWord,prefix_,List.append_assoc,show 2*x.length+2+x.length+1+y.length=3*x.length+y.length+3 by omega] using E

end Paper7.CircuitLanguages.Preparation.PairMedia
#print axioms Paper7.CircuitLanguages.Preparation.PairMedia.filled
