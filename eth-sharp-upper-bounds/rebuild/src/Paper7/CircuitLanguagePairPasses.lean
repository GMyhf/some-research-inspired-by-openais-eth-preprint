import Paper7.CircuitLanguagePairMedia

/-! The first input is scanned once for its unary length and once for
its payload. The turn at its first blank and the return through its
left blank each consume their own actual transition. -/
namespace Paper7.CircuitLanguages.Preparation.PairMedia
open Relativized Counter WordSimulation.MultiTape

abbrev Travels (C D : Config 6 3 2) (n : ℕ) := run machine C n=D
theorem join {C D E : Config 6 3 2} {t u : ℕ} (f : Travels C D t) (g : Travels D E u) : Travels C E (t+u) := by
  change run machine C (t+u)=E
  rw [Sequential.run_add,f,g]

def atEnd (x y out : Word) (p : Fin 6) (i j : ℤ) := frame x y out p i j out.length

theorem present_bit (x : Word) (t : ℕ) (h : t<x.length) :
    RawWriter.sourceCell (Fields.word x) t 1=true ∧ RawWriter.sourceCell (Fields.word x) t 0=x[t] :=
  ⟨(at_cell (Fields.word x) t h).2,(at_cell (Fields.word x) t h).1⟩

theorem blank (x : Word) : RawWriter.sourceCell (Fields.word x) (x.length:ℤ) 1=false := after_cell (Fields.word x)

theorem addOne (x y out : Word) (i : ℕ) (j : ℤ) (hi : i<x.length) :
    Travels (atEnd x y out 0 i j) (atEnd x y (out++[true]) 0 (i+1) j) 1 := by
  let e : Edit := ⟨0,.right,.stay,.right,some true⟩
  have H : choice x y out 0 i j out.length=some e := by simp [choice,route,e,(present_bit x i hi).1]
  have S := one x y out 0 i j out.length e H (by simp)
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement] using S

theorem header (x y : Word) (h : ℕ) (hi : h≤x.length) :
    Travels (atEnd x y [] 0 0 0) (atEnd x y (List.replicate h true) 0 h 0) h := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    have P := join (ih (by omega)) (addOne x y (List.replicate h true) h 0 (by omega))
    have plus : List.replicate h true++[true]=List.replicate (h+1) true :=
      List.replicate_append_replicate (n:=h) (m:=1)
    simpa only [plus,Nat.cast_succ] using P

theorem turn (x y out : Word) (j : ℤ) : Travels (atEnd x y out 0 x.length j)
    (atEnd x y (out++[false]) 1 ((x.length:ℤ)-1) j) 1 := by
  let e : Edit := ⟨1,.left,.stay,.right,some false⟩
  have H : choice x y out 0 x.length j out.length=some e := by simp [choice,route,e,blank]
  have S := one x y out 0 x.length j out.length e H (by simp)
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement,sub_eq_add_neg] using S

theorem back (x y out : Word) (h : ℕ) (j : ℤ) (hi : h≤x.length) :
    Travels (atEnd x y out 1 ((h:ℤ)-1) j) (atEnd x y out 1 (-1) j) h := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    let e : Edit := ⟨1,.left,.stay,.stay,none⟩
    have H : choice x y out 1 h j out.length=some e := by
      simp +decide [choice,route,e,(present_bit x h (by omega)).1]
    have S := one x y out 1 h j out.length e H (by simp [e])
    have step : Travels (atEnd x y out 1 h j) (atEnd x y out 1 ((h:ℤ)-1) j) 1 := by
      simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement,sub_eq_add_neg] using S
    simpa [Nat.add_comm 1 h] using join step (ih (by omega))

theorem forward (x y out : Word) (j : ℤ) :
    Travels (atEnd x y out 1 (-1) j) (atEnd x y out 2 0 j) 1 := by
  let e : Edit := ⟨2,.right,.stay,.stay,none⟩
  have H : choice x y out 1 (-1) j out.length=some e := by simp +decide [choice,route,e,RawWriter.sourceCell]
  have S := one x y out 1 (-1) j out.length e H (by simp [e])
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement] using S

theorem first (x y : Word) : Travels (atEnd x y [] 0 0 0) (atEnd x y (Fields.unary x.length) 2 0 0) (2*x.length+2) := by
  have A := header x y x.length le_rfl
  have B := turn x y (List.replicate x.length true) 0
  have C := back x y (Fields.unary x.length) x.length 0 le_rfl
  have D := forward x y (Fields.unary x.length) 0
  have all := join (join (join A B) C) D
  simpa only [show x.length+1+x.length+1=2*x.length+2 by omega] using all

end Paper7.CircuitLanguages.Preparation.PairMedia
#print axioms Paper7.CircuitLanguages.Preparation.PairMedia.first
