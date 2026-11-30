import Paper7.CircuitLanguagePairPayload

/-! Rewind the complete paired output on its own tape and halt with
every emitted position represented by the ordinary two-track source
encoding. The resulting heads on the two input tapes are unneeded. -/
namespace Paper7.CircuitLanguages.Preparation.PairMedia
open Relativized Counter WordSimulation.MultiTape

theorem spin (x y out : Word) : Travels (atEnd x y out 3 x.length y.length)
    (frame x y out 4 x.length y.length ((out.length:ℤ)-1)) 1 := by
  let e : Edit := ⟨4,.stay,.stay,.left,none⟩
  have H : choice x y out 3 x.length y.length out.length=some e := by simp +decide [choice,route,e,blank]
  simpa [Travels,run,atEnd,e,extend,Move.int,Move.code,displacement,sub_eq_add_neg] using
    one x y out 3 x.length y.length out.length e H (by simp [e])

theorem reverse_output (x y out : Word) (t : ℕ) (valid : t≤out.length) :
    Travels (frame x y out 4 x.length y.length ((t:ℤ)-1)) (frame x y out 4 x.length y.length (-1)) t := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    let e : Edit := ⟨4,.stay,.stay,.left,none⟩
    have real_ : outTape out.reverse (t:ℤ) 1=true := present out.reverse ⟨t,by simp;omega⟩
    have H : choice x y out 4 x.length y.length t=some e := by simp +decide [choice,route,e,real_]
    have step : Travels (frame x y out 4 x.length y.length t) (frame x y out 4 x.length y.length ((t:ℤ)-1)) 1 := by
      simpa [Travels,run,e,extend,Move.int,Move.code,displacement,sub_eq_add_neg] using
        one x y out 4 x.length y.length t e H (by simp [e])
    simpa [Nat.add_comm 1 t] using join step (ih (by omega))

theorem stop (x y out : Word) : Travels (frame x y out 4 x.length y.length (-1))
    (frame x y out 5 x.length y.length 0) 1 := by
  let e : Edit := ⟨5,.stay,.stay,.right,none⟩
  have H : choice x y out 4 x.length y.length (-1)=some e := by
    simp +decide [choice,route,e,left_blank out.reverse (-1) (by decide)]
  simpa [Travels,run,e,extend,Move.int,Move.code,displacement] using
    one x y out 4 x.length y.length (-1) e H (by simp [e])

def start (x y : Word) := atEnd x y [] 0 0 0
def finish (x y : Word) := frame x y (Tagged.pairWord x y) 5 x.length y.length 0
def fee (m n : ℕ) := 5*m+2*n+6

theorem complete (x y : Word) : run machine (start x y) (fee x.length y.length)=finish x y ∧
    machine.table[WordSimulation.MultiTape.code (WordSimulation.MultiTape.read (finish x y))]=none := by
  let z := Tagged.pairWord x y
  have A := filled x y
  have B := spin x y z
  have C := reverse_output x y z z.length le_rfl
  have D := stop x y z
  have len : z.length=x.length+1+x.length+y.length := by simp [z,Tagged.pairWord,Fields.unary];omega
  have whole := join (join (join A B) C) D
  refine ⟨?_,?_⟩
  · rw [show fee x.length y.length=3*x.length+y.length+3+1+z.length+1 by unfold fee;omega]
    exact whole
  · rw [finish,table];simp +decide [choice,route]

end Paper7.CircuitLanguages.Preparation.PairMedia
#print axioms Paper7.CircuitLanguages.Preparation.PairMedia.complete
