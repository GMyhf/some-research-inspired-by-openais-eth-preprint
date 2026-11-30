import Paper7.CircuitLanguageExactWidthSharpMachine

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape ReductionLanguages FiniteControl

theorem leftD:displacement 0=(-1:ℤ):=rfl
theorem stayD:displacement 1=(0:ℤ):=rfl
theorem rightD:displacement 2=(1:ℤ):=rfl

theorem moving (xs ys text : Word) (p q : Pc) (i j h : ℤ) (a b c : Fin 3)
    (ok:rule p (wordCell xs i) (wordCell ys j) (wordCell text h)=some (motion q a b c)):
    Travel xs ⟨p,i,j,h,ys,text⟩ ⟨q,i+displacement a,j+displacement b,h+displacement c,ys,text⟩ 1:=
  one xs ⟨p,i,j,h,ys,text⟩ (motion q a b c) ys text ok (keep ..) (keep ..)

theorem stillOut (xs ys text : Word) (p q : Pc) (i j : ℤ) (a b : Fin 3)
    (ok:rule p (wordCell xs i) (wordCell ys j) (wordCell text text.length)=some (motion q a b 1)):
    Travel xs (at_ p i j ys text) (at_ q (i+displacement a) (j+displacement b) ys text) 1:=by
  simpa only [at_,displacement,add_zero] using moving xs ys text p q i j text.length a b 1 ok

theorem emitting (xs ys text : Word) (p q : Pc) (i j : ℤ) (a b : Fin 3) (bit : Bool)
    (ok:rule p (wordCell xs i) (wordCell ys j) (wordCell text text.length)=some (printing q a b bit)):
    Travel xs (at_ p i j ys text) (at_ q (i+displacement a) (j+displacement b) ys (text++[bit])) 1:=by
  have h:=one xs (at_ p i j ys text) (printing q a b bit) ys (text++[bit]) ok (keep ..) (append_cell ..)
  simpa only [at_,printing,displacement,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using h

theorem changing (xs ys ys' text : Word) (p q : Pc) (i j : ℤ) (a b : Fin 3) (bit : Bool)
    (ok:rule p (wordCell xs i) (wordCell ys j) (wordCell text text.length)=some (marking q a b bit))
    (write_:alter ys j (some bit)=wordCell ys'):
    Travel xs (at_ p i j ys text) (at_ q (i+displacement a) (j+displacement b) ys' text) 1:=by
  have h:=one xs (at_ p i j ys text) (marking q a b bit) ys' text ok write_ (keep ..)
  simpa only [at_,marking,displacement,add_zero] using h

theorem initial_exact (xs : Word):device.initial (Fields.word xs)=physical xs (at_ init 0 0 [] []):=by
  apply ReductionLanguages.config_ext
  · rfl
  · funext i;fin_cases i <;>rfl
  · funext i z b;rw [source_cells];fin_cases i
    · exact (canonical xs z b).symm
    · change false=wordCell [] z b;unfold wordCell;split <;>rfl
    · change false=wordCell [] z b;unfold wordCell;split <;>rfl

theorem source_back (xs ys text : Word) (p q : Pc)
    (code_:∀x y z,rule p x y z=if x 1 then some (motion p 0 1 1) else some (motion q 2 1 1))
    (j : ℤ) (n : ℕ) (cap:n≤xs.length):
    Travel xs (at_ p ((n:ℤ)-1) j ys text) (at_ q 0 j ys text) (n+1):=by
  induction n with
  | zero=>
    have h:=stillOut xs ys text p q (-1) j 2 1 (by rw [code_,before_cell];rfl)
    simpa only [Nat.cast_zero,zero_sub,stayD,rightD,add_zero,neg_add_cancel] using h
  | succ n ih=>
    have live:n<xs.length:=by omega
    have step:=stillOut xs ys text p p (n:ℤ) j 0 1 (by rw [code_,inside_cell xs n live];rfl)
    have back:=ih (by omega)
    have down: (n:ℤ)+displacement 0=(n:ℤ)-1:=rfl
    rw [down,show j+displacement 1=j from add_zero _] at step
    have result:=together step back
    rw [Nat.add_comm 1 (n+1)] at result
    simpa only [Nat.cast_succ,add_sub_cancel_right] using result

theorem counter_back (xs ys text : Word) (n : ℕ) (cap:n≤ys.length):
    Travel xs (at_ toFront 0 ((n:ℤ)-1) ys text) (at_ measure 0 0 ys text) (n+1):=by
  induction n with
  | zero=>
    have h:=stillOut xs ys text toFront measure 0 (-1) 1 2 (by rw [before_cell];rfl)
    simpa only [Nat.cast_zero,zero_sub,displacement,add_zero,neg_add_cancel] using h
  | succ n ih=>
    have live:n<ys.length:=by omega
    have step:=stillOut xs ys text toFront toFront 0 (n:ℤ) 1 0 (by rw [inside_cell ys n live];rfl)
    have back:=ih (by omega)
    have down: (n:ℤ)+displacement 0=(n:ℤ)-1:=rfl
    rw [down,show (0:ℤ)+displacement 1=0 from rfl] at step
    have result:=together step back
    rw [Nat.add_comm 1 (n+1)] at result
    simpa only [Nat.cast_succ,add_sub_cancel_right] using result

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.counter_back

