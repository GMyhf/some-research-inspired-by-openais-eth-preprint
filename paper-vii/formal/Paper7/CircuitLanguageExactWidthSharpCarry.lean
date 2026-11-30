import Paper7.CircuitLanguageExactWidthSharpEvents
import Paper7.CircuitLanguageExactWidthSharpNumerals

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape

theorem trailing (xs pre suffix text : Word) (k : ℕ):
    Travel xs (at_ carry 0 ((pre.length:ℤ)+k-1) (pre++(List.replicate k true++suffix)) text)
      (at_ carry 0 ((pre.length:ℤ)-1) (pre++(List.replicate k false++suffix)) text) k:=by
  induction k generalizing suffix with
  | zero=>simp [Travel,run]
  | succ k ih=>
    let a:=pre++List.replicate k true
    have first:=changing xs (a++true::suffix) (a++false::suffix) text carry carry 0 a.length 1 0 false
      (by rw [cell_here];rfl) (replace_cell ..)
    have len:(a.length:ℤ)=pre.length+k:=by simp [a]
    simp only [a,List.append_assoc,stayD,add_zero,leftD,←sub_eq_add_neg] at first
    have next:=ih (false::suffix)
    have middle:(↑((pre++List.replicate k true).length):ℤ)=pre.length+k:=len
    rw [middle] at first
    have all_:=together first next
    have t:List.replicate (k+1) true++suffix=List.replicate k true++true::suffix:=by
      rw [List.replicate_add,List.append_assoc];rfl
    have f:List.replicate (k+1) false++suffix=List.replicate k false++false::suffix:=by
      rw [List.replicate_add,List.append_assoc];rfl
    rw [t,f,Nat.cast_succ,show (pre.length:ℤ)+(k+1)-1=pre.length+k by omega]
    simpa only [Nat.add_comm 1 k] using all_

theorem raising (xs pre text : Word) (k : ℕ):
    let cur:=pre++false::List.replicate k true
    let next:=pre++true::List.replicate k false
    Travel xs (at_ carry 0 ((cur.length:ℤ)-1) cur text) (at_ measure 0 0 next text) (cur.length+1):=by
  let cur:=pre++false::List.replicate k true;let next:=pre++true::List.replicate k false
  let base:=pre++[false];let a:=pre++false::List.replicate k false
  have start:=trailing xs base [] text k
  have up:=changing xs a next text carry toFront 0 pre.length 1 0 true (by rw [show a=pre++false::List.replicate k false from rfl,cell_here];rfl) (replace_cell ..)
  have back:=counter_back xs next text pre.length (by simp [next])
  have sz:cur.length=pre.length+1+k:=by simp [cur];omega
  have room:(base.length:ℤ)=pre.length+1:=by simp [base]
  simp only [List.append_nil,base,List.append_assoc,List.singleton_append] at start
  rw [show (↑((pre++[false]).length):ℤ)=(pre.length:ℤ)+1 from room,show (pre.length:ℤ)+1-1=pre.length by omega] at start
  simp only [stayD,add_zero,leftD,←sub_eq_add_neg] at up
  have run_:=together start (together up back)
  change Travel xs (at_ carry 0 ((cur.length:ℤ)-1) cur text) (at_ measure 0 0 next text) (cur.length+1)
  rw [sz,Nat.cast_add,Nat.cast_add,Nat.cast_one,show pre.length+1+k+1=k+(1+(pre.length+1)) by omega]
  exact run_

theorem carry_next (xs text : Word) (w j : ℕ) (small:j+1<2^w):
    Travel xs (at_ carry 0 ((w:ℤ)-1) (CircuitEncoding.Code.field w j) text)
      (at_ measure 0 0 (CircuitEncoding.Code.field w (j+1)) text) (w+1):=by
  obtain ⟨pre,k,left,right⟩:=next_field w j small
  have size_:=CircuitEncoding.Code.field_length w j;rw [left] at size_
  rw [left,right,←size_]
  exact raising xs pre text k

theorem carry_end (xs text : Word) (w : ℕ):
    Travel xs (at_ carry 0 ((w:ℤ)-1) (CircuitEncoding.Code.field w (2^w-1)) text)
      ⟨outBack,0,-1,(text.length:ℤ)-1,List.replicate w false,text⟩ (w+1):=by
  have first:=trailing xs [] [] text w
  simp only [List.length_nil,Nat.cast_zero,zero_add,zero_sub,List.nil_append,List.append_nil] at first
  have exit_:=moving xs (List.replicate w false) text carry outBack 0 (-1) text.length 1 1 0 (by rw [before_cell];rfl)
  simp only [stayD,add_zero,leftD,←sub_eq_add_neg] at exit_
  rw [last_field];exact together first exit_

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.carry_next
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.carry_end

