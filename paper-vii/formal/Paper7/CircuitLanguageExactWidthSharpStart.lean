import Paper7.CircuitLanguageExactWidthSharpCarry

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape

theorem allocate (l t ys text : Word) (k : ℕ):
    let xs:=l++(List.replicate k true++t)
    Travel xs (at_ init l.length ys.length ys text) (at_ init ((l.length:ℤ)+k) ((ys.length:ℤ)+k) (ys++List.replicate k false) text) k:=by
  dsimp only;induction k generalizing l ys with
  | zero=>simp [Travel,run]
  | succ k ih=>
    let l':=l++[true];let ys':=ys++[false]
    let r:=List.replicate k true++t
    have part:=changing (l++true::r) ys ys' text init init l.length ys.length 2 2 false (by rw [cell_here];rfl) (append_cell ..)
    have next:=ih l' ys'
    have src:l'++(List.replicate k true++t)=l++true::r:=by simp [l',r]
    rw [src] at next
    simp only [l',ys',List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] at next
    simp only [rightD,ys'] at part
    have all_:=together part next
    simp only [List.replicate_succ,List.cons_append,Nat.cast_succ]
    have x:(l.length:ℤ)+(k+1)=l.length+1+k:=by omega
    have y:(ys.length:ℤ)+(k+1)=ys.length+1+k:=by omega
    rw [x,y]
    simpa only [r,ys',List.append_assoc,List.singleton_append,Nat.add_comm 1 k] using all_

theorem started (w : ℕ) (tail : Word):
    let xs:=Fields.unary w++tail
    Travel xs (at_ init 0 0 [] []) (at_ measure 0 0 (CircuitEncoding.Code.field w 0) []) (3*w+3):=by
  let xs:=Fields.unary w++tail
  have src:xs=List.replicate w true++false::tail:=by simp [xs,Fields.unary]
  have begin_:=allocate [] (false::tail) [] [] w
  simp only [List.nil_append,List.length_nil,Nat.cast_zero,zero_add] at begin_
  rw [←src] at begin_
  let cnt:=List.replicate w false
  have next:=stillOut xs cnt [] init initialBack w w 0 0 (by rw [src,show (w:ℤ)=((List.replicate w true).length:ℤ) by simp,cell_here];rfl)
  simp only [leftD,←sub_eq_add_neg] at next
  have sourceBack:=source_back xs cnt [] initialBack toFront (fun _ _ _=>rfl) ((w:ℤ)-1) w (by simp [xs,Fields.unary])
  have counterBack:=counter_back xs cnt [] w (by simp [cnt])
  have chain_:=together begin_ (together next (together sourceBack counterBack))
  rw [zero_field];change Travel xs _ _ _
  convert chain_ using 1;omega

theorem returned (xs ys text : Word) (i j : ℤ) (n : ℕ) (bound:n≤text.length):
    Travel xs ⟨outBack,i,j,(n:ℤ)-1,ys,text⟩ ⟨done,i,j,0,ys,text⟩ (n+1):=by
  induction n with
  | zero=>
    have step:=moving xs ys text outBack done i j (-1) 1 1 2 (by rw [before_cell];rfl)
    simpa only [Nat.cast_zero,zero_sub,stayD,rightD,add_zero,neg_add_cancel] using step
  | succ n ih=>
    have small:n<text.length:=by omega
    have step:=moving xs ys text outBack outBack i j n 1 1 0 (by rw [inside_cell text n small];rfl)
    simp only [stayD,add_zero,leftD,←sub_eq_add_neg] at step
    have all_:=together step (ih (by omega))
    rw [Nat.add_comm 1 (n+1)] at all_
    simpa only [Nat.cast_succ,add_sub_cancel_right] using all_

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.started
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.returned

