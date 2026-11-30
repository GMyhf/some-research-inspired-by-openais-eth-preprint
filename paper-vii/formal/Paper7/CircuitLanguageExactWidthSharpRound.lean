import Paper7.CircuitLanguageExactWidthSharpScans

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape

def pairWord (xs ys : Word):=Counter.Tagged.pairWord xs ys
def roundFee (n w : ℕ):=6*n+2*w+6

theorem round (xs ys text : Word):Travel xs (at_ measure 0 0 ys text)
    (at_ carry 0 ((ys.length:ℤ)-1) ys (text++Scratch.Map.record (pairWord xs ys))) (roundFee xs.length ys.length):=by
  let names:=List.replicate xs.length true
  let a:=text++Scratch.Map.pairs names;let b:=a++[true];let c:=b++[false]
  let d:=c++Scratch.Map.pairs xs;let e:=d++Scratch.Map.pairs ys
  have me:Travel xs (at_ measure 0 0 ys text) (at_ measure xs.length 0 ys a) (2*xs.length):=by
    simpa only [List.nil_append,List.length_nil,Nat.cast_zero,List.map_const',a,names] using
      source_scan measure measureBit _ measureCode [] xs ys text 0
  have mark:=emitting xs ys a measure separator xs.length 0 1 1 true (by rw [cell_end];rfl)
  simp only [stayD,add_zero] at mark
  have term:=emitting xs ys b separator toCopy xs.length 0 0 1 false rfl
  simp only [leftD,stayD,add_zero,←sub_eq_add_neg] at term
  have back:=source_back xs ys c toCopy copy (fun _ _ _=>rfl) 0 xs.length le_rfl
  have cp:Travel xs (at_ copy 0 0 ys c) (at_ copy xs.length 0 ys d) (2*xs.length):=by
    simpa only [List.nil_append,List.length_nil,Nat.cast_zero,List.map_id,d] using
      source_scan copy copyBit _ copyCode [] xs ys c 0
  have exit_:=stillOut xs ys d copy toDigits xs.length 0 0 1 (by rw [cell_end];rfl)
  simp only [leftD,stayD,add_zero,←sub_eq_add_neg] at exit_
  have rewind:=source_back xs ys d toDigits digit (fun _ _ _=>rfl) 0 xs.length le_rfl
  have digits_:Travel xs (at_ digit 0 0 ys d) (at_ digit 0 ys.length ys e) (2*ys.length):=by
    simpa only [List.nil_append,List.length_nil,Nat.cast_zero,e] using digits_scan xs [] ys d
  have close:=emitting xs ys e digit carry 0 ys.length 1 0 false (by rw [cell_end];rfl)
  simp only [stayD,add_zero,leftD,←sub_eq_add_neg] at close
  have all_:=together me (together mark (together term (together back (together cp (together exit_ (together rewind (together digits_ close)))))))
  have finish:e++[false]=text++Scratch.Map.record (pairWord xs ys):=by
    simp only [e,d,c,b,a,names,Scratch.Map.record,Scratch.Map.pairs,pairWord,Counter.Tagged.pairWord,Fields.unary,
      List.flatMap_append,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]
  rw [finish] at all_
  convert all_ using 1;unfold roundFee;omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.round

