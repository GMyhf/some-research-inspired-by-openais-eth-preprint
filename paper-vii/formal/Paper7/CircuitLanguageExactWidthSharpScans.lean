import Paper7.CircuitLanguageExactWidthSharpEvents

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape

def SourcePair (p q : Pc) (f : Bool→Bool):Prop:=
  (∀b y z,rule p (occupied b) y z=some (printing q 1 1 true)) ∧
  (∀b y z,rule q (occupied b) y z=some (printing p 2 1 (f b)))
theorem source_pair (p q : Pc) (f : Bool→Bool) (op:SourcePair p q f)
    (xs ys text : Word) (i j : ℤ) (b : Bool) (live:wordCell xs i=occupied b):
    Travel xs (at_ p i j ys text) (at_ p (i+1) j ys (text++[true,f b])) 2:=by
  have a:=emitting xs ys text p q i j 1 1 true (by rw [live];exact op.1 ..)
  simp only [stayD,add_zero] at a
  have c:=emitting xs ys (text++[true]) q p i j 2 1 (f b) (by rw [live];exact op.2 ..)
  simp only [rightD,stayD,add_zero] at c
  simpa only [List.append_assoc,List.singleton_append] using together a c

theorem source_scan (p q : Pc) (f : Bool→Bool) (op:SourcePair p q f)
    (l s ys text : Word) (j : ℤ):
    Travel (l++s) (at_ p l.length j ys text) (at_ p ((l++s).length:ℕ) j ys (text++Scratch.Map.pairs (s.map f))) (2*s.length):=by
  induction s generalizing l text with
  | nil=>simp [Scratch.Map.pairs,Travel,run]
  | cons b s ih=>
    let l':=l++[b];let t:=text++[true,f b]
    have first:=source_pair p q f op (l++b::s) ys text l.length j b (cell_here l s b)
    have next:=ih l' t
    have src:l'++s=l++b::s:=by simp [l']
    have lsize:(l'.length:ℤ)=l.length+1:=by simp [l']
    rw [lsize,src] at next
    have all_:=together first next
    have size_:2*(b::s).length=2+2*s.length:=by simp only [List.length_cons];omega
    rw [size_]
    simpa only [t,Scratch.Map.pairs,List.map_cons,List.flatMap_cons,List.append_assoc] using all_

def measureCode:SourcePair measure measureBit (fun _=>true):=⟨fun _ _ _=>rfl,fun _ _ _=>rfl⟩
def copyCode:SourcePair copy copyBit id:=⟨fun _ _ _=>rfl,fun _ _ _=>rfl⟩

theorem digit_pair (xs ys text : Word) (j : ℤ) (b : Bool) (hit:wordCell ys j=occupied b):
    Travel xs (at_ digit 0 j ys text) (at_ digit 0 (j+1) ys (text++[true,b])) 2:=by
  have a:=emitting xs ys text digit digitBit 0 j 1 1 true (by rw [hit];rfl)
  simp only [stayD,add_zero] at a
  have c:=emitting xs ys (text++[true]) digitBit digit 0 j 1 2 b (by rw [hit];rfl)
  simp only [rightD,stayD,add_zero] at c
  simpa only [List.append_assoc,List.singleton_append] using together a c

theorem digits_scan (xs l s text : Word):
    Travel xs (at_ digit 0 l.length (l++s) text)
      (at_ digit 0 ((l++s).length:ℕ) (l++s) (text++Scratch.Map.pairs s)) (2*s.length):=by
  induction s generalizing l text with
  | nil=>simp [Scratch.Map.pairs,Travel,run]
  | cons b s ih=>
    let l':=l++[b];let t:=text++[true,b]
    have first:=digit_pair xs (l++b::s) text l.length b (cell_here l s b)
    have next:=ih l' t
    have src:l'++s=l++b::s:=by simp [l']
    have lsize:(l'.length:ℤ)=l.length+1:=by simp [l']
    rw [lsize,src] at next
    have all_:=together first next
    have size_:2*(b::s).length=2+2*s.length:=by simp only [List.length_cons];omega
    rw [size_]
    simpa only [t,Scratch.Map.pairs,List.flatMap_cons,List.append_assoc] using all_

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.source_scan
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.digits_scan

