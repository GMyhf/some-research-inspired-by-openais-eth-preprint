import Paper7.CircuitLanguageFamilyFileMarker
import Paper7.CircuitLanguageOrdinaryPrinter

namespace Paper7.CircuitLanguages.Preparation.FamilyFile.Home
open WordSimulation.MultiTape Relativized

def clean (xs : List Bool):=RawWriter.sourceCell (Fields.word xs)
def sealed_ (xs : List Bool) (i : ℕ) (z : ℤ) : Fin 2→Bool:=
  if (i:ℤ)≤z then clean xs z else marked z
theorem absent (xs : List Bool) (z : ℤ) (off : z<0 ∨ (xs.length:ℤ)≤z):clean xs z=fun _=>false:=by
  funext h;rcases off with neg|high
  · simp [clean,RawWriter.sourceCell,neg]
  · have nonneg : 0≤z:=by omega
    have outside : ¬z.toNat<xs.length:=by omega
    simp [clean,RawWriter.sourceCell,not_lt.mpr nonneg,Fields.word,outside]
theorem digit (xs : List Bool) (i : Fin xs.length):clean xs i.val=![xs.get i,true]:=by
  funext h;fin_cases h <;> simp [clean,RawWriter.sourceCell,Fields.word,i.isLt]
theorem unmarked (z : ℤ) (ne : z≠ -1):marked z=fun _=>false:=Function.update_of_ne ne ..
theorem unfilled (xs : List Bool):sealed_ xs xs.length=marked:=by
  funext z;unfold sealed_;split
  next h=>rw [absent xs z (Or.inr h),unmarked z (by omega)]
  next=>rfl
theorem extend_one (xs : List Bool) (i : Fin xs.length):
    Function.update (sealed_ xs (i.val+1)) (i.val:ℤ) ![xs.get i,true]=sealed_ xs i.val:=by
  funext z;by_cases e:z=(i.val:ℤ)
  · subst z;rw [Function.update_self,sealed_,if_pos le_rfl,digit]
  · rw [Function.update_of_ne e];unfold sealed_;split_ifs <;> first | rfl | omega
theorem finished (xs : List Bool):Function.update (sealed_ xs 0) (-1) ![false,false]=clean xs:=by
  funext z;by_cases e:z= -1
  · subst z;rw [Function.update_self,absent xs (-1) (Or.inl (by decide))];funext h;fin_cases h <;>rfl
  · rw [Function.update_of_ne e];unfold sealed_;split
    next=>rfl
    next h=>rw [unmarked _ e,absent xs z (Or.inl (by omega))]

theorem walk (C : Config q k 2) (out : Fin k) (xs : List Bool)
    (bits : ∀i : Fin xs.length,C.tape out i.val 0=xs.get i) (n : ℕ) (bound : n≤xs.length):
    run (worker false out) (frame C out .scan ((n:ℤ)-1) (sealed_ xs n)) n=frame C out .scan (-1) (sealed_ xs 0):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    let i:Fin xs.length:=⟨n,bound⟩
    have clear_ : sealed_ xs (n+1) (n:ℤ)=fun _=>false:=by
      rw [sealed_,if_neg (by omega),unmarked _ (by omega)]
    let v:=WordSimulation.MultiTape.read (frame C out .scan (n:ℤ) (sealed_ xs (n+1)))
    have test:v (.inr (out,3))=false:=by simp [v,WordSimulation.MultiTape.read,frame,medium,clear_]
    have data_:v (.inr (out,0))=xs.get i:=by simpa [v,WordSimulation.MultiTape.read,frame,medium] using bits i
    have step_:=transition false C out .scan .scan (n:ℤ) (sealed_ xs (n+1)) 0 (![xs.get i,true]) (by
      change (if v (.inr (out,3)) then _ else some (command out .scan 0 v ![v (.inr (out,0)),true]))=_
      rw [test,data_];rfl)
    rw [show (n+1:ℕ)=1+n by omega,Sequential.run_add]
    change run _ (step _ (frame C out .scan ((1+n:ℕ)-1:ℤ) (sealed_ xs (1+n)))) n=_
    rw [show ((1+n:ℕ)-1:ℤ)=(n:ℤ) by omega,show 1+n=n+1 by omega,step_,extend_one xs i]
    exact ih (by omega)

theorem finish (C : Config q k 2) (out : Fin k) (xs : List Bool)
    (bits : ∀i : Fin xs.length,C.tape out i.val 0=xs.get i):
    run (worker false out) (frame C out .first xs.length marked) (xs.length+2)=frame C out .done 0 (clean xs):=by
  have mark_ : sealed_ xs 0 (-1)=![false,true]:=by rw [sealed_,if_neg (by decide),marked,Function.update_self]
  let v:=WordSimulation.MultiTape.read (frame C out .scan (-1) (sealed_ xs 0))
  have test:v (.inr (out,3))=true:=by simp [v,WordSimulation.MultiTape.read,frame,medium,mark_]
  have last_:=transition false C out .scan .done (-1) (sealed_ xs 0) 2 (![false,false]) (by
    change (if v (.inr (out,3)) then _ else _)=_;rw [test];rfl)
  rw [show xs.length+2=(1+xs.length)+1 by omega,Sequential.run_add,Sequential.run_add]
  change step _ (run _ (step _ (frame C out .first xs.length marked)) xs.length)=_
  rw [first,←unfilled xs,walk C out xs bits _ le_rfl,last_,finished];rfl

end Paper7.CircuitLanguages.Preparation.FamilyFile.Home
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.Home.finish

