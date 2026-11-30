import Paper7.NormalBarrierWalshPhysicalColumns

/-! The two physical output tracks simultaneously encode the exact word
sum and difference. No digit beyond these two input words is inspected. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape
open NativeBinary FinitePrecision

def word : ℕ→ℕ→ℕ→Bool→List Column
  | 0,_,_,_=>[]
  | w+1,x,y,s=>⟨s,decide (x%2=1),decide (y%2=1)⟩::word w (x/2) (y/2) false
def sumTrack (z:Port):Bool:=z.elim false (fun p=>p.2.1)
def diffTrack (z:Port):Bool:=z.elim false (fun p=>p.2.2)
theorem word_length (w x y:ℕ) (s:Bool):(word w x y s).length=w:=by
  induction w generalizing x y s with
  | zero=>rfl
  | succ w ih=>simp only [word,List.length_cons,ih]

theorem sums (w x y:ℕ) (s:Bool) (m:Mode):
    (bytes m (word w x y s)).map sumTrack=
      BitStream.ripple w (BitStream.low w x []) (BitStream.low w y []) (if s then false else m.plus) []:=by
  induction w generalizing x y s m with
  | zero=>rfl
  | succ w ih=>
    simp only [word,bytes,List.map_cons,BitStream.low,BitStream.ripple,BitStream.headBit,BitStream.tailBits]
    rw [ih];rfl

theorem differences (w x y:ℕ) (s:Bool) (m:Mode):
    (bytes m (word w x y s)).map diffTrack=
      BitStream.ripple w (BitStream.low w x []) ((BitStream.low w y []).map (!·)) (if s then true else m.minus) []:=by
  induction w generalizing x y s m with
  | zero=>rfl
  | succ w ih=>
    simp only [word,bytes,List.map_cons,BitStream.low,BitStream.ripple,BitStream.headBit,BitStream.tailBits]
    rw [ih];rfl

theorem two_words (w:ℕ) (x y:Word w) (m:Mode):
    let z:=bytes m (word w x.val y.val true)
    z.map sumTrack=encode w (x+y) ∧ z.map diffTrack=encode w (x-y):=by
  dsimp only
  rw [sums,differences,low_complement w y.val (ZMod.val_lt y),encode_add,encode_sub]
  simp only [if_true,BitStream.ripple_low,BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero]
  exact ⟨trivial,trivial⟩

def words (w:ℕ) (xs:List (Word w×Word w)):=xs.flatMap (fun xy=>word w xy.1.val xy.2.val true)
theorem append_bytes (m:Mode) (a b:List Column):bytes m (a++b)=bytes m a++bytes (finish m a) b:=by
  induction a generalizing m with
  | nil=>rfl
  | cons c a ih=>rw [List.cons_append,bytes,ih,bytes,List.cons_append,finish]

theorem all_words (w:ℕ) (xs:List (Word w×Word w)) (m:Mode):
    let z:=bytes m (words w xs)
    z.map sumTrack=xs.flatMap (fun xy=>encode w (xy.1+xy.2)) ∧
    z.map diffTrack=xs.flatMap (fun xy=>encode w (xy.1-xy.2)):=by
  induction xs generalizing m with
  | nil=>exact ⟨rfl,rfl⟩
  | cons xy xs ih=>
    have a:=two_words w xy.1 xy.2 m
    have b:=ih (finish m (word w xy.1.val xy.2.val true))
    dsimp only
    simp only [words,List.flatMap_cons,append_bytes,List.map_append]
    exact ⟨congrArg₂ (·++·) a.1 b.1,congrArg₂ (·++·) a.2 b.2⟩

theorem total_length (w:ℕ) (xs:List (Word w×Word w)):(words w xs).length=xs.length*w:=by
  induction xs with
  | nil=>simp [words]
  | cons xy xs ih=>
    change (word w xy.1.val xy.2.val true++words w xs).length=(xs.length+1)*w
    rw [List.length_append,word_length,ih,Nat.add_mul,one_mul,Nat.add_comm]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.two_words
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.all_words

