import Paper7.NativeDfsStateExchange

namespace Paper7.NativeDfsControl.Exchange
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map

def size_ (k:ℕ):=(2+(k+k))*2
def slot (k:ℕ) (i:Head):Fin (size_ k):=⟨if i=0 then 0 else if i=1 then 2 else 1,by
  have pos:4≤size_ k:=by unfold size_;omega
  split <;> (try split) <;>omega⟩
def find {k:ℕ} (j:Fin (size_ k)):Option Head:=if j.val=0 then some 0 else if j.val=2 then some 1 else if j.val=1 then some 2 else none
def ports (k:ℕ):Placement.Layout 3 (size_ k) where
  slot:=slot k
  lookup:=find
  lookup_slot i:=by fin_cases i <;>rfl
  slot_lookup j i h:=by
    by_cases first:j.val=0
    · rw [find,if_pos first] at h
      have eq_:i=0:=(Option.some.inj h).symm
      subst i;exact Fin.ext first.symm
    by_cases second:j.val=2
    · rw [find,if_neg first,if_pos second] at h
      have eq_:i=1:=(Option.some.inj h).symm
      subst i;exact Fin.ext second.symm
    by_cases third:j.val=1
    · rw [find,if_neg first,if_neg second,if_pos third] at h
      have eq_:i=2:=(Option.some.inj h).symm
      subst i;exact Fin.ext third.symm
    · rw [find,if_neg first,if_neg second,if_neg third] at h
      cases h

def quiet (k q:ℕ):Config q (size_ k) 2:=⟨fun _=>false,fun _=>0,fun _ _ _=>false⟩
def large (k:ℕ) (C:Config q 3 2):Config q (size_ k) 2:=
  Placement.fill (ports k) (.refl 2) (quiet k q) C
def filePair {k:ℕ} (x y:Bits) (i:Fin (size_ k)) (z:ℤ) (b:Fin 2):Bool:=
  if i.val=0 then cell x z b else if i.val=2 then cell y z b else false

theorem large_head (k:ℕ) (pc:Mode) (x y:Bits):(large k (state pc 0 (atHome x y))).head=fun _=>0:=by
  funext j;change (find j).elim 0 (fun _=>0)=0;cases find j <;>rfl
theorem large_tape (k:ℕ) (pc:Mode) (x y:Bits):
    (large k (state pc 0 (atHome x y))).tape=filePair x y:=by
  funext i z b
  simp only [large,Placement.fill,ports,Placement.Layout.refl]
  by_cases z0:i.val=0
  · simp only [find,z0,filePair];rfl
  by_cases z2:i.val=2
  · simp only [find,if_neg z0,if_pos z2,filePair];rfl
  by_cases z1:i.val=1
  · simp only [find,if_neg z0,if_neg z2,if_pos z1,filePair];rfl
  · simp only [find,if_neg z0,if_neg z2,if_neg z1,filePair];rfl

theorem ordinary_tape (k:ℕ) (x y:Bits) (i:TapeId k) (lane:Fin 2) (z:ℤ) (b:Fin 2):
    (if lane=0 then FixedOrigin.bytes x y i z b else false)=
      filePair x y (TrackPairs.index (layout k i) lane) z b:=by
  rcases i with i|i
  · fin_cases i <;>fin_cases lane <;>rfl
  · have high:2≤(layout k (Sum.inr i)).val:=by
      change 2≤2+(finSumFinEquiv i).val;omega
    have idx:(TrackPairs.index (layout k (Sum.inr i)) lane).val=lane.val+2*(layout k (Sum.inr i)).val:=rfl
    simp only [filePair,if_neg (show (TrackPairs.index (layout k (Sum.inr i)) lane).val≠0 by omega),
      if_neg (show (TrackPairs.index (layout k (Sum.inr i)) lane).val≠2 by omega)]
    cases i <;>by_cases l:lane=0 <;>simp [l,FixedOrigin.bytes]

end Paper7.NativeDfsControl.Exchange
#print axioms Paper7.NativeDfsControl.Exchange.ordinary_tape
