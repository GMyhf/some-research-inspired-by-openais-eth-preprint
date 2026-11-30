import Paper7.WordMultiTapeFileContinuation

/-! A producer's final tape is shared in place with the five-tape
record evaluator. Its high track remains available to the producer.
The original Boolean memory sits on a reserved physical tape throughout. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer
open Guarded StreamCode

def front (k : ℕ) : Placement.Layout (k+1) (k+5):=.prefix (by omega)
def rear (k : ℕ) : Placement.Layout 5 (k+5) where
  slot i:=⟨k+i.val,Nat.add_lt_add_left i.isLt k⟩
  lookup j:=if h : k≤j.val then some ⟨j.val-k,by have:=j.isLt;omega⟩ else none
  lookup_slot:=by intro i;simp
  slot_lookup:=by
    intro j i h
    split at h
    · simp only [Option.some.injEq] at h
      have same:=congrArg Fin.val h
      apply Fin.ext
      change k+i.val=j.val
      dsimp only at same
      omega
    · cases h

def allTracks : Placement.Layout 8 8:=.refl 8
def low : Placement.Layout 7 8:=.prefix (by decide)
def background (q k : ℕ) (m : ℤ→Bool) : Config q (k+5) 8 :=
  ⟨fun _=>false,fun _=>0,fun i z j=>if i.val=k+3 ∧ j=0 then m z else false⟩
def dispatch := (resume_ [] (fun _=>false)).register

theorem selection (k : ℕ) (i : Fin 5) :
    (front k).lookup ((rear k).slot i)=if i=0 then some (Fin.last k) else none := by
  by_cases h : i=0
  · subst i
    simp [front,rear,Placement.Layout.prefix,Fin.ext_iff]
  · have off : ¬k+i.val<k+1:=by have nz : i.val≠0:=fun e=>h (Fin.ext e);omega
    simp [front,rear,Placement.Layout.prefix,off,h]

theorem handoff (R : Config q (k+1) 8) (xs : List Fetch) (m : ℤ→Bool)
    (head : R.head (Fin.last k)=(file xs).length)
    (data : ∀z j,R.tape (Fin.last k) z (Fin.castSucc j)=Printer.symbol (Streaming.sym empty (file xs) z) j) :
    Placement.restrict (rear k) low
        (Sequential.transfer dispatch (Placement.fill (front k) allTracks (background q k m) R))=resume_ xs m := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change ((front k).lookup ((rear k).slot i)).elim 0 R.head=(if i=0 then ((file xs).length:ℤ) else 0)
    rw [selection]
    by_cases h : i=0 <;> simp [h,head]
  · funext i z j
    simp only [Sequential.transfer,Placement.fill,allTracks,Placement.Layout.refl,selection]
    fin_cases i
    · exact data z j
    · change (if k+1=k+3 ∧ low.slot j=0 then m z else false)=false
      simp
    · change (if k+2=k+3 ∧ low.slot j=0 then m z else false)=false
      simp
    · change (if k+3=k+3 ∧ low.slot j=0 then m z else false)=(if (3:Fin 5)=3 ∧ j=0 then m z else false)
      simp only [true_and]
      fin_cases j <;> rfl
    · change (if k+4=k+3 ∧ low.slot j=0 then m z else false)=false
      simp

end Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.Physical.Producer.handoff
