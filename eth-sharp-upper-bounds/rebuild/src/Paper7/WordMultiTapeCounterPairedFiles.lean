import Paper7.WordMultiTapeCounterPairedBounds

/-! Explicit output endpoints keep partial stream assembly independent
of the internal registers of either physical printer. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product
open Stmt

theorem right_file {f : X→Stmt Z k} {g : X→Stmt Z h} {s t : Store Z k} {a b : Store Z h}
    (l : Bounded f A s xs t) (r : Bounded g B a xs b) {os zs silent : List Z}
    (leftIn : s.out=os) (leftOut : t.out=zs) (rightIn : a.out=silent) (rightOut : b.out=silent) :
    Bounded (combine f g) (A+B) (bank s a os) xs (bank t b zs):=by
  rw [←leftIn,←leftOut];exact bound_right l r (rightIn.trans rightOut.symm)

theorem left_file {f : X→Stmt Z k} {g : X→Stmt Z h} {s t : Store Z k} {a b : Store Z h}
    (l : Bounded f A s xs t) (r : Bounded g B a xs b) {os zs silent : List Z}
    (leftIn : s.out=silent) (leftOut : t.out=silent) (rightIn : a.out=os) (rightOut : b.out=zs) (prefix_ : List Z) :
    Bounded (combine f g) (A+B) (bank s a (prefix_++os)) xs (bank t b (prefix_++zs)):=by
  rw [←rightIn,←rightOut];exact bound_left l r (leftIn.trans leftOut.symm) prefix_

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product.right_file
