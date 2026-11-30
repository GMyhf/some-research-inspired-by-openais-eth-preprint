import Paper7.WordMultiTapeCounterSilentProduct
import Paper7.WordMultiTapeCounterFoldCost

namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product
open Stmt

theorem prefix_bank (p os : List Z) (l : Store Z k) (r : Store Z h) :
    withPrefix p (bank l r os)=bank l r (p++os):=rfl

theorem bound_right {f : X→Stmt Z k} {g : X→Stmt Z h} {s t : Store Z k} {a b : Store Z h}
    (l : Bounded f A s xs t) (r : Bounded g B a xs b) (silent : a.out=b.out) :
    Bounded (combine f g) (A+B) (bank s a s.out) xs (bank t b t.out):=by
  obtain ⟨p,hp,lp⟩:=l;obtain ⟨q,hq,rp⟩:=r
  obtain ⟨u,hu,whole⟩:=quiet_right lp rp silent
  exact ⟨u,by rw [Nat.mul_add];omega,whole⟩

theorem bound_left {f : X→Stmt Z k} {g : X→Stmt Z h} {s t : Store Z k} {a b : Store Z h}
    (l : Bounded f A s xs t) (r : Bounded g B a xs b) (silent : s.out=t.out) (prefix_ : List Z) :
    Bounded (combine f g) (A+B) (bank s a (prefix_++a.out)) xs (bank t b (prefix_++b.out)):=by
  obtain ⟨p,hp,lp⟩:=l;obtain ⟨q,hq,rp⟩:=r
  obtain ⟨u,hu,whole⟩:=quiet_left lp rp silent
  exact ⟨u,by rw [Nat.mul_add];omega,by simpa only [prefix_bank] using whole.withPrefix prefix_⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Product.bound_left
