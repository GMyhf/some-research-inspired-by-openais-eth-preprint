import Paper7.NativePhysicalSlots
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-! A public finite domain carries its explicit raw ordering. A fibre of a
public map is enumerated by scanning those names in order. Matching two
fibres of the same size uses their ordinal positions; no arbitrary bijection
is chosen, including for an empty fibre. -/
namespace Paper7.OrdinaryMenuPublic
open NativePhysicalSlots
structure Order (X:Type) where
  n:ℕ
  name:Fin n≃X
namespace Order
variable {X Y:Type}
def fin (n:ℕ):Order (Fin n):=⟨n,Equiv.refl _⟩
def bool:Order Bool:=⟨2,finTwoEquiv⟩
def sum (x:Order X) (y:Order Y):Order (X⊕Y):=⟨x.n+y.n,finSumFinEquiv.symm.trans (x.name.sumCongr y.name)⟩
def prod (x:Order X) (y:Order Y):Order (X×Y):=⟨x.n*y.n,finProdFinEquiv.symm.trans (x.name.prodCongr y.name)⟩
def sig {A:X→Type} (x:Order X) (z:(i:X)→Order (A i)):Order (Sigma A):=by
  refine ⟨∑j:Fin x.n,(z (x.name j)).n,finSigmaFinEquiv.symm.trans ?_⟩
  exact (Equiv.sigmaCongrRight (fun j=>(z (x.name j)).name)).trans (Equiv.sigmaCongrLeft x.name)
def digits (k r:ℕ):Order (Fin k→Fin r):=⟨r^k,finFunctionFinEquiv.symm⟩
def select (x:Order X) (p:X→Bool):Order {v:X//p v=true} where
  n:=(slots (p∘x.name)).length
  name:=
    {toFun:=fun i=>⟨x.name (physical (p∘x.name) i),occupied (p∘x.name) i⟩
     invFun:=fun v=>ordinal (p∘x.name) (x.name.symm v.val) (by simp only [Function.comp_apply,Equiv.apply_symm_apply,v.property])
     left_inv:=by intro i;simpa only [Equiv.symm_apply_apply] using ordinal_occupied (p∘x.name) i
     right_inv:=by
       intro v;apply Subtype.ext
       change x.name (physical _ (ordinal _ (x.name.symm v.val) _))=v.val
       rw [occupied_ordinal,Equiv.apply_symm_apply]}
def restrict (x:Order X) (p:X→Prop) [DecidablePred p]:Order {v:X//p v}:=
  let o:=x.select (fun v=>decide (p v))
  ⟨o.n,o.name.trans (Equiv.subtypeEquivRight (fun v=>by simp))⟩
theorem length_eq [Fintype X] (x:Order X):x.n=Fintype.card X:=(Fintype.card_fin _).symm.trans (Fintype.card_congr x.name)
theorem select_visits (x:Order X) (p:X→Bool):(x.select p).n≤x.n:=NativePhysicalSlots.count _
def pair (x:Order X) (y:Order Y) (eq_:x.n=y.n):X≃Y:=x.name.symm.trans ((finCongr eq_).trans y.name)
def equal [Fintype X] [Fintype Y] (x:Order X) (y:Order Y) (size:Fintype.card X=Fintype.card Y):X≃Y:=
  pair x y (x.length_eq.trans (size.trans y.length_eq.symm))
end Order
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.Order.select_visits
