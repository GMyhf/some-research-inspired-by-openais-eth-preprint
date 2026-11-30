import Paper7.FinitePrecisionRoutingPorts
import Paper7.FinitePrecisionOrdinaryMenu

/-! One original subdivision equality for each old incidence and an
arbitrary collection of previously signed units. A root routing only
names ordinary physical ports; it can read any pattern of fixed signs. -/

namespace Paper7.ExposedOrdinary

open FinitePrecision NativeCauchy NativePackets NativeTiles NativeNetwork SourceHost MarkerHost
  SubdivisionSpin ModeLabels Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R E V U:Type} [CommRing R] [Fintype E] [Fintype V] [Fintype U]
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool)

noncomputable abbrev network := disjoint (subdivide own T) (signed R pol)

def vertexPort (w:E⊕U) (b:Bool) : (E×Bool) ⊕ (U×Bool) :=
  w.elim (fun e=>Sum.inl (e,b)) (fun u=>Sum.inr (u,b))

def portBit (q:(E×Bool)⊕(U×Bool)) := q.elim Prod.snd Prod.snd

def paired (w:E⊕U) : Bool ≃ {e:(network own T pol).E // (network own T pol).right e=w} where
  toFun b:=⟨vertexPort w b,by cases w <;> rfl⟩
  invFun q:=portBit q.val
  left_inv b:=by cases w <;> rfl
  right_inv q:=by
    rcases q with ⟨e,he⟩;subst w;apply Subtype.ext;cases e <;> rfl

def binary : Binary (network own T pol) where
  ports:=paired own T pol
  equality w x:=by cases w <;> rfl

theorem original :
    contraction (network own T pol)=∑x:E→Bool,∏v:V,T v (fun p=>x p.val.1) := by
  classical
  rw [network,disjoint_value,signed_value,mul_one]
  unfold contraction
  letI : DecidableEq (E×Bool):=fun _ _=>Classical.propDecidable _
  change (∑x:E×Bool→Bool,(∏v:V,T v (fun p=>x p.val))*∏e:E,if x (e,false)=x (e,true) then 1 else 0)=_
  convert collapse (fun x=>∏v:V,T v (fun p=>x p.val)) using 2
  ext x
  simp

variable {a B d r:ℕ} (F:Packing (network own T pol) a B) (O:Ownership F d r)
  (s:Symbols B r) (small:d<a) (t:Word (a+1)) (lab:Printed O.tiles s) (ac:Active d t)

/-- The physical routing certificate consists of the hard owner,
a permutation of independent column spins, and a wire address for
each old hard row port and each pre-existing signed pin. -/
structure Plan where
  core : Fin r
  carriers : E⊕U ≃ E⊕U
  hardOwner : ∀v:V,O.rg (.inl v)=core
  hardRead : ∀(e:E) (b:Bool),Reads F t (Sum.inl (e,b)) (carriers (.inl e))
  pinRead : ∀u:U,Reads F t (Sum.inr (u,true)) (carriers (.inr u))

variable (P:Plan own T pol F O t)

abbrev Hard (g:Fin r) := {_e:E // P.core=g}
abbrev Pin (g:Fin r) := {u:U // O.rg (.inr (u,true))=g}
abbrev Old (g:Fin r) := {v:V // O.rg (.inl v)=g}
abbrev Free (g:Fin r) := {u:U // O.rg (.inr (u,false))=g}

include s small lab ac in
theorem carrier_owner (k:E⊕U) : O.cg (P.carriers k)=k.elim (fun _=>P.core) (fun u=>O.rg (.inr (u,true))) := by
  cases k with
  | inl e=>exact (reads_owner F O s small t lab ac (P.hardRead e false)).trans (P.hardOwner _)
  | inr u=>exact reads_owner F O s small t lab ac (P.pinRead u)

def fiber (g:Fin r) : (Hard own T pol F O t P g⊕Pin own T pol F O g) ≃
    {k:E⊕U // k.elim (fun _=>P.core) (fun u=>O.rg (.inr (u,true)))=g} where
  toFun k:=match k with
    | .inl e=>⟨.inl e.val,e.property⟩
    | .inr u=>⟨.inr u.val,u.property⟩
  invFun k:=match k with
    | ⟨.inl e,h⟩=>.inl ⟨e,h⟩
    | ⟨.inr u,h⟩=>.inr ⟨u,h⟩
  left_inv k:=by cases k <;> rfl
  right_inv k:=by rcases k with ⟨e|u,q⟩ <;> rfl

include s small lab ac in
noncomputable def columns (g:Fin r) : (Hard own T pol F O t P g⊕Pin own T pol F O g) ≃ Owned F O g :=
  (fiber own T pol F O t P g).trans (Equiv.subtypeEquiv P.carriers
    (fun k=>by
      have eq:=carrier_owner own T pol F O s small t lab ac P k
      exact ⟨fun h=>eq.trans h,fun h=>eq.symm.trans h⟩))

noncomputable def rows (g:Fin r) :
    (Old own T pol F O g ⊕ (Free own T pol F O g ⊕ Pin own T pol F O g)) ≃ {v:(network own T pol).V // O.rg v=g} where
  toFun u:=match u with
    | .inl v=>⟨.inl v.val,v.property⟩
    | .inr (.inl v)=>⟨.inr (v.val,false),v.property⟩
    | .inr (.inr v)=>⟨.inr (v.val,true),v.property⟩
  invFun v:=match v with
    | ⟨.inl x,h⟩=>.inl ⟨x,h⟩
    | ⟨.inr (u,false),h⟩=>.inr (.inl ⟨u,h⟩)
    | ⟨.inr (u,true),h⟩=>.inr (.inr ⟨u,h⟩)
  left_inv v:=by rcases v with x|(u|u) <;> rfl
  right_inv v:=by rcases v with ⟨x|⟨u,b⟩,h⟩;rfl;cases b <;> rfl

#print axioms original
#print axioms carrier_owner

end Paper7.ExposedOrdinary
