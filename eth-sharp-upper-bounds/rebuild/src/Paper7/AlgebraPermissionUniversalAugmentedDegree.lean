import Paper7.AlgebraPermissionUniversalAuxPorts
import Paper7.AlgebraPermissionUniversalAugmentedSize
import Paper7.NormalBarrierCircuitDegree

/-! Real incident-port degrees of all original and auxiliary rows and
of each right-hand bundle, on the actual ordinary clause list. -/
namespace Paper7.PermissionUniversalAugmentedDegree
open DefinitionalCNF CNFCloning SourceFormula PermissionUniversalAux PermissionUniversalAuxCNF
  PermissionUniversalAuxPorts PermissionUniversalChain
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (c:ℕ)
noncomputable def oldVar (v:V):Fiber F v≃Fiber (actual F c) (.inl v):=by
  let f (e:Fiber F v):Fiber (actual F c) (.inl v):=⟨wires F c (e.val,none),(core F c e.val).trans (congrArg Sum.inl e.property)⟩
  apply Equiv.ofBijective f;constructor
  · intro i j h;exact Subtype.ext (congrArg Prod.fst ((wires F c).injective (congrArg Subtype.val h)))
  · rintro ⟨u,hu⟩;obtain ⟨⟨e,_|⟨i,t⟩⟩,rfl⟩:=(wires F c).surjective u
    · exact ⟨⟨e,Sum.inl.inj ((core F c e).symm.trans hu)⟩,rfl⟩
    · obtain ⟨⟨j,s⟩,rfl⟩:=(pair c).surjective i
      have bad:positive F c (e,j) s=Sum.inl v:=(owner_aux F c e j s t).symm.trans hu;contradiction

noncomputable def newVar (e:Position F) (j:Fin c) (s:Bool):Bool≃Fiber (actual F c) (positive F c (e,j) s):=by
  let f (t:Bool):Fiber (actual F c) (positive F c (e,j) s):=⟨wires F c (e,some (pair c (j,s),t)),owner_aux F c e j s t⟩
  apply Equiv.ofBijective f;constructor
  · intro a b h
    have pairEq:=Option.some.inj (congrArg Prod.snd ((wires F c).injective (congrArg Subtype.val h)))
    exact congrArg Prod.snd pairEq
  · rintro ⟨u,hu⟩;obtain ⟨⟨e',_|⟨i,t⟩⟩,rfl⟩:=(wires F c).surjective u
    · have bad:Sum.inl (owner F e')=positive F c (e,j) s:=(core F c e').symm.trans hu;contradiction
    · obtain ⟨⟨j',s'⟩,rfl⟩:=(pair c).surjective i
      have same:((e',j'),s')=((e,j),s):=Sum.inr.inj ((owner_aux F c e' j' s' t).symm.trans hu)
      obtain ⟨p,rfl⟩:=Prod.mk.inj same;obtain ⟨rfl,rfl⟩:=Prod.mk.inj p;exact ⟨t,rfl⟩

def variableSide {X:Type} (G:CNF X) (x:X):Fiber G x≃{w:Position G×Bool // sideOwner G w=Sum.inl x} where
  toFun z:=⟨(z.val,false),congrArg Sum.inl z.property⟩
  invFun q:=match q with
    | ⟨(e,false),h⟩=>⟨e,Sum.inl.inj h⟩
    | ⟨(_,true),h⟩=>nomatch h
  left_inv _:=rfl
  right_inv q:=by rcases q with ⟨⟨e,s⟩,h⟩;cases s;rfl;contradiction

def clauseSide {X:Type} (G:CNF X) (j:Fin G.length):Fin G[j].length≃{w:Position G×Bool // sideOwner G w=Sum.inr j} where
  toFun i:=⟨(⟨j,i⟩,true),rfl⟩
  invFun q:=match q with
    | ⟨((⟨i,v⟩),true),h⟩=>Fin.cast (congrArg (fun i:Fin G.length=>G[i].length) (Sum.inr.inj h)) v
    | ⟨(_,false),h⟩=>nomatch h
  left_inv _:=rfl
  right_inv q:=by rcases q with ⟨⟨⟨i,v⟩,s⟩,h⟩;cases s;contradiction;cases (Sum.inr.inj h);rfl

noncomputable def rowFiber {X:Type} (G:CNF X) (v:Nodes G):
    Fintype {e:Position G×Bool // sideOwner G e=v}:=Fintype.ofFinite _
attribute [local instance] rowFiber

omit [Fintype V] in
theorem rows (small:∀v,Fintype.card (Fiber F v)≤3) (width:∀D∈F,D.length≤3) (v:Nodes (actual F c)):
    Fintype.card {e:Position (actual F c)×Bool // sideOwner (actual F c) e=v}≤3:=by
  cases v with
  | inl x=>
    rw [←Fintype.card_congr (variableSide _ x)];rcases x with v|⟨⟨e,j⟩,s⟩
    · rw [←Fintype.card_congr (oldVar F c v)];exact small v
    · change Fintype.card (Fiber (actual F c) (positive F c (e,j) s))≤3
      rw [←Fintype.card_congr (newVar F c e j s),Fintype.card_bool];decide
  | inr v=>
    rw [←Fintype.card_congr (clauseSide _ v),Fintype.card_fin];exact PermissionUniversalAuxCNF.three F c width _ (List.getElem_mem ..)

noncomputable def group (u:Position (actual F c)):Position F:=((wires F c).symm u).1

omit [Fintype V] in
theorem bundles (e:Position F):Fintype.card {q:Position (actual F c)×Bool // group F c q.1=e}=2*(2*(2*c)+1):=by
  let f:((Position F×Inc (2*c))×Bool)≃(Position (actual F c)×Bool):=(wires F c).prodCongr (Equiv.refl Bool)
  let iso:=f.subtypeEquiv (p:=fun q=>q.1.1=e) (q:=fun q=>group F c q.1=e) (fun q=>by simp [f,group])
  rw [←Fintype.card_congr iso];exact PermissionUniversalBundleAllocation.degree e

#print axioms rows
#print axioms bundles
end Paper7.PermissionUniversalAugmentedDegree
