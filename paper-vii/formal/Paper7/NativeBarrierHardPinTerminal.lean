import Paper7.NativeBarrierHardPinContraction
import Paper7.NativeBarrierHardPinBuckets
import Paper7.NativeBarrierHardPinTrivalence

namespace Paper7.NativeHardPins
open DefinitionalCNF CircuitEncoding SharedCircuit
open scoped BigOperators Classical

def Occurs (F:CNF V) (v:V):Prop:=∃C∈F,∃b,(v,b)∈C
theorem gate_occurs (g:Op I n):Occurs (clauses g) (.inr 0):=by
  cases g with
  | constant b=>exact ⟨_,List.mem_cons_self,_,List.mem_cons_self⟩
  | unary f a=>exact ⟨_,List.mem_cons_self,f false,by simp⟩
  | binary f a b=>exact ⟨_,List.mem_cons_self,f false false,by simp⟩
theorem occurs_lift (F:CNF V) (f:V→W) (u:V) (h:Occurs F u):Occurs (rename f F) (f u):=by
  obtain ⟨C,h,b,z⟩:=h
  exact ⟨_,List.mem_map.mpr ⟨C,h,rfl⟩,b,List.mem_map.mpr ⟨(u,b),z,rfl⟩⟩
theorem occurs_left (F G:CNF V) (u:V) (h:Occurs F u):Occurs (F++G) u:=by
  obtain ⟨C,a,b,e⟩:=h;exact ⟨C,List.mem_append_left G a,b,e⟩
theorem occurs_right (F G:CNF V) (u:V) (h:Occurs G u):Occurs (F++G) u:=by
  obtain ⟨C,a,b,e⟩:=h;exact ⟨C,List.mem_append_right F a,b,e⟩
theorem gate_present (p:Program (Op I) n) (a:Fin n):Occurs (base p) (.inr a):=by
  induction p with
  | empty=>exact a.elim0
  | push p g ih=>
    refine Fin.cases ?_ (fun i=>?_) a
    · exact occurs_right _ _ _ (gate_occurs g)
    · exact occurs_left _ _ _ (occurs_lift _ lift _ (ih i))

theorem pinned_present (c:Circuit (Fin w)) (x:Fin w→Bool) (v:Wire (Fin w) c.gates):
    Occurs (formula c (fun i=>some (x i))) v:=by
  cases v with
  | inl i=>
    apply occurs_left;refine ⟨[(.inl i,x i)],List.mem_filterMap.mpr ⟨i,List.mem_finRange _,rfl⟩,x i,List.mem_cons_self⟩
  | inr g=>exact occurs_right _ _ _ (occurs_left _ _ _ (gate_present (clean c.table) g))

theorem positive_port (F:CNF V) (P:Sparse.Ports F) (v:V) (found_:Occurs F v):0<P.degree v:=by
  obtain ⟨C,h,b,u⟩:=found_;obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp h
  obtain ⟨j,hj,hit⟩:=List.mem_iff_getElem.mp u
  let p:CNFCloning.Position F:=⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have e:CNFCloning.owner F p=v:=congrArg Prod.fst hit
  have k:=(P.number p).isLt;rw [←e];omega

noncomputable def network {R:Type} [CommRing R] (c:Circuit (Fin w)) (pins:Pins w):NativeNetwork.Net R:=
  Sparse.graph (Sparse.indexed (formula c pins))
theorem original {R:Type} [CommRing R] (c:Circuit (Fin w)) (pins:Pins w):
    (2:R)^Sparse.unused (Sparse.indexed (formula c pins))*NativeNetwork.contraction (network c pins)=(count c pins:R):=by
  rw [network,Sparse.weighted,exact]
theorem pinned {R:Type} [CommRing R] (c:Circuit (Fin w)) (x:Fin w→Bool):
    NativeNetwork.contraction (network (R:=R) c (fun i=>some (x i)))=((c.eval x).toNat:R):=by
  let P:=Sparse.indexed (formula c (fun i=>some (x i)))
  have none_:Sparse.unused P=0:=by
    unfold Sparse.unused;apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v;have h:=positive_port _ P v (pinned_present c x v);simp [Nat.ne_of_gt h]
  have h:=original (R:=R) c (fun i=>some (x i));change (2:R)^Sparse.unused P*_= _ at h
  simpa only [none_,pow_zero,one_mul,pinned_count] using h

noncomputable def mainValue {R:Type} [CommRing R] {V:Type} [Fintype V] [DecidableEq V] (F:CNF V):R:=
  ∑A,MvPolynomial.eval (fun i=>MainDifferences.point A (MainCNF.coord F i)) (MainGroups.whole (MainCNF.factors F))
theorem main {R:Type} [CommRing R] (c:Circuit (Fin w)) (pins:Pins w):
    mainValue (R:=R) (formula c pins)=(count c pins:R):=by
  have h:=MainCNF.weighted_semantics (formula c pins) (fun _ _=>(1:R))
  simpa [mainValue,MainGroups.mark,exact] using h
theorem main_pinned {R:Type} [CommRing R] (c:Circuit (Fin w)) (x:Fin w→Bool):
    mainValue (R:=R) (formula c (fun i=>some (x i)))=((c.eval x).toNat:R):=by rw [main,pinned_count]

end Paper7.NativeHardPins
#print axioms Paper7.NativeHardPins.pinned
#print axioms Paper7.NativeHardPins.main_pinned

