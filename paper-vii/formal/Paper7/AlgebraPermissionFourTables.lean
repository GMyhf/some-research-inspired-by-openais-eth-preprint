import Paper7.AlgebraPermissionFourIntersections
import Paper7.AlgebraPermissionBridgeCycles

/-! The actual two sides of an arbitrary red/blue arc cut take their
coordinates from two whole diagonal Hamiltonian cycles. Every supported
cycle and every hard input on this Cartesian grid can be recovered. -/
namespace Paper7.PermissionFourTables
open Equiv Finset HCSwitch PermissionBridgeReach PermissionBridgeCycles CycleCompletion
open scoped Classical
variable {B V:Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
  (S:Blocks B V)(C:V×V→Bool)

def owned (color x y:Bool):Bool:=if color then y else x

def table (x y:B→Bool):Graph V:=fun u v=>
  if C (u,v) then decide (route S y u=v) else decide (route S x u=v)

def label (b:B)(h:Bool)(j:Fin 3):Bool:=C (directed S b (h,j))

def permitted (b:B)(x y h:Bool):Bool:=decide (∀j,owned (label S C b h j) x y=h)

omit [Fintype V] [DecidableEq B] in
theorem atArc (x y:B→Bool)(b:B)(h:Bool)(j:Fin 3):
    let e:=directed S b (h,j)
    table S C x y e.1 e.2=true ↔ owned (label S C b h j) (x b) (y b)=h:=by
  dsimp only;unfold table owned label;cases color:C (directed S b (h,j)) <;> simp only [Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,uses]

omit [Fintype V] [DecidableEq B] in
theorem structural (x y:B→Bool)(f:Perm V)(use_:∀u,table S C x y u (f u)=true):Shape S f:=by
  apply (supports S f).mp;intro u;have h:=use_ u;unfold table at h;split at h
  next=>rw [←of_decide_eq_true h];exact (supports S _).mpr (route_shape S y) u
  next=>rw [←of_decide_eq_true h];exact (supports S _).mpr (route_shape S x) u

omit [Fintype V] [DecidableEq B] in
theorem legal (x y z:B→Bool):(∀u,table S C x y u (route S z u)=true) ↔ ∀b,permitted S C b (x b) (y b) (z b)=true:=by
  constructor
  · intro live b;apply decide_eq_true;intro j
    let e:=directed S b (z b,j)
    have arc:route S z e.1=e.2:=(uses S z b (z b) j).mpr rfl
    exact (atArc S C x y b (z b) j).mp (arc ▸ live e.1)
  · intro ok u
    by_cases out:Other S u
    · simp only [table,connector S z u out,connector S x u out,connector S y u out,decide_true,ite_self]
    · simp only [Other,not_forall,not_and_or,not_not] at out
      obtain ⟨b,pos⟩:=out
      have tails:∀(h:Bool)(i:Fin 3),∃j:Fin 3,(localArc (h,j)).1=i.castSucc:=by decide
      obtain ⟨i,ui⟩:∃i:Fin 3,u=v S b i.castSucc:=by
        rcases pos with hu|hu|hu
        · exact ⟨0,hu⟩
        · exact ⟨1,hu⟩
        · exact ⟨2,hu⟩
      obtain ⟨j,tj⟩:=tails (z b) i
      let e:=directed S b (z b,j)
      have eu:u=e.1:=ui.trans (congrArg (v S b) tj.symm)
      have arc:route S z e.1=e.2:=(uses S z b (z b) j).mpr rfl
      rw [eu,arc]
      exact (atArc S C x y b (z b) j).mpr ((show ∀j,owned (label S C b (z b) j) (x b) (y b)=z b from of_decide_eq_true (ok b)) j)

def weight (b:B)(x y:Bool):ℕ:=(permitted S C b x y false).toNat+(permitted S C b x y true).toNat

noncomputable def all (x y:B→Bool):((b:B)→{h:Bool//permitted S C b (x b) (y b) h=true}) ≃ PermissionBridgeCycles.Cycles (table S C x y) where
  toFun z:=⟨⟨route S (fun b=>(z b).val),route_spans S _⟩,(legal S C x y _).mpr (fun b=>(z b).property)⟩
  invFun f:=
    let hf:=structural S C x y f.val.val f.property
    let z:=choosePath S f.val.val
    let eq:=same_path S (route_shape S z) hf (read_route _ _)
    let ok:∀b,permitted S C b (x b) (y b) (z b)=true:=(legal S C x y z).mp (eq ▸ f.property)
    fun b=>⟨z b,ok b⟩
  left_inv z:=by funext b;apply Subtype.ext;exact congrFun (read_route S _) b
  right_inv f:=by apply Subtype.ext;apply Subtype.ext;exact same_path S (route_shape _ _) (structural S C x y _ f.property) (read_route _ _)

omit [Fintype V] in
theorem soft (x y:B→Bool):Nat.card (PermissionBridgeCycles.Cycles (table S C x y))=∏b,weight S C b (x b) (y b):=by
  rw [←Nat.card_congr (all S C x y),Nat.card_eq_fintype_card,Fintype.card_pi]
  exact prod_congr rfl (fun b _=>local_choices _)

def hard (G:Graph V):Prop:=∃f:Spanning V,∀u v,G u v=true ↔ f.val u=v

omit [Fintype V] [DecidableEq B] in
theorem exact_hard (x y:B→Bool)(mixed:∀b c,∃h j,label S C b h j=c):
    hard (table S C x y) ↔ x=y:=by
  constructor
  · rintro ⟨f,law⟩
    have live(u:V):table S C x y u (f.val u)=true:=(law u _).mpr rfl
    let z:=choosePath S f.val
    have eq:route S z=f.val:=same_path S (route_shape S z) (structural S C x y f.val live) (read_route _ _)
    have value (b:B)(c:Bool):owned c (x b) (y b)=z b:=by
      obtain ⟨h,j,at_⟩:=mixed b c
      let e:=directed S b (h,j)
      have same:owned c (x b) (y b)=h ↔ z b=h:=by
        rw [←at_]
        exact (atArc S C x y b h j).symm.trans ((law e.1 e.2).trans (eq ▸ uses S z b h j))
      cases h <;> cases m:owned c (x b) (y b) <;> cases n:z b <;> simp_all
    funext b;exact (value b false).trans (value b true).symm
  · rintro rfl
    exact ⟨⟨route S x,route_spans S x⟩,fun u v=>by simp only [table,ite_self,decide_eq_true_eq]⟩

#print axioms legal
#print axioms soft
#print axioms exact_hard
end Paper7.PermissionFourTables
