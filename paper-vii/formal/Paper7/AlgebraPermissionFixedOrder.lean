import Paper7.AlgebraPermissionStreamProtocol

/-! For an arbitrary fixed ordering of all actual arcs, split its list
at its median. On every pass the two parties replay the original sequence
of bit reads and send the entire live state at the appropriate boundary. -/
namespace Paper7.PermissionFixedOrder
open Finset CopyCuts PermissionBalancedFour PermissionBalancedCut PermissionStreamProtocol
variable {N K b:ℕ}
abbrev Step (N b:ℕ):=ℕ→Edge N→Bool→Word b→Word b

def sweep (op:Step N b)(round:ℕ)(bits:Edge N→Bool)(order:List (Edge N))(s:Word b):Word b:=
  order.foldl (fun t e=>op round e (bits e) t) s

theorem congr_sweep (op:Step N b)(round:ℕ)(u v:Edge N→Bool)(xs:List (Edge N))(state:Word b)
    (same:∀e∈xs,u e=v e):sweep op round u xs state=sweep op round v xs state:=by
  induction xs generalizing state with
  | nil=>rfl
  | cons e xs ih=>change sweep op round u xs (op round e (u e) state)=sweep op round v xs (op round e (v e) state)
                  rw [same e List.mem_cons_self];exact ih _ (fun d hd=>same d (List.mem_cons_of_mem e hd))

def receive (C:Fin N×Fin N→Bool)(c:Bool)(x:Side C c)(e:Edge N):Bool:=if h:C e.val=c then x ⟨e,h⟩ else false

/-- The index counts further passes following the current one. -/
def machine (op:Step N b)(finish:Word b→Bool)(order:List (Edge N))(bits:Edge N→Bool):ℕ→ℕ→Word b→Bool
  | 0,r,s=>finish (sweep op r bits order s)
  | p+1,r,s=>machine op finish order bits p (r+1) (sweep op r bits order s)

def simulate (C:Fin N×Fin N→Bool)(op:Step N b)(finish:Word b→Bool)(L R:List (Edge N)):
    ℕ→ℕ→Flow (Side C false) (Side C true) (Word b)
  | 0,r=>.left (fun x=>sweep op r (receive C false x) L)
        (.finishRight (fun y s=>finish (sweep op r (receive C true y) R s)))
  | p+1,r=>.left (fun x=>sweep op r (receive C false x) L)
        (.right (fun y=>sweep op r (receive C true y) R) (simulate C op finish L R p (r+1)))

theorem communicated (C:Fin N×Fin N→Bool)(op:Step N b)(finish:Word b→Bool)(L R:List (Edge N))(p r:ℕ):
    bill (simulate C op finish L R p r)=(2*p+1)*b:=by
  induction p generalizing r with
  | zero=>simp [simulate,bill]
  | succ p ih=>simp only [simulate,bill,ih];ring

theorem replay (C:Fin N×Fin N→Bool)(op:Step N b)(finish:Word b→Bool)(L R:List (Edge N))
    (left_:∀e∈L,C e.val=false)(right_:∀e∈R,C e.val=true)(x:Side C false)(y:Side C true)(p r:ℕ)(s:Word b):
    run (simulate C op finish L R p r) s x y=machine op finish (L++R) (fill C x y) p r s:=by
  have left(r:ℕ)(s:Word b):sweep op r (receive C false x) L s=sweep op r (fill C x y) L s:=by
    apply congr_sweep;intro e l;have h:=left_ e l; simp [receive,fill,h]
  have right(r:ℕ)(s:Word b):sweep op r (receive C true y) R s=sweep op r (fill C x y) R s:=by
    apply congr_sweep;intro e l;have h:=right_ e l;simp [receive,fill,h]
  have joined (r:ℕ)(s:Word b):sweep op r (fill C x y) (L++R) s=sweep op r (fill C x y) R (sweep op r (fill C x y) L s):=List.foldl_append
  induction p generalizing r s with
  | zero=>simp only [simulate,run,machine,left,right,joined]
  | succ p ih=>simp only [simulate,run,machine,ih,left,right,joined]

variable (root:Fin N)(copy:Fin K)(large:2≤N)
include large in
theorem price (op:Step N b)(finish:Word b→Bool)(order:List (Edge N))(distinct:order.Nodup)(all:∀e,e∈order)
    (passes:ℕ)(positive:0<passes)(initial:Word b)
    (correct:∀bits,(machine op finish order bits (passes-1) 0 initial).toNat=value root copy bits .decision):
    quota N≤(2*passes-1)*b:=by
  let m:=order.length
  let L:=order.take (m/2);let R:=order.drop (m/2)
  have full:L++R=order:=List.take_append_drop .. 
  have pair: (L++R).Nodup:=full ▸ distinct
  have cut:=List.nodup_append.mp pair
  let A:=L.toFinset;let C:=paint A
  have sizeA:A.card=m/2:=(List.toFinset_card_of_nodup cut.1).trans (List.length_take_of_le (Nat.div_le_self _ _))
  have complete_:order.toFinset=univ:=eq_univ_of_forall (fun e=>List.mem_toFinset.mpr (all e))
  have total:m=Fintype.card (Edge N):=(List.toFinset_card_of_nodup distinct).symm.trans (complete_ ▸ card_univ)
  have many:2≤Fintype.card (Edge N):=by rw [edge_card];exact (show 2=2*1 by decide) ▸ Nat.mul_le_mul large (by omega)
  have bal:DNNF.Balanced (Fintype.card (Edge N)) A:=by constructor <;> omega
  have color(e:Edge N):C e.val=decide (e∉A):=CopyCuts.on_edge (fun (_:Unit) (i:Edge N) (_:Fin 1)=>decide (i∉A)) (fun _=>0) () e
  have l(e:Edge N)(inside:e∈L):C e.val=false:=by rw [color];exact decide_eq_false (fun no=>no (List.mem_toFinset.mpr inside))
  have r(e:Edge N)(inside:e∈R):C e.val=true:=by rw [color];exact decide_eq_true (fun yes=>cut.2.2 _ (List.mem_toFinset.mp yes) _ inside rfl)
  let P:=simulate C op finish L R (passes-1) 0
  have h:=PermissionStreamProtocol.price C root copy P initial (paint_balanced A bal) large (fun x y=>by
    rw [show run P initial x y=_ from replay C op finish L R l r x y (passes-1) 0 initial,full];exact correct _)
  rw [show bill P=(2*(passes-1)+1)*b from communicated ..] at h
  exact (show 2*(passes-1)+1=2*passes-1 by omega) ▸ h

#print axioms communicated
#print axioms replay
#print axioms price
end Paper7.PermissionFixedOrder
