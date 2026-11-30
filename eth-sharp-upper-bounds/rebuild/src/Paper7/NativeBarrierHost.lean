import Paper7.NativeBarrierSeats
import Paper7.NativeBarrierStarDeformation

/-! The original Boolean tensor family: slot zero has (1,2b), slot
one has R_b, and every other physical row is the all-ones unary. -/
namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets SourceSeats
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R:Type} [Fintype I] [CommRing R] {k r b:ℕ}
variable (γ:Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool) (T:(I→Bool)→R)

def row:Wires γ copies→Bool→R
  | .inl i,x=>if x then (if switch i then 2 else 0) else 1
  | .inr (.inl i),x=>if switch i then (if x then 1 else 0) else (if x then 2 else 1)
  | .inr (.inr _),_=>1
def pins:Pins γ copies→Bool:=Sum.elim switch (fun _=>false)
noncomputable abbrev Netw:=star T (row γ copies switch) (pins γ copies switch)
noncomputable abbrev packing:=NativeBarrierSeats.pack (Netw γ copies switch T) (seating γ copies).symm

noncomputable def rowWord (v:Wires γ copies):Word (k+1) r:=(NativeBarrierSeats.cell (seating γ copies v)).1
noncomputable def colWord:Unit⊕Pins γ copies→Word (k+1) r:=
  Sum.elim (fun _=>γ) (fun j=>(NativeBarrierSeats.cell (seating γ copies (.inr j))).2)

theorem labels (z:NativeBarrierSeats.Seat (k+1) r b):
    (rowWord γ copies ((Netw γ copies switch T).left ((seating γ copies).symm z)),
     colWord γ copies ((Netw γ copies switch T).right ((seating γ copies).symm z)))=NativeBarrierSeats.cell z:=by
  obtain ⟨e,rfl⟩:=(seating γ copies).surjective z
  rw [Equiv.symm_apply_apply]
  cases e with
  | inl i=>
    change ((NativeBarrierSeats.cell (seating γ copies (.inl i))).1,γ)=_
    rw [data_seat,NativeBarrierSeats.marked_cell]
  | inr j=>rfl

noncomputable def groups (d:Fin (k+1)):=NativeBarrierSeats.owners (Netw γ copies switch T) (seating γ copies).symm
  (rowWord γ copies) (colWord γ copies) (labels γ copies switch T) d

theorem true_load (c:Cell (k+1) r):
    Fintype.card {e:(Netw γ copies switch T).E//
      (rowWord γ copies ((Netw γ copies switch T).left e),
       colWord γ copies ((Netw γ copies switch T).right e))=c}=b*2^(k+1):=by
  let eq:{z:NativeBarrierSeats.Seat (k+1) r b//NativeBarrierSeats.cell z=c}≃
      {e:(Netw γ copies switch T).E//
      (rowWord γ copies ((Netw γ copies switch T).left e),colWord γ copies ((Netw γ copies switch T).right e))=c}:=
    Equiv.subtypeEquiv (seating γ copies).symm
      (fun z=>⟨fun h=>(labels γ copies switch T z).trans h,fun h=>(labels γ copies switch T z).symm.trans h⟩)
  exact (Fintype.card_congr eq).symm.trans (NativeBarrierSeats.class_size c)

omit [Fintype I] in
theorem pin_row (j:Pins γ copies):row (R:=R) γ copies switch (.inr j) (pins γ copies switch j)=1:=by
  rcases j with i|u
  · cases h:switch i <;> simp [row,pins,h]
  · rfl

theorem original:
    contraction (Netw γ copies switch T)=
      ∑x:I→Bool,T x*∏i,if x i then (if switch i then 2 else 0) else 1:=by
  rw [star_value]
  simp only [pin_row,Finset.prod_const_one,mul_one]
  rfl

omit [Fintype I] in
theorem data_at_zero (i:I):blend (row (R:=R) γ copies switch (.inl i)) 0=1:=by simp [blend,row]
omit [Fintype I] in
theorem pin_at_negative (i:I) (x:Bool):
    blend (row (R:=R) γ copies switch (.inr (.inl i))) (if x then -1 else 0)=
      if x=switch i then (if switch i then -1 else 1) else 0:=by
  cases h:switch i <;> cases x <;> simp [blend,row,h]
  ring
omit [Fintype I] in
theorem free_at_any (j:Free γ copies) (x:R):blend (row γ copies switch (.inr (.inr j))) x=1:=by simp [blend,row]

theorem selected (f:(I→Bool)→R):
    (∑x:I→Bool,f x*∏i,if x i=switch i then (if switch i then (-1:R) else 1) else 0)=
      f switch*∏i,if switch i then (-1:R) else 1:=by
  classical
  rw [Finset.sum_eq_single switch]
  · simp
  · intro x _ different
    obtain ⟨i,bad⟩:∃i,x i≠switch i:=by by_contra! h;exact different (funext h)
    have zero:(∏j,if x j=switch j then (if switch j then (-1:R) else 1) else 0)=0:=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg bad)
    rw [zero,mul_zero]
  · simp

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.true_load
#print axioms Paper7.NativeBarrierHost.original
#print axioms Paper7.NativeBarrierHost.selected
