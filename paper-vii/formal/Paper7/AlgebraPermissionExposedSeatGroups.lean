import Paper7.AlgebraSourceSeating
import Paper7.FinitePrecisionExposingLabels

/-! Every retained column symbol occupies exactly the same number of
physical seats. The port-to-seat bijection then counts two seats per
actual subdivided column within each group. -/
namespace Paper7.PermissionExposedSeatGroups
open SourceSeats ExposureSeats ExposedOrdinary NativeNetwork SubdivisionSpin Finset
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable

def color (i:Fin a) (z:Seat a r b):Fin r:=(cell z).2 i
abbrev Fiber (a r b:ℕ) (i:Fin a) (g:Fin r):={z:Seat a r b // color i z=g}

noncomputable def recolor (i:Fin a) (g h:Fin r):Fiber a r b i g ≃ Fiber a r b i h:=by
  let e:=Equiv.swap g h
  let w:SourceSeats.Word a r≃SourceSeats.Word a r:=Equiv.piCongrRight fun _=>e
  let f:Seat a r b≃Seat a r b:=(chart a r b).trans
    ((Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) w) (Equiv.refl _)).trans (chart a r b).symm)
  apply Equiv.subtypeEquiv f
  intro z
  have labeled:color i (f z)=e (color i z):=by
    change ((chart a r b) ((chart a r b).symm _)).1.2 i=_
    rw [Equiv.apply_symm_apply];rfl
  rw [labeled,←show e g=h from Equiv.swap_apply_left ..,Equiv.apply_eq_iff_eq]

theorem uniform (i:Fin a) (g:Fin r):r*Fintype.card (Fiber a r b i g)=Fintype.card (Seat a r b):=by
  have all_:=Fintype.card_congr (Equiv.sigmaFiberEquiv (color (b:=b) i:Seat a r b→Fin r))
  rw [Fintype.card_sigma] at all_
  change (∑j:Fin r,Fintype.card (Fiber a r b i j))=_ at all_
  have perm (j:Fin r):Fintype.card (Fiber a r b i j)=Fintype.card (Fiber a r b i g):=Fintype.card_congr (recolor i j g)
  simpa only [funext perm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using all_

variable {k r b:ℕ} {E V R:Type} [Fintype E] [Fintype V] [CommRing R]
  (own:E×Bool→V) (l:V→Word (k+2) r) (c:E→Word (k+2) r)
  (slot:E×Bool↪Segment k r b) (good:∀e,Core (cell (seat (slot e) 0)))
  (load:∀e,cell (seat (slot e) 0)=originalClass own l c e)
  (T:OrdinaryMenu.Tensors own R) (pol:ExposureSeats.Units slot→Bool) (i:Fin (k+2))
local notation "P" => packing own slot good T pol
local notation "O" => groups own l c slot good load T pol i

def endPorts (E U:Type):((E⊕U)×Bool)≃((E×Bool)⊕(U×Bool)) where
  toFun x:=vertexPort x.1 x.2
  invFun x:=x.elim (fun a=>(.inl a.1,a.2)) (fun b=>(.inr b.1,b.2))
  left_inv x:=by rcases x with ⟨x|y,v⟩ <;> rfl
  right_inv x:=by rcases x with ⟨x,v⟩|⟨y,v⟩ <;> rfl

noncomputable def selected (g:Fin r):Owned P O g × Bool ≃ Fiber (k+2) r b i g:=by
  let W:=E⊕ExposureSeats.Units slot
  let f:W×Bool≃Seat (k+2) r b:=(endPorts E _).trans (positions slot good)
  let pack_:Owned P O g×Bool≃{v:W×Bool // (O).cg v.1=g}:={
    toFun:=fun v=>⟨(v.1.val,v.2),v.1.property⟩
    invFun:=fun v=>(⟨v.val.1,v.property⟩,v.val.2)
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  apply pack_.trans (Equiv.subtypeEquiv f _)
  rintro ⟨w,j⟩
  have key:=congrArg (fun z:Cell (k+2) r=>z.2 i) (labels own l c slot good load T pol (f (w,j)))
  change (colWords c slot good ((network own T pol).right ((positions slot good).symm
    ((positions slot good) (vertexPort w j))))) i=color i (f (w,j)) at key
  rw [Equiv.symm_apply_apply] at key
  have owner_:(network own T pol).right (vertexPort w j)=w:=by cases w <;> rfl
  rw [owner_] at key
  change (colWords c slot good w) i=g ↔ color i (f (w,j))=g
  rw [key]

theorem count (g:Fin r):r*(Fintype.card (Owned P O g)*2)=Fintype.card (Seat (k+2) r b):=by
  have c_:=Fintype.card_congr (selected own l c slot good load T pol i g)
  rw [Fintype.card_prod,Fintype.card_bool] at c_
  rw [c_];exact uniform i g

#print axioms uniform
#print axioms count
end Paper7.PermissionExposedSeatGroups
