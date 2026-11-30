import Paper7.OrdinaryMenuShapeWireClasses
import Paper7.OrdinaryMenuBaseWires

/-! Recover the actual physical source-wire ordinal assigned to a baseline
seat from the two unsigned word banks, including every parity repair. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
open SourceSeats SourceHost NativePhysicalSlots

def numberAt (xs:List ℕ)(j:ℕ):ℕ:=(xs[j]?).getD 0
def named (a b:List ℕ)(r c j:ℕ):Bool:=decide (numberAt a j=r ∧ numberAt b j=c)
def members (a b:List ℕ)(r c:ℕ):List ℕ:=(List.range a.length).filter (named a b r c)
def symbol {a:ℕ}(w:Word a 64):ℕ:=(finFunctionFinEquiv w).val

private theorem word_eq {a:ℕ} (u v:Word a 64):symbol u=symbol v ↔ u=v:=
  ⟨fun h=>finFunctionFinEquiv.injective (Fin.ext h),congrArg symbol⟩

private theorem read_fn {n:ℕ} (f:Fin n→ℕ) (i:Fin n):numberAt (List.ofFn f) i.val=f i:=by
  rw [numberAt,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]
  rfl

private theorem read_member {n:ℕ} (ls:List (Fin n)) (i:Fin ls.length):numberAt (ls.map Fin.val) i.val=(ls.get i).val:=by
  rw [numberAt,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

private theorem mask_source (v:BaseSlot) (i:Fin (baselineWidth v.p)):
    v.mask_ i=named (tags v.p false) (tags v.p true) (symbol v.row) (symbol v.col) i.val:=by
  unfold named tags
  rw [read_fn,read_fn]
  let actual:=v.tags ((baselineNames v.p).name i)
  change decide (actual=cell v.z)=decide (symbol actual.1=symbol (cell v.z).1 ∧ symbol actual.2=symbol (cell v.z).2)
  exact decide_eq_decide.mpr (by rw [word_eq,word_eq,Prod.ext_iff])

private theorem recorded (v:BaseSlot):
    (slots v.mask_).map Fin.val=members (tags v.p false) (tags v.p true) (symbol v.row) (symbol v.col):=by
  let test:=named (tags v.p false) (tags v.p true) (symbol v.row) (symbol v.col)
  have h:v.mask_=test∘Fin.val:=funext (mask_source v)
  rw [slots,h,←List.filter_map,List.map_coe_finRange]
  change (List.range (baselineWidth v.p)).filter test=(List.range (tags v.p false).length).filter test
  simp only [tags,List.length_ofFn]

def seatNumber (a b:List ℕ)(e:SeatFiles.Entry):ℕ:=
  numberAt (members a b (symbol (cell e.z).1) (symbol (cell e.z).2)) (e.z.2.val+e.L*e.block)

theorem actual_seat (v:BaseSlot):v.rawID.val=seatNumber (tags v.p false) (tags v.p true) v.addr:=by
  unfold seatNumber
  change v.rawID.val=numberAt (members _ _ (symbol v.row) (symbol v.col)) (v.z.2.val+v.addr.L*v.addr.block)
  rw [←v.index_value,←recorded v,v.selected]
  exact (read_member (slots v.mask_) v.index).symm

#print axioms actual_seat
end Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
