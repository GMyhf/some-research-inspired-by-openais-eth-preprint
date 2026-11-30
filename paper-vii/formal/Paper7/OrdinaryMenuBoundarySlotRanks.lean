import Paper7.OrdinaryMenuBoundaryWireMarks

/-! Identify the ordinal of the actual placed wire in the source file.
In a designated slot its marked address determines a unique half-wire.
Every other slot uses the public prefix rank in the two ordered
complements inside its own oriented cell. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal
open LiteralFiles SourceSeats SourceHost SourceFormula NativePhysicalSlots
open scoped Classical
structure Slot where
  p : Formula
  active : 0<ar p
  scarce : ∀x y,16*originalLoad p x y<height_ p
  z : SourceSeats.Seat (ar p) 64 (copies_ p)
namespace Slot
private def scanMask {X:Type} (order:Order X) (p:X→Prop) [DecidablePred p] (i:Fin order.n):Bool:=
  decide (p (order.name i))
private theorem scan_length {X:Type} (order:Order X) (p:X→Prop) [DecidablePred p]:
    (order.restrict p).n=(slots (scanMask order p)).length:=rfl
private theorem scan_rank {X:Type} (order:Order X) (p:X→Prop) [DecidablePred p]
    (v:{x // p x}) (occupied:scanMask order p (order.name.symm v.val)=true):
    Fin.cast (scan_length order p) ((order.restrict p).name.symm v)=
      ordinal (scanMask order p) (order.name.symm v.val) occupied:=rfl
private theorem scan_pair {X:Type} (order:Order X) (p:X→Prop) [DecidablePred p]
    (q:{x // p x}→Prop) [DecidablePred q] (i:Fin ((order.restrict p).restrict q).n):
    order.name.symm ((((order.restrict p).restrict q).name i).val.val)=
      NativePhysicalSlots.physical (scanMask order p) (Fin.cast (scan_length order p)
        (NativePhysicalSlots.physical (scanMask (order.restrict p) q) (Fin.cast (scan_length _ q) i))):=
  order.name.symm_apply_apply _
private theorem order_size {X Y:Type} (x:Order X) (y:Order Y) (e:X≃Y):x.n=y.n:=
  (Fintype.card_fin x.n).symm.trans ((Fintype.card_congr ((x.name.trans e).trans y.name.symm)).trans (Fintype.card_fin y.n))
private def remainingOrdinal {X Y I:Type} [Fintype X] [Fintype Y] [Fintype I]
    (x:Order X) (y:Order Y) (s:I↪X) (w:I↪Y) (size:Fintype.card X=Fintype.card Y) (i:remaining s):
    Fin (y.restrict (·∉Set.range w)).n:=Fin.cast
      (order_size (x.restrict (·∉Set.range s)) (y.restrict (·∉Set.range w)) (rest x y s w size))
      ((x.restrict (·∉Set.range s)).name.symm i)
private theorem remaining_value {X Y I:Type} [Fintype X] [Fintype Y] [Fintype I]
    (x:Order X) (y:Order Y) (s:I↪X) (w:I↪Y) (size:Fintype.card X=Fintype.card Y) (i:remaining s):
    extend x y s w size i.val=((y.restrict (·∉Set.range w)).name
      (Fin.cast (order_size (x.restrict (·∉Set.range s)) (y.restrict (·∉Set.range w)) (rest x y s w size))
        ((x.restrict (·∉Set.range s)).name.symm i))).val:=fill_rest x y s w size i

private theorem remaining_image {X Y I Z:Type} [Fintype X] [Fintype Y] [Fintype I]
    (x:Order X) (y:Order Y) (s:I↪X) (w:I↪Y) (size:Fintype.card X=Fintype.card Y)
    (read:Y→Z) (i:remaining s):
    read (extend x y s w size i.val)=read ((y.restrict (·∉Set.range w)).name
      (remainingOrdinal x y s w size i)).val:=congrArg read (remaining_value x y s w size i)

private def reservationDec {X I:Type} [Fintype X] [Fintype I] (s:I↪X):
    DecidablePred (fun z=>z∉Set.range s):=fun z=>inferInstanceAs (Decidable (z∉Set.range s))

private theorem remaining_chosen {X Y I Z:Type} [Fintype X] [Fintype Y] [Fintype I]
    (x:Order X) (y:Order Y) (s:I↪X) (w:I↪Y) (size:Fintype.card X=Fintype.card Y)
    (ds:DecidablePred (fun z=>z∉Set.range s)) (dw:DecidablePred (fun z=>z∉Set.range w))
    (i:remaining s) (j:Fin (@Order.restrict Y y (·∉Set.range w) dw).n)
    (number:j.val=((@Order.restrict X x (·∉Set.range s) ds).name.symm i).val) (read:Y→Z):
    read (extend x y s w size i.val)=read ((@Order.restrict Y y (·∉Set.range w) dw).name j).val:=by
  have ex:ds=reservationDec s:=Subsingleton.elim _ _
  have ey:dw=reservationDec w:=Subsingleton.elim _ _
  subst ds
  subst dw
  have eq_:j=remainingOrdinal x y s w size i:=Fin.ext number
  rw [eq_]
  exact remaining_image x y s w size read i

private theorem raw_remaining {X Y I:Type} [Fintype X] [Fintype I] (x:Order X) (y:Order Y)
    (p:Y→Prop) [DecidablePred p] [Fintype {z // p z}] (s:I↪X) (w:I↪{z // p z})
    (size:Fintype.card X=Fintype.card {z // p z})
    (ds:DecidablePred (fun z=>z∉Set.range s)) (dw:DecidablePred (fun z=>z∉Set.range w))
    (i:remaining s) (j:Fin (@Order.restrict _ (y.restrict p) (·∉Set.range w) dw).n)
    (number:j.val=((@Order.restrict X x (·∉Set.range s) ds).name.symm i).val)
    (v:Y) (placed:v=(extend x (y.restrict p) s w size i.val).val):
    y.name.symm v=NativePhysicalSlots.physical (scanMask y p) (Fin.cast (scan_length y p)
      (NativePhysicalSlots.physical (@scanMask _ (y.restrict p) (·∉Set.range w) dw)
        (Fin.cast (@scan_length _ (y.restrict p) (·∉Set.range w) dw) j))):=by
  have coord:=placed.trans (remaining_chosen x (y.restrict p) s w size ds dw i j number Subtype.val)
  exact (congrArg y.name.symm coord).trans (@scan_pair Y y p _ (·∉Set.range w) dw j)

private theorem placed_use {a r b:ℕ} {U V:Type} [Fintype U] [Fintype V] (own:U×Bool→V)
    (l:V→SourceSeats.Word a r) (c:U→SourceSeats.Word a r) (names:Order U) (ha:0<a)
    (small:∀x y,16*oldLoad own l c x y<height a b) (z:SourceSeats.Seat a r b):
    placement own l c names ha small z=(extend (classSize (cell z))
      ((OrdinaryMenuPublic.wires (b:=b) own l c names).restrict (fun w=>OrdinaryMenuPublic.key (b:=b) own l c w=cell z))
      (markPos ha (cell z)) (markedWire own l c ha small (cell z))
      ((class_size (cell z)).trans (fiber own l c (capacity own l c small) (cell z)).symm) ⟨z,rfl⟩).val:=
  assemble_use (OrdinaryMenuPublic.key (b:=b) own l c) (within own l c names ha small) z

abbrev geo (q : Slot) : SeatFiles.Entry := ⟨ar q.p,copies_ q.p,q.z⟩
abbrev wireNames (q : Slot) := OrdinaryMenuPublic.wires (b:=copies_ q.p) (sideOwner q.p.F) (rows q.p) (cols q.p) (places q.p)
abbrev K (q : Slot) := OrdinaryMenuPublic.key (b:=copies_ q.p) (sideOwner q.p.F) (rows q.p) (cols q.p)
abbrev class_ (q : Slot) := cell q.z
abbrev seats_ (q : Slot) := classSize (b:=copies_ q.p) q.class_
abbrev wires_ (q : Slot) := q.wireNames.restrict (fun w=>q.K w=q.class_)
abbrev pos (q : Slot) := markPos (b:=copies_ q.p) q.active q.class_
abbrev wiresMark (q : Slot) := markedWire (sideOwner q.p.F) (rows q.p) (cols q.p) q.active q.scarce q.class_
def equalSize (q : Slot) : Fintype.card (Fibre (cell (b:=copies_ q.p)) q.class_)=Fintype.card (Fibre q.K q.class_) :=
  (class_size q.class_).trans (fiber (sideOwner q.p.F) (rows q.p) (cols q.p)
    (capacity (sideOwner q.p.F) (rows q.p) (cols q.p) q.scarce) q.class_).symm
def drawn (q : Slot) := placement (sideOwner q.p.F) (rows q.p) (cols q.p) (places q.p) q.active q.scarce q.z
def rawID (q : Slot) := q.wireNames.name.symm q.drawn
abbrev genuine (q : Slot) := q.wiresMark (seatMark q.z)
def markedID (q : Slot) := q.wireNames.name.symm q.genuine.val
def hitsMarked (q : Slot) (i : Fin q.wireNames.n) : Bool :=
  decide (q.K (q.wireNames.name i)=q.class_ ∧
    wireMark (sideOwner q.p.F) (rows q.p) (cols q.p) (q.wireNames.name i)=some (markCode (seatMark q.z)))
theorem marked_iff (q : Slot) (i : Fin q.wireNames.n) : q.hitsMarked i=true ↔ i=q.markedID := by
  rw [hitsMarked,decide_eq_true_eq]
  constructor
  · rintro ⟨hc,law⟩
    let w : Fibre q.K q.class_ := ⟨q.wireNames.name i,hc⟩
    have eq_ := (unique_mark (sideOwner q.p.F) (rows q.p) (cols q.p) q.active q.scarce q.class_ w (seatMark q.z)).mp law
    have same := congrArg (fun v:Fibre q.K q.class_=>q.wireNames.name.symm v.val) eq_
    exact (q.wireNames.name.symm_apply_apply i).symm.trans same
  · rintro rfl
    rw [markedID,Equiv.apply_symm_apply]
    exact ⟨q.genuine.property,reads_mark (sideOwner q.p.F) (rows q.p) (cols q.p) q.active q.scarce _ _⟩
theorem marked_first (q : Slot) : 0<(slots q.hitsMarked).length := by
  let ix := ordinal q.hitsMarked q.markedID ((q.marked_iff _).2 rfl)
  exact (Nat.zero_le ix.val).trans_lt ix.isLt
theorem find_marked (q : Slot) (yes : extremeSeat q.z=true) :
    q.rawID=physical q.hitsMarked ⟨0,q.marked_first⟩ := by
  have same := prescribed (sideOwner q.p.F) (rows q.p) (cols q.p) (places q.p) q.active q.scarce q.class_ (seatMark q.z)
  rw [slot_of_mark q.active q.z yes] at same
  exact (congrArg q.wireNames.name.symm same).trans
    ((q.marked_iff _).mp (occupied q.hitsMarked ⟨0,q.marked_first⟩)).symm

def hostMask (q : Slot) : Fin q.wireNames.n→Bool := scanMask q.wireNames (fun w=>q.K w=q.class_)
def seatMask (q : Slot) : Fin q.seats_.n→Bool := scanMask q.seats_ (·∉Set.range q.pos)
def gapMask (q : Slot) : Fin q.wires_.n→Bool := scanMask q.wires_ (·∉Set.range q.wiresMark)
abbrev leftOrder (q : Slot) := q.seats_.restrict (·∉Set.range q.pos)
abbrev rightOrder (q : Slot) := q.wires_.restrict (·∉Set.range q.wiresMark)
def count_eq (q : Slot) : q.leftOrder.n=q.rightOrder.n :=
  order_size q.leftOrder q.rightOrder (rest q.seats_ q.wires_ q.pos q.wiresMark q.equalSize)
private theorem seat_count (q:Slot):q.leftOrder.n=(slots q.seatMask).length:=scan_length q.seats_ _
private theorem gap_count (q:Slot):q.rightOrder.n=(slots q.gapMask).length:=scan_length q.wires_ _
theorem host_count (q:Slot):q.wires_.n=(slots q.hostMask).length:=scan_length q.wireNames _
theorem host_test (q:Slot) (i:Fin q.wireNames.n) :
    q.hostMask i=decide (q.K (q.wireNames.name i)=q.class_):=rfl
theorem gap_test (q:Slot) (i:Fin q.wires_.n) :
    q.gapMask i=decide (q.wires_.name i∉Set.range q.wiresMark):=rfl
theorem seat_test (q:Slot) (i:Fin q.seats_.n) :
    q.seatMask i=decide (q.seats_.name i∉Set.range q.pos):=rfl
theorem selection (q:Slot) (i:Fin q.wires_.n) :
    (q.wires_.name i).val=q.wireNames.name (physical q.hostMask (Fin.cast q.host_count i)):=rfl
def baseIndex (q : Slot) : Fin q.seats_.n := q.seats_.name.symm ⟨q.z,rfl⟩
theorem base_value (q : Slot) : q.baseIndex.val=q.z.2.val+q.geo.L*q.geo.block := rfl
def point (q : Slot) (no : extremeSeat q.z=false) : remaining q.pos :=
  ⟨⟨q.z,rfl⟩,(seat_available q.active q.class_ _).2 no⟩
def seatOrdinal (q : Slot) (no : extremeSeat q.z=false) : Fin (slots q.seatMask).length :=
  Fin.cast (seat_count q) (q.leftOrder.name.symm (q.point no))
theorem free_seat (q : Slot) (no : extremeSeat q.z=false) : q.seatMask q.baseIndex=true := by
  change decide (q.seats_.name (q.seats_.name.symm ⟨q.z,rfl⟩)∉Set.range q.pos)=true
  rw [Equiv.apply_symm_apply,decide_eq_true_eq]
  exact (q.point no).property
theorem actual_rank (q : Slot) (no : extremeSeat q.z=false) :
    q.seatOrdinal no=ordinal q.seatMask q.baseIndex (q.free_seat no) :=
  scan_rank q.seats_ (·∉Set.range q.pos) (q.point no) (q.free_seat no)
private def paired (q:Slot) (no:extremeSeat q.z=false):Fin q.rightOrder.n:=
  Fin.cast q.count_eq (q.leftOrder.name.symm (q.point no))
def gapOrdinal (q : Slot) (no : extremeSeat q.z=false) : Fin (slots q.gapMask).length :=
  Fin.cast (gap_count q) (paired q no)
def classOrdinal (q : Slot) (no : extremeSeat q.z=false) : Fin (slots q.hostMask).length :=
  Fin.cast (host_count q) (NativePhysicalSlots.physical q.gapMask (q.gapOrdinal no))

attribute [local irreducible] NativeGraphLabels.finalWord LiteralFiles.places SourceSeats.markPos
  OrdinaryMenuPublic.Boundary.markedWire OrdinaryMenuPublic.classSize remainingOrdinal

private theorem drawn_from (q:Slot) (no:extremeSeat q.z=false):
    q.drawn=(extend q.seats_ q.wires_ q.pos q.wiresMark q.equalSize (q.point no).val).val:=
  placed_use (sideOwner q.p.F) (rows q.p) (cols q.p) (places q.p) q.active q.scarce q.z

attribute [local irreducible] OrdinaryMenuPublic.Order.restrict Boundary.extend OrdinaryMenuPublic.wires

set_option maxHeartbeats 1000000 in
theorem find_gap (q : Slot) (no : extremeSeat q.z=false) :
    q.rawID=NativePhysicalSlots.physical q.hostMask (q.classOrdinal no) :=
  raw_remaining (X:=Fibre (cell (b:=copies_ q.p)) q.class_) (I:=Fin (copies_ q.p)×Bool)
    q.seats_ q.wireNames (fun w=>q.K w=q.class_) q.pos q.wiresMark q.equalSize
    (fun z=>inferInstanceAs (Decidable (z∉Set.range q.pos)))
    (fun z=>inferInstanceAs (Decidable (z∉Set.range q.wiresMark))) (q.point no)
    (paired q no) rfl q.drawn (drawn_from q no)

end Slot
end Paper7.OrdinaryMenuPublic.Boundary.Literal
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.find_marked
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.actual_rank
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.find_gap
