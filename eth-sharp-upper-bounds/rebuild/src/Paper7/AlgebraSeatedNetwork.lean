import Paper7.AlgebraSourceSeating

/-! The ordered-class chart is an actual certified Appendix D packing
of the underlying graph, with common physical row/column wire, and with
all group owners and slot-digit orientations derived at every coordinate. -/

namespace Paper7.SourceSeats

open NativePackets NativeTiles NativeNetwork ModeLabels
attribute [local instance] Classical.propDecidable

variable {a r b:ℕ} {E R:Type} [CommRing R]

abbrev Fibre (f:E→Cell a r) (c:Cell a r) := {x:E // f x=c}

def assemble (f:E→Cell a r)
    (e:(c:Cell a r)→Fibre (cell (b:=b)) c ≃ Fibre f c) : Seat a r b ≃ E :=
  ((Equiv.sigmaFiberEquiv (cell (b:=b))).symm.trans (Equiv.sigmaCongrRight e)).trans (Equiv.sigmaFiberEquiv f)

theorem assemble_use (f:E→Cell a r) (e:(c:Cell a r)→Fibre (cell (b:=b)) c ≃ Fibre f c)
    (z:Seat a r b) : assemble f e z=(e (cell z) ⟨z,rfl⟩).val := rfl

theorem assemble_cell (f:E→Cell a r) (e:(c:Cell a r)→Fibre (cell (b:=b)) c ≃ Fibre f c)
    (z:Seat a r b) : f (assemble f e z)=cell z :=
  (e (cell z) ⟨z,rfl⟩).property

def full (a B:ℕ) : Layout a B where
  rows _:=2^a
  cols _:=2^a
  rowSlot _:=id
  colSlot _:=id
  row_inj _:=Function.injective_id
  col_inj _:=Function.injective_id

abbrev pages (a r b:ℕ) := Fintype.card (Page a r b)
noncomputable def page (a r b:ℕ) : Fin (pages a r b) ≃ Page a r b := (Fintype.equivFin _).symm

noncomputable def seatChart (a r b:ℕ) : Row (full a (pages a r b)) ≃ Seat a r b where
  toFun z:=(page a r b z.1,z.2)
  invFun z:=⟨(page a r b).symm z.1,z.2⟩
  left_inv :=by rintro ⟨p,i⟩;simp
  right_inv :=by rintro ⟨p,i⟩;simp

variable (N:Net R) (e:Seat a r b ≃ N.E)

noncomputable def pack : Packing N a (pages a r b) where
  P:=full a (pages a r b)
  M:={mate:=fun _=>Equiv.refl _,identifies:=fun _ _=>rfl}
  rowWire:=(seatChart a r b).trans e
  colWire:=(seatChart a r b).trans e
  aligns _ _:=rfl

noncomputable def symbols (d:Fin a) : Symbols (pages a r b) r :=
  fun p v=>if v then ((page a r b p).1.1 d) else ((page a r b p).1.2 d)

noncomputable def rowGroup (d:Fin a) (p:Fin (pages a r b)) (i:Slot a) := (cell (page a r b p,i)).1 d
noncomputable def colGroup (d:Fin a) (p:Fin (pages a r b)) (i:Slot a) := (cell (page a r b p,i)).2 d

noncomputable def tiles (d:Fin a) := ofGroups (full a (pages a r b)) (rowGroup (b:=b) (r:=r) d)
  (colGroup (b:=b) (r:=r) d) d.val

theorem row_group (d:Fin a) (p:Fin (pages a r b)) (g:Fin r) (i:Fin ((tiles d).rows p g)) :
    rowGroup d p ((tiles d).rowAt p ⟨g,i⟩)=g :=
  ((Fintype.equivFin {j:Slot a // rowGroup d p j=g}).symm i).property

theorem col_group (d:Fin a) (p:Fin (pages a r b)) (g:Fin r) (u:Tile d.val) (i:Fin ((tiles d).cols p g u)) :
    colGroup d p ((tiles d).colAt p ⟨g,u,i⟩)=g :=
  ((Fintype.equivFin {j:{x:Slot a // colGroup d p x=g} // base j.val.val d.val=u}).symm i).val.property

theorem col_base (d:Fin a) (p:Fin (pages a r b)) (g:Fin r) (u:Tile d.val) (i:Fin ((tiles d).cols p g u)) :
    base ((tiles d).colAt p ⟨g,u,i⟩).val d.val=u :=
  ((Fintype.equivFin {j:{x:Slot a // colGroup d p x=g} // base j.val.val d.val=u}).symm i).property

theorem printed (d:Fin a) : Printed (tiles (b:=b) (r:=r) d) (symbols d) := by
  refine ⟨?_,?_⟩
  · intro p g i;apply (row_group d p g i).symm.trans
    generalize (tiles (b:=b) (r:=r) d).rowAt p ⟨g,i⟩=j
    change (turn j (page a r b p).1).1 d=symbols d p (!(digit d.val j.val))
    cases h:digit d.val j.val <;> simp [turn,symbols,h]
  · intro p g u i
    let j := (tiles (b:=b) (r:=r) d).colAt p ⟨g,u,i⟩
    have bit : digit d.val j.val=digit d.val u.val := by
      have hh:=congrArg Fin.val (col_base d p g u i)
      change j.val%2^(d.val+1)=u.val at hh
      simp only [digit,hh,Nat.mod_eq_of_lt u.isLt]
    calc
      g=colGroup d p j := (col_group d p g u i).symm
      _=symbols d p (digit d.val j.val) := by cases hh:digit d.val j.val <;> simp [colGroup,cell,turn,symbols,hh]
      _=_ := congrArg _ bit

variable (l:N.V→Word a r) (c:N.W→Word a r)
variable (lab:∀z:Seat a r b,(l (N.left (e z)),c (N.right (e z)))=cell z)

noncomputable def owners (d:Fin a) : Ownership (pack N e) d.val r where
  tiles:=tiles d
  rg v:=l v d
  cg w:=c w d
  row_in p g i:= (congrArg (fun q:Cell a r=>q.1 d) (lab (page a r b p,(tiles d).rowAt p ⟨g,i⟩))).trans (row_group d p g i)
  col_in p g u i:= (congrArg (fun q:Cell a r=>q.2 d) (lab (page a r b p,(tiles d).colAt p ⟨g,u,i⟩))).trans (col_group d p g u i)

#print axioms assemble_cell
#print axioms pack
#print axioms printed
#print axioms owners

end Paper7.SourceSeats
