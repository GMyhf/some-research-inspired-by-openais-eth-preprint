import Paper7.AlgebraSeatedNetwork

/-! Full ordered source classes with an arbitrary number of packets per
class. Two adjacent seats are reserved for each independent switch;
the other physical seats are retained as individual unary wires. -/
namespace Paper7.NativeBarrierSeats
open SourceSeats NativeNetwork NativePackets NativeTiles ModeLabels
attribute [local instance] Classical.propDecidable

abbrev Page (a r b:ℕ):=Cell a r×Fin b
abbrev Seat (a r b:ℕ):=Page a r b×Slot a
def cell {a r b:ℕ} (z:Seat a r b):Cell a r:=turn z.2 z.1.1
def chart (a r b:ℕ):Seat a r b≃Cell a r×(Fin b×Slot a) where
  toFun z:=(cell z,z.1.2,z.2)
  invFun z:=((turn z.2.2 z.1,z.2.1),z.2.2)
  left_inv z:=by rcases z with ⟨⟨c,j⟩,s⟩;simp [cell,turn_turn]
  right_inv z:=by rcases z with ⟨c,j,s⟩;simp [cell,turn_turn]

theorem class_size {a r b:ℕ} (c:Cell a r):
    Fintype.card {z:Seat a r b//cell z=c}=b*2^a:=by
  let e:{z:Seat a r b//cell z=c}≃Fin b×Slot a:=
    {toFun:=fun z=>((chart a r b) z.val).2,
     invFun:=fun z=>⟨(chart a r b).symm (c,z),congrArg Prod.fst ((chart a r b).apply_symm_apply (c,z))⟩,
     left_inv:=by intro z;apply Subtype.ext;apply (chart a r b).injective;rw [Equiv.apply_symm_apply];exact Prod.ext z.property.symm rfl,
     right_inv:=fun z=>congrArg Prod.snd ((chart a r b).apply_symm_apply (c,z))}
  rw [Fintype.card_congr e];simp

variable {I:Type} {k r b:ℕ} (γ:Word (k+1) r) (copies:I↪Fin b)
def slot (k:ℕ) (s:Bool):Slot (k+1):=⟨s.toNat,by
  cases s
  · exact Nat.two_pow_pos _
  · exact Nat.one_lt_two_pow (by omega)⟩
def marked (i:I×Bool):Seat (k+1) r b:=(((γ,γ),copies i.1),slot k i.2)
theorem marked_injective:Function.Injective (marked γ copies):=by
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  have ij:i=j:=copies.injective (congrArg (fun z:Seat (k+1) r b=>z.1.2) eq)
  have st:s=t:=by
    have val:=congrArg (fun z:Seat (k+1) r b=>z.2.val) eq
    change s.toNat=t.toNat at val
    cases s <;> cases t <;> simp_all
  cases ij;cases st;rfl

abbrev Free:={z:Seat (k+1) r b//z∉Set.range (marked γ copies)}
abbrev Pins:=I⊕Free γ copies
abbrev Wires:=I⊕Pins γ copies

def split:I⊕I≃I×Bool where
  toFun:=Sum.elim (fun i=>(i,false)) (fun i=>(i,true))
  invFun x:=if x.2 then .inr x.1 else .inl x.1
  left_inv x:=by cases x <;> rfl
  right_inv x:=by rcases x with ⟨i,s⟩;cases s <;> rfl

noncomputable def seating:Wires γ copies≃Seat (k+1) r b:=
  (Equiv.sumAssoc I I (Free γ copies)).symm.trans
    ((Equiv.sumCongr split (Equiv.refl _)).trans
      ((Equiv.sumCongr (Equiv.ofInjective (marked γ copies) (marked_injective γ copies)) (Equiv.refl _)).trans
        (Equiv.sumCompl (·∈Set.range (marked γ copies)))))

theorem data_seat (i:I):seating γ copies (.inl i)=marked γ copies (i,false):=rfl
theorem pin_seat (i:I):seating γ copies (.inr (.inl i))=marked γ copies (i,true):=rfl
theorem free_seat (i:Free γ copies):seating γ copies (.inr (.inr i))=i.val:=rfl
theorem marked_cell (i:I×Bool):cell (marked γ copies i)=(γ,γ):=by
  apply Prod.ext <;> funext d <;> simp [marked,cell,turn]

abbrev pages (a r b:ℕ):=Fintype.card (Page a r b)
noncomputable def page (a r b:ℕ):Fin (pages a r b)≃Page a r b:=(Fintype.equivFin _).symm
noncomputable def seatChart (a r b:ℕ):Row (SourceSeats.full a (pages a r b))≃Seat a r b where
  toFun z:=(page a r b z.1,z.2)
  invFun z:=⟨(page a r b).symm z.1,z.2⟩
  left_inv:=by rintro ⟨p,i⟩;simp
  right_inv:=by rintro ⟨p,i⟩;simp

variable {a:ℕ} {R:Type} [CommRing R] (N:Net R) (e:Seat a r b≃N.E)
noncomputable def pack:Packing N a (pages a r b) where
  P:=SourceSeats.full a (pages a r b)
  M:={mate:=fun _=>Equiv.refl _,identifies:=fun _ _=>rfl}
  rowWire:=(seatChart a r b).trans e
  colWire:=(seatChart a r b).trans e
  aligns _ _:=rfl

noncomputable def symbols (d:Fin a):Symbols (pages a r b) r:=
  fun p v=>if v then ((page a r b p).1.1 d) else ((page a r b p).1.2 d)
noncomputable def rowGroup (d:Fin a) (p:Fin (pages a r b)) (i:Slot a):=(cell (page a r b p,i)).1 d
noncomputable def colGroup (d:Fin a) (p:Fin (pages a r b)) (i:Slot a):=(cell (page a r b p,i)).2 d
noncomputable def tiles (d:Fin a):=ofGroups (SourceSeats.full a (pages a r b))
  (rowGroup (b:=b) (r:=r) d) (colGroup (b:=b) (r:=r) d) d.val
theorem row_group (d:Fin a) (p:Fin (pages a r b)) (g:Fin r) (i:Fin ((tiles d).rows p g)):
    rowGroup d p ((tiles d).rowAt p ⟨g,i⟩)=g:=
  ((Fintype.equivFin {j:Slot a//rowGroup d p j=g}).symm i).property
theorem col_group (d:Fin a) (p:Fin (pages a r b)) (g:Fin r) (u:Tile d.val) (i:Fin ((tiles d).cols p g u)):
    colGroup d p ((tiles d).colAt p ⟨g,u,i⟩)=g:=
  ((Fintype.equivFin {j:{x:Slot a//colGroup d p x=g}//base j.val.val d.val=u}).symm i).val.property
theorem col_base (d:Fin a) (p:Fin (pages a r b)) (g:Fin r) (u:Tile d.val) (i:Fin ((tiles d).cols p g u)):
    base ((tiles d).colAt p ⟨g,u,i⟩).val d.val=u:=
  ((Fintype.equivFin {j:{x:Slot a//colGroup d p x=g}//base j.val.val d.val=u}).symm i).property

theorem printed (d:Fin a):Printed (tiles (b:=b) (r:=r) d) (symbols d):=by
  refine ⟨?_,?_⟩
  · intro p g i;apply (row_group d p g i).symm.trans
    generalize (tiles (b:=b) (r:=r) d).rowAt p ⟨g,i⟩=j
    change (turn j (page a r b p).1).1 d=symbols d p (!(digit d.val j.val))
    cases h:digit d.val j.val <;> simp [turn,symbols,h]
  · intro p g u i
    let j:=(tiles (b:=b) (r:=r) d).colAt p ⟨g,u,i⟩
    have bit:digit d.val j.val=digit d.val u.val:=by
      have hh:=congrArg Fin.val (col_base d p g u i)
      change j.val%2^(d.val+1)=u.val at hh
      simp only [digit,hh,Nat.mod_eq_of_lt u.isLt]
    calc
      g=colGroup d p j:=(col_group d p g u i).symm
      _=symbols d p (digit d.val j.val):=by cases hh:digit d.val j.val <;> simp [colGroup,cell,turn,symbols,hh]
      _=_:=congrArg _ bit

variable (l:N.V→Word a r) (c:N.W→Word a r)
variable (lab:∀z:Seat a r b,(l (N.left (e z)),c (N.right (e z)))=cell z)
noncomputable def owners (d:Fin a):Ownership (pack N e) d.val r where
  tiles:=tiles d
  rg v:=l v d
  cg w:=c w d
  row_in p g i:=(congrArg (fun q:Cell a r=>q.1 d) (lab (page a r b p,(tiles d).rowAt p ⟨g,i⟩))).trans (row_group d p g i)
  col_in p g u i:=(congrArg (fun q:Cell a r=>q.2 d) (lab (page a r b p,(tiles d).colAt p ⟨g,u,i⟩))).trans (col_group d p g u i)

end Paper7.NativeBarrierSeats
#print axioms Paper7.NativeBarrierSeats.class_size
#print axioms Paper7.NativeBarrierSeats.printed
#print axioms Paper7.NativeBarrierSeats.owners
