import Paper7.NativeBarrierChildMenu

namespace Paper7.NativeBarrierHost
open NativeBarrier NativeBarrierSeats NativeNetwork NativePackets NativeTiles ModeLabels SelectedRows SelectedPacket Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {I R:Type} [CommRing R] {k r b:ℕ}
variable (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin b) (switch:I→Bool)

theorem data_row_word (i:I):rowWord γ copies (.inl i)=γ:=by
  rw [rowWord,data_seat,marked_cell]
theorem pin_row_word (i:I):rowWord γ copies (.inr (.inl i))=γ:=by
  rw [rowWord,pin_seat,marked_cell]
theorem pin_col_word (i:I):colWord γ copies (.inr (.inl i))=γ:=by
  change (NativeBarrierSeats.cell (seating γ copies (.inr (.inl i)))).2=γ
  rw [pin_seat,marked_cell]

theorem other_row (d:Fin (k+1)) (g:Fin r) (other:g≠γ d) (e:Wires γ copies)
    (own:rowWord γ copies e d=g) (bit:Bool):row (R:=R) γ copies switch e bit=1:=by
  cases e with
  | inl i=>rw [data_row_word] at own;exact (other own.symm).elim
  | inr u=>cases u with
    | inl i=>rw [pin_row_word] at own;exact (other own.symm).elim
    | inr u=>rfl

theorem other_column (d:Fin (k+1)) (g:Fin r) (other:g≠γ d) (w:Unit⊕Pins γ copies)
    (own:colWord γ copies w d=g):∃u:Free γ copies,w=.inr (.inr u):=by
  cases w with
  | inl u=>exact (other own.symm).elim
  | inr u=>cases u with
    | inl i=>rw [pin_col_word] at own;exact (other own.symm).elim
    | inr u=>exact ⟨u,rfl⟩

variable [Fintype I] (T:(I→Bool)→R) (d:Fin (k+1))
local notation "F"=>packing γ copies switch T
local notation "O"=>groups γ copies switch T d

theorem other_unary (g:Fin r) (other:g≠γ d) (p:Fin (pages (k+1) r b))
    (i:Fin ((O).tiles.rows p g)) (bit:Bool):
    unaryRow T (row γ copies switch) (pins γ copies switch) F O g p i bit=1:=
  other_row γ copies switch d g other _ ((O).row_in p g i) bit

theorem other_columns_zero (g:Fin r) (other:g≠γ d) (x:ColBits (O).tiles g)
    (nz:retainedCol F O g x≠0):x=(fun _ _ _=>false):=by
  funext p tile j
  let e:=(F).colWire ⟨p,(O).tiles.colAt p ⟨g,tile,j⟩⟩
  have own:colWord γ copies ((Netw γ copies switch T).right e) d=g:=(O).col_in p g tile j
  obtain ⟨u,eq⟩:=other_column γ copies d g other _ own
  have edge:e=.inr (.inr u):=by
    cases he:e with
    | inl i=>rw [he] at eq;change (Sum.inl () : Unit⊕Pins γ copies)=.inr (.inr u) at eq;cases eq
    | inr q=>rw [he] at eq;change (Sum.inr q : Unit⊕Pins γ copies)=.inr (.inr u) at eq;exact congrArg Sum.inr (Sum.inr.inj eq)
  have pin:=retained_pin T (row γ copies switch) (pins γ copies switch) F O g x nz (.inr u) (eq ▸ own)
  have same:=col_physical F O g x p tile j
  change colEmbed F O g x e=x p tile j at same
  rw [edge] at same
  exact same.symm.trans pin

end Paper7.NativeBarrierHost
#print axioms Paper7.NativeBarrierHost.other_columns_zero
