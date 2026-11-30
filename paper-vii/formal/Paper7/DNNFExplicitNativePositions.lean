import Paper7.DNNFExplicitNativeAllocation
import Paper7.AlgebraPermissionExposedSourceOrdinal

/-! Identify each original wire with its literal and chronological
position in the declared clause file, including both slots of each
retained repeated edge. The occurrence number is the actual file rank. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
variable (N:ℕ) [NeZero N] (z:Variable N→Bool)
def singles:=List.ofFn (fun i:Variable N=>[(i,z i)])
def doubles:=List.ofFn (fun e:Arc N=>[(endpoint N e false,true),(endpoint N e true,true)])
abbrev fileRows:=ordinaryRows N z
omit [NeZero N] in
theorem singles_length:(singles N z).length=N*N:=List.length_ofFn
theorem doubles_length:(doubles N).length=(Printed.entries N).length:=List.length_ofFn
theorem rows_length:(fileRows N z).length=N*N+(Printed.entries N).length:=by
  change ((singles N z)++doubles N).length=_
  rw [List.length_append,singles_length,doubles_length]
def unitIndex (i:Variable N):Fin (fileRows N z).length:=⟨i.val,by rw [rows_length];omega⟩
def edgeIndex (e:Arc N):Fin (fileRows N z).length:=⟨N*N+e.val,by rw [rows_length];omega⟩
theorem single_row (i:Variable N):(fileRows N z)[unitIndex N z i]=[(i,z i)]:=by
  change (singles N z++doubles N)[i.val]'(unitIndex N z i).isLt=_
  rw [List.getElem_append_left (by rw [singles_length];exact i.isLt)]
  simp [singles]
theorem double_row (e:Arc N):(fileRows N z)[edgeIndex N z e]=[(endpoint N e false,true),(endpoint N e true,true)]:=by
  change (singles N z++doubles N)[N*N+e.val]'(edgeIndex N z e).isLt=_
  rw [List.getElem_append_right (by rw [singles_length];omega)]
  simp [singles_length,doubles]
def unitPosition (i:Variable N):Position (fileRows N z):=
  ⟨unitIndex N z i,⟨0,by rw [single_row];simp⟩⟩
def edgePosition (e:Arc N) (b:Bool):Position (fileRows N z):=
  ⟨edgeIndex N z e,⟨b.toNat,by rw [double_row];cases b <;>simp⟩⟩
def position:Wire N→Position (fileRows N z):=Sum.elim (unitPosition N z) (fun p=>edgePosition N z p.1 p.2)
theorem at_variable (w:Wire N):CNFCloning.owner (fileRows N z) (position N z w)=variableAt N w:=by
  cases w with
  | inl i=>
    change ((fileRows N z)[unitIndex N z i][0]'_).1=i
    simp only [single_row,List.getElem_cons_zero]
  | inr e=>
    obtain ⟨e,b⟩:=e
    change ((fileRows N z)[edgeIndex N z e][b.toNat]'_).1=endpoint N e b
    simp only [double_row];cases b <;>rfl
omit [NeZero N] in
theorem lengths_single:(singles N z).map List.length=List.replicate (N*N) 1:=by
  rw [singles,List.ofFn_eq_map,List.map_map]
  exact List.map_const' (l:=List.finRange (N*N)) (b:=1) |>.trans (by rw [List.length_finRange])
theorem lengths_double:(doubles N).map List.length=List.replicate (Printed.entries N).length 2:=by
  rw [doubles,List.ofFn_eq_map,List.map_map]
  exact List.map_const' (l:=List.finRange (Printed.entries N).length) (b:=2) |>.trans (by rw [List.length_finRange])
theorem file_wires:total (fileRows N z)=wires N:=by
  change ((singles N z++doubles N).map List.length).sum=_
  rw [List.map_append,lengths_single,lengths_double,List.sum_append,List.sum_replicate_nat,List.sum_replicate_nat,Nat.mul_one];rfl
theorem prior_pin (i:Variable N):total ((fileRows N z).take i.val)=i.val:=by
  change (((singles N z++doubles N).take i.val).map List.length).sum=_
  rw [List.take_append_of_le_length (by rw [singles_length];exact i.isLt.le),List.map_take,lengths_single]
  simp
theorem prior_edge (e:Arc N):total ((fileRows N z).take (N*N+e.val))=N*N+e.val*2:=by
  change (((singles N z++doubles N).take (N*N+e.val)).map List.length).sum=_
  rw [List.take_append,List.take_of_length_le (by rw [singles_length];omega),singles_length,Nat.add_sub_cancel_left,
    List.map_append,List.map_take,lengths_single,lengths_double,List.sum_append,List.sum_replicate_nat,Nat.mul_one]
  simp
theorem chronological (w:Wire N):(numbering (fileRows N z) (position N z w)).val=(wireId N w).val:=by
  rw [PermissionExposedSourceOrdinal.position]
  rcases w with i|⟨e,b⟩
  · change total ((fileRows N z).take i.val)+0=i.val
    rw [prior_pin,Nat.add_zero]
  · change total ((fileRows N z).take (N*N+e.val))+b.toNat=N*N+((finTwoEquiv.symm b).val+2*e.val)
    rw [prior_edge];cases b <;>simp [finTwoEquiv] <;>omega

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.chronological
