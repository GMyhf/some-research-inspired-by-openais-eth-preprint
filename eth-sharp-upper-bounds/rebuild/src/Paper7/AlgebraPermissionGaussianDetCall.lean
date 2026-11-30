import Paper7.AlgebraPermissionGaussianDeterminant
import Paper7.WordMultiTapeFamilyWindow

/-! Embed the entire signed determinant routine beside existing data.
The current matrix already occupies the beginning of the designated
window. All earlier registers survive, including prior cofactors. -/
namespace Paper7.PermissionGaussianDetCall
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianMinors PermissionGaussianRectangle PermissionGaussianTables PermissionGaussianCapacity

def code_ (N b base:ℕ):List Row:=(PermissionGaussianMachine.code_ N b).map (relocate (base+·))
def emit (N b base:Term u):Family u:=Family.Window.place PermissionGaussianMachine.family ![N,b] base

theorem printed (N b base:Term u) (v:Fin u→ℕ):(emit N b base).rows v=code_ (N.eval v) (b.eval v) (base.eval v):=by
  rw [emit,Family.Window.source_rows,PermissionGaussianMachine.printed];rfl

theorem view_ {m l:ℤ→Bool} (h:Corresponds (base+·) m l) (a w:ℕ):view m (base+a) w=view l a w:=by
  simp only [view_ofFn];congr 1;funext i
  simpa only [Nat.add_assoc] using h (a+i.val)

theorem run_ (N b base:ℕ) (m:ℤ→Bool) (Z:ZSquare N) (height:Height Z b)
    (table_:Holds (precision N b+1) base m Z):
    let w:=precision N b+1;let R:=rows 0 m (code_ N b base)
    (∀j:ℕ,j<base → R j=m j) ∧ view R (base+PermissionGaussianMachine.output N b) w=encode w (Z.det:Word w):=by
  let w:=precision N b+1;let addr_ (i:ℕ):=base+i;let l:=Flat.logical addr_ m
  have link:Corresponds (base+·) m l:=by intro j;simp [l,Flat.logical,addr_]
  have old:Holds w 0 l Z:=by
    intro i j
    have at_:=view_ link (w*(i.val*N+j.val)) w
    simpa only [addr,Nat.zero_add] using at_.symm.trans (table_ i j)
  have corr:=Flat.relocated (base+·) (PermissionGaussianMachine.code_ N b) m l link
    (fun _ _ _ eq=>Nat.add_left_cancel eq)
  refine ⟨?_,(view_ corr (PermissionGaussianMachine.output N b) w).trans (PermissionGaussianMachine.stored N b Z height l old)⟩
  apply Flat.unchanged
  intro r hr;obtain ⟨a,_,rfl⟩:=List.mem_map.mp hr;exact Nat.le_add_right ..

#print axioms printed
#print axioms run_
end Paper7.PermissionGaussianDetCall
