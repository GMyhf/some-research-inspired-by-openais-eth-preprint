import Paper7.OrdinaryMenuBoundarySchedule
import Paper7.OrdinaryMenuFillRaw

/-! Read the original positive boundary schedule and its whole
class-occupancy table from the literal CNF. The numeric graph supplied
to the chooser has exactly the named half-wire and vertex endpoints. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal
open SourceSeats SourceFormula SourceHost LiteralFiles OrdinaryMenuCore.Padded OrdinaryMenuThreshold.CountSchedule
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open DefinitionalCNF CNFCloning OrdinaryPermissions NativeGraphLabels
open scoped Classical
attribute [local irreducible] Prints Computes

theorem node_name (p : Formula) (v : Nodes p.F) :
    (NamedD.nodes p.F (Order.fin p.n)).name.symm v=finSumFinEquiv v := by
  cases v <;>rfl
theorem left_name (p : Formula) : NamedD.left p.F (Order.fin p.n) (places p)=LiteralFiles.left p := by
  funext j
  exact node_name p (sideOwner p.F (wire p j))
theorem right_name (p : Formula) : NamedD.right p.F (places p)=LiteralFiles.right p := rfl
theorem row_names (p : Formula) : NamedD.oldLabel p.F (Order.fin p.n) (places p) (ar p)=LiteralFiles.rows p := by
  funext v
  simp only [NamedD.oldLabel,LiteralFiles.rows,left_name,right_name,node_name]
  rfl
theorem col_names (p : Formula) : NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) (ar p)=LiteralFiles.cols p := by
  funext v
  simp only [NamedD.subdivisionLabel,LiteralFiles.cols,left_name,right_name]
theorem level_eq (p : Formula) : level p.F=lam p := by
  have edges : length_ p=Fintype.card (Position p.F) := (places p).length_eq
  simp only [level,SourceSchedule.level,LiteralFiles.lam,PermissionUniversalSchedule.depth,
    PermissionUniversalSchedule.input,size,s0,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,edges]
  rw [Nat.mul_comm (Fintype.card (Position p.F)) 2]
  rfl

theorem scarcity (p : Formula) (D : ℕ) (wide : 3≤D) (degree_ : ∀x,occurrences p.F x≤D)
    (big : SourceSchedule.cutoff D≤lam p) :
    ∀x y,16*originalLoad p x y<SourceSchedule.height (lam p) := by
  have h := Boundary.Schedule.scarcity p.F (Order.fin p.n) (places p) D wide degree_ p.three
    (big.trans_eq (level_eq p).symm)
  unfold dim at h
  rw [level_eq p] at h
  intro x y
  have v := h x y
  change 16*oldLoad (sideOwner p.F) (NamedD.oldLabel p.F (Order.fin p.n) (places p) (ar p))
    (NamedD.subdivisionLabel p.F (Order.fin p.n) (places p) (ar p)) x y < SourceSchedule.height (lam p) at v
  rw [row_names p,col_names p] at v
  exact v

abbrev copies_ (p : Formula) := SourceSchedule.copies (lam p)
abbrev height_ (p : Formula) := SourceSchedule.height (lam p)
def data_ (p : Formula) : FillFiles.Data := ⟨ar p,64,originalLoad p,height_ p⟩

theorem copy_file : Num source copies_ := by
  let e := fun p:Formula=>lam p-4-13*ar p
  have ex : Num source e :=
    Capped.totalize (minus (minus clock_.computes (const source 4)) (mul (const source 13) dim_.computes))
  exact Capped.totalize (mul (const source 3) (pow_ e ex (fun p=>(Nat.sub_le ..).trans (Nat.sub_le ..))).computes)
theorem height_file : Num source height_ :=
  Capped.totalize (mul (mul copy_file.computes (const source 4)) length_file.computes)
theorem data_file : Prints source (fun p=>(data_ p).raw) :=
  (label_file.both height_file).both LiteralFiles.fill_raw.second
theorem new_units : Num source (fun p=>(data_ p).fresh) :=
  data_file.then_ (FillFiles.Data.raw_size.reindex data_)
theorem wire_count : Num source (fun p=>M0 p+(data_ p).fresh*2) :=
  Capped.totalize (plus wires_.computes (mul new_units.computes (const source 2)))

end Paper7.OrdinaryMenuPublic.Boundary.Literal
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.scarcity
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.data_file
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.wire_count
