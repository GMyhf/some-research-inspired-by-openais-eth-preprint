import Paper7.OrdinaryMenuLiteralGraph
import Paper7.NativeGraphChosenLayout
import Paper7.AlgebraRealMenu

/-! The deterministic ordinary graph program selects the two actual
class labels of each subdivided incidence. Its collision estimate gives
the class capacity required by the linear signed-unit construction. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeGraphLabels NativeGraphTrial NativePhysicalSlots NativePhysicalSlots.Packing
open SourceSeats SourceHost SourceFormula SourceFilling NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical CircuitEncoding.Code CNFCloning
open scoped Classical
abbrev rows (p:Formula) (x:Nodes p.F):SourceSeats.Word (ar p) 64:=finalWord (left p) (right p) (.inl (finSumFinEquiv x))
abbrev cols (p:Formula) (i:Position p.F):SourceSeats.Word (ar p) 64:=finalWord (left p) (right p) (.inr ((places p).name.symm i))
def originalLoad (p:Formula):=oldLoad (sideOwner p.F) (rows p) (cols p)
theorem counted (p:Formula)(r c:SourceSeats.Word (ar p) 64):originalLoad p r c=
    NativePhysicalSlots.Packing.load (graphTag (left p) (right p) (ar p)) (r,c):=by
  rw [show NativePhysicalSlots.Packing.load (graphTag (left p) (right p) (ar p)) (r,c)=
    SourceFilling.load ((fun j=>finalWord (left p) (right p) (.inl j))∘left p)
      ((fun j=>finalWord (left p) (right p) (.inr j))∘right p) r c from NativePhysicalSlots.Packing.original_load ..]
  exact Fintype.card_congr ((wire p).symm.subtypeEquiv (fun j=>by simp only [Function.comp_apply,left,right,Equiv.apply_symm_apply,rows,cols]))

theorem collision (p:Formula)(δ:ℕ)(dl:∀j,Fintype.card {i:Fin (M0 p)//left p i=j}≤δ)
    (dr:∀j,Fintype.card {i:Fin (M0 p)//right p i=j}≤δ)(r c:SourceSeats.Word (ar p) 64):
    ((originalLoad p r c:ℚ)-(M0 p:ℚ)/SourceSchedule.classes (lam p))^2≤2*M0 p*δ:=by
  rw [counted];have d:NativePhysicalSlots.Packing.classes (ar p)=SourceSchedule.classes (lam p):=by
    change 64^(ar p)*64^(ar p)=64^(2*ar p);rw [←pow_add];congr 1;omega
  rw [←d];exact original_collision (left p) (right p) δ dl dr (r,c)

def blocks(p:Formula):ℕ:=OrdinaryMenu.batches (lam p) (ar p)
def chunks(p:Formula):ℕ:=OrdinaryMenu.baselineQuarter (ar p) (blocks p)
theorem split_size(p:Formula)(big:SourceSchedule.cutoff δ≤lam p):
    SourceSchedule.height (lam p)=2*SourceSeats.height (ar p) (chunks p):=by
  let a:=ar p;let level_:=lam p
  have h:0<a ∧ 4+15*a≤level_:=by
    change SourceSchedule.cutoff δ≤level_ at big
    dsimp only [SourceSchedule.cutoff] at big;dsimp [a,ar,level_] at *;omega
  have ex:level_-4-13*a=1+((level_-(15*a+4))+(2*a-1)):=by omega
  change 3*2^(level_-4-13*a)*4*2^a=2*((3*2^(level_-(15*a+4))*2^(2*a-1))*4*2^a)
  rw [ex,pow_add,pow_add];ring

theorem capacity(p:Formula)(δ:ℕ)(big:SourceSchedule.cutoff δ≤lam p)
    (dl:∀j,Fintype.card {i:Fin (M0 p)//left p i=j}≤δ)(dr:∀j,Fintype.card {i:Fin (M0 p)//right p i=j}≤δ)
    (r c:SourceSeats.Word (ar p) 64):adjust (originalLoad p r c)≤SourceSeats.height (ar p) (chunks p):=by
  have level_:SourceSchedule.level (s0 p) (M0 p)=lam p:=by unfold SourceSchedule.level M0 lam PermissionUniversalSchedule.depth PermissionUniversalSchedule.input;rw [Nat.mul_comm (length_ p)]
  have high:SourceSchedule.cutoff δ≤SourceSchedule.level (s0 p) (M0 p):=level_ ▸ big
  have density:=SourceSchedule.density high;have sparse:=SourceSchedule.sparse high
  rw [level_] at density sparse
  have one:=SourceLabels.small_class (show 0<SourceSchedule.classes (lam p) by unfold SourceSchedule.classes;positivity)
    (collision p δ dl dr r c) density sparse
  rw [split_size p big] at one
  unfold adjust;split <;>omega
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.collision
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.capacity
