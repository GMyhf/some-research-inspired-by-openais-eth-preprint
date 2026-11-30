import Paper7.DegreeThreePlaneMeshSource
import Paper7.DegreeThreePlaneOrder

/-! The complete switching strip of an arbitrary exact-one instance.
Its width is determined by the actual inversion count. Each column
contains its actual forty-vertex switch in the two adjacent rows, with
all other four-wire bundles continuing in disjoint straight channels. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Board
open PlaneCross
open scoped Classical

def stillRows:(q:ℕ)→Box 900 (400*q)
  | 0=>Box.empty 900 0
  | q+1=>by simpa only [Nat.mul_succ] using (stillRows q).stack Rails.box
inductive Column (q:ℕ)
  | straight:Column q
  | swap (bottom:ℕ) (inside:bottom+2≤q):Column q

def Column.place {q:ℕ}:Column q→Box 900 (400*q)
  | .straight=>stillRows q
  | .swap lo h=>by
    let hi:=q-(lo+2)
    have eq:400*lo+800+400*hi=400*q:=by dsimp only [hi];omega
    rw [←eq];exact ((stillRows lo).stack Swap.box).stack (stillRows hi)

def laid {q:ℕ}:(cs:List (Column q))→Box (900*(cs.length+1)) (400*q)
  | []=>Column.place .straight
  | c::cs=>by
    have eq:900+900*(cs.length+1)=900*((c::cs).length+1):=by rw [List.length_cons];omega
    rw [←eq];exact (Column.place c).side (laid cs)

def phase {I:Type} {q:ℕ} (rank:I→ℕ) (p:I) (old:List I) (room:old.length<q):List (Column q):=
  List.ofFn (fun j:Fin (Schedule.crossings rank p old).length=>Column.swap (q-1-old.length+j.val) (by
    have cap:=Schedule.cap rank p old;have small:=j.isLt;omega))
theorem phase_size {I:Type} {q:ℕ} (rank:I→ℕ) (p:I) (old:List I) (room:old.length<q):
    (phase rank p old room).length=(Schedule.crossings rank p old).length:=List.length_ofFn

def columns {I:Type} (q:ℕ) (rank:I→ℕ):(xs:List I)→xs.length≤q→List (Column q)
  | [],_=>[]
  | p::old,h=>columns q rank old (by simp only [List.length_cons] at h;omega)++
      phase rank p old (by simp only [List.length_cons] at h;omega)
theorem count {I:Type} {q:ℕ} (rank:I→ℕ) (xs:List I) (room:xs.length≤q):
    (columns q rank xs room).length=Schedule.inversionCount rank xs:=by
  induction xs with
  | nil=>rfl
  | cons p old ih=>rw [columns,List.length_append,phase_size,ih,Schedule.inversionCount,Nat.add_comm]

def source {n m:ℕ} (T:ExactTable n m):List (Column (3*m)):=
  columns _ Occurrence.target (Occurrence.route T) (Occurrence.length_ T).le
def original {n m:ℕ} (T:ExactTable n m):Box (900*(Schedule.inversionCount Occurrence.target (Occurrence.route T)+1)) (400*(3*m)):=by
  have eq:(source T).length=Schedule.inversionCount Occurrence.target (Occurrence.route T):=count _ _ _
  rw [←eq];exact laid (source T)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Board
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Board.original
