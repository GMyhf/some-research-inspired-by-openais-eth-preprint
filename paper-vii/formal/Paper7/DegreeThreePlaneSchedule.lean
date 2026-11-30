import Paper7.DegreeThreePlaneGrowing
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! Incremental routing. A new occurrence passes the already installed
occurrences whose destination is later, in descending destination order.
The named graph is constructed from those actual earlier wire endings.
Every resulting spanning tour solves all the original XOR constraints. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Schedule
open scoped Classical
variable {L I:Type}
def crossings (rank:I→ℕ) (i:I) (old:List I):List (Fin old.length):=
  ((List.finRange old.length).filter (fun j=>decide (rank i<rank old[j]))).mergeSort
    (fun a b=>decide (rank old[b]≤rank old[a]))
theorem occurs (rank:I→ℕ) (i:I) (old:List I) (j:Fin old.length):
    j∈crossings rank i old ↔ rank i<rank old[j]:=by
  simp [crossings,List.mem_finRange]
theorem unique_ (rank:I→ℕ) (i:I) (old:List I):(crossings rank i old).Nodup:=by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact (List.nodup_finRange _).filter _
theorem descending (rank:I→ℕ) (i:I) (old:List I):
    (crossings rank i old).Pairwise (fun a b=>rank old[b]≤rank old[a]):=by
  unfold crossings
  let x:=fun j:Fin old.length=>rank old[j]
  let prior:=fun (a b:Fin old.length)=>decide (x b≤x a)
  have trans_:∀a b c,prior a b=true→prior b c=true→prior a c=true:=by
    intro a b c e f;exact decide_eq_true (le_trans (of_decide_eq_true f) (of_decide_eq_true e))
  have total_:∀a b,(prior a b || prior b a)=true:=by
    intro a b;rcases le_total (x a) (x b) with h|h <;>simp [prior,h]
  exact (List.sorted_mergeSort trans_ total_ _).imp (fun h=>of_decide_eq_true h)
theorem cap (rank:I→ℕ) (i:I) (old:List I):(crossings rank i old).length≤old.length:=by
  unfold crossings;rw [List.length_mergeSort]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

def build (W:Wired L) (rank:Wired.Pair L→ℕ):(ps:List (Wired.Pair L))→Growing.State W ps
  | []=>Growing.empty W
  | p::ps=>Growing.add (build W rank ps) p (crossings rank p ps)
def inversionCount (rank:I→ℕ):List I→ℕ
  | []=>0
  | i::old=>(crossings rank i old).length+inversionCount rank old
theorem vertices (W:Wired L) (rank:Wired.Pair L→ℕ) (ps:List (Wired.Pair L)):
    Fintype.card (build W rank ps).net.V=Fintype.card W.V+40*inversionCount rank ps+8*ps.length:=by
  induction ps with
  | nil=>simp [build,Growing.empty,inversionCount]
  | cons p ps ih=>
    change Fintype.card (Growing.add _ _ _).net.V=_
    rw [Growing.added_size,ih];simp only [inversionCount,List.length_cons];omega
theorem quadratic (rank:I→ℕ) (ps:List I):2*inversionCount rank ps+ps.length≤ps.length^2:=by
  induction ps with
  | nil=>simp [inversionCount]
  | cons i ps ih=>
    have bound:=cap rank i ps
    simp only [inversionCount,List.length_cons]
    nlinarith only [ih,bound]
end Paper7.DegreeThreeHamiltonian.PlaneCross.Schedule
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Schedule.vertices
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Schedule.quadratic
