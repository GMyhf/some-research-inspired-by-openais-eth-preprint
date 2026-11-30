import Paper7.DegreeThreeBaseWired
import Paper7.DegreeThreeExactChoices
import Mathlib.Data.List.OfFn

/-! All original variable occurrences impose literal XOR constraints.
Their complete simultaneous solution set is exactly the source model
set, with no multiplicity for clause choices. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactTable
open Equiv
open scoped Classical
variable {n m:ℕ}

def pair_ (T:ExactTable n m) (c:Fin m) (j:Fin 3):Wired.Pair (Base.Label n m):=
  ⟨(.inl (T.owner c j),.inr (c,j)),by intro h;cases h⟩
def pairs (T:ExactTable n m):List (Wired.Pair (Base.Label n m)):=
  List.ofFn (fun k:Fin (m*3)=>T.pair_ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

theorem pair_member (T:ExactTable n m) (c:Fin m) (j:Fin 3):T.pair_ c j∈T.pairs:=by
  apply List.mem_ofFn.mpr
  exact ⟨finProdFinEquiv (c,j),by simp⟩

theorem pair_semantics (T:ExactTable n m) (x:Fin n→Bool) (choice:Fin m→Fin 3)
    (c:Fin m) (j:Fin 3):
    (Base.wired n m).Constraint (T.pair_ c j) (Base.generate x choice) ↔
      (x (T.owner c j)=true ↔ choice c=j):=by
  change ((Base.generate x choice).Uses (Base.variableSignal (T.owner c j)) ∧
      ¬(Base.generate x choice).Uses (Base.clauseSignal c j)) ∨
    ((Base.generate x choice).Uses (Base.clauseSignal c j) ∧
      ¬(Base.generate x choice).Uses (Base.variableSignal (T.owner c j))) ↔ _
  rw [Base.variable_signal,Base.clause_signal]
  by_cases a:x (T.owner c j)=true <;>by_cases b:choice c=j <;>simp [a,b]

theorem accepts_iff (T:ExactTable n m) (x:Fin n→Bool) (choice:Fin m→Fin 3):
    (Base.wired n m).Accepts T.pairs (Base.generate x choice) ↔ T.Compatible x choice:=by
  constructor
  · intro h c j
    exact (T.pair_semantics x choice c j).mp (h _ (T.pair_member c j))
  · intro h p hp
    obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hp
    exact (T.pair_semantics x choice _ _).mpr (h _ _)

def constraintsEquiv (T:ExactTable n m):T.Choices≃(Base.wired n m).Solutions T.pairs:=
  Equiv.subtypeEquiv Base.tourEquiv (fun z=>(T.accepts_iff z.1 z.2).symm)

theorem pair_coverage (T:ExactTable n m) (live:T.Live) (l:Base.Label n m):
    ∃p∈T.pairs,l=p.val.1 ∨ l=p.val.2:=by
  rcases l with v|⟨c,j⟩
  · obtain ⟨c,j,h⟩:=live v
    exact ⟨T.pair_ c j,T.pair_member c j,.inl (congrArg Sum.inl h.symm)⟩
  · exact ⟨T.pair_ c j,T.pair_member c j,.inr rfl⟩

def hamiltonian (T:ExactTable n m):Wired (Base.Label n m):=(Base.wired n m).compile T.pairs
def modelTourEquiv (T:ExactTable n m):T.Models≃T.hamiltonian.G.Tour:=
  T.choicesEquiv.trans (T.constraintsEquiv.trans ((Base.wired n m).compileEquiv T.pairs))

theorem hamiltonian_simple (T:ExactTable n m) (live:T.Live):
    Function.Injective (fun e=>(T.hamiltonian.G.src e,T.hamiltonian.G.dst e)):=
  (Base.wired n m).compiled_simple T.pairs Base.duplicates (T.pair_coverage live)

theorem hamiltonian_vertices (T:ExactTable n m):Fintype.card T.hamiltonian.V=2*n+36*m+3:=by
  rw [hamiltonian,Wired.vertices]
  have base:Fintype.card (Base.wired n m).V=n*2+(m*12+3):=by
    change Fintype.card (Base.Vertex n m)= _
    simp
  rw [base]
  have count:T.pairs.length=m*3:=by simp [pairs]
  rw [count]
  omega

theorem exact_count (T:ExactTable n m):Nat.card T.Models=Nat.card T.hamiltonian.G.Tour:=
  Nat.card_congr T.modelTourEquiv

end Paper7.DegreeThreeHamiltonian.ExactTable
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.modelTourEquiv
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.hamiltonian_simple
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.hamiltonian_vertices
