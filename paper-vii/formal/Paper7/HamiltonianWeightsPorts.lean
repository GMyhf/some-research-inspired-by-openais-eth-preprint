import Paper7.GlobalParityHamiltonianHard
import Paper7.HamiltonianUniversal

/-! The literal weight of an assignment is read on the outgoing arc of its
unique variable connector. One scalar or one variable suffices at each arc. -/
noncomputable section
namespace Paper7.HamiltonianWeights
open GlobalParityHamiltonianGraph GlobalParityHamiltonianSource GlobalParityHamiltonianHard
open DefinitionalCNF Equiv
open scoped BigOperators Classical
variable {n m h:ℕ}

def owner : Vertex n m h → Option (Fin n)
  | .inl i => if lo:i.val<n then some ⟨i.val,lo⟩ else none
  | .inr _ => none

def polarity (T:Table n m h):Vertex n m h→Bool
  | .inl _ => true
  | .inr (p,_) => !T.sign p

def label {A:Type*} (T:Table n m h) (idle:A) (w:Fin n→Bool→A) (i j:Vertex n m h):A:=
  match owner i with | some v=>w v (polarity T j) | none=>idle

theorem owner_port (v:Fin n):owner (Table.variablePort (m:=m) (h:=h) v)=some v:=by
  simp [owner,Table.variablePort,mark,v.isLt]
theorem port_inj:Function.Injective (Table.variablePort (m:=m) (h:=h) (n:=n)):=by
  intro v u same;have eq:=congrArg owner same;simpa only [owner_port,Option.some.injEq] using eq

theorem owner_some {i:Vertex n m h} {v:Fin n} (eq:owner i=some v):i=Table.variablePort v:=by
  rcases i with j|j
  · simp only [owner] at eq;split at eq
    · cases eq;rfl
    · contradiction
  · contradiction

theorem read (T:Table n m h) (f:Perm (Vertex n m h)) (v:Fin n):
    polarity T (f (Table.variablePort v))=T.assignment f v:=by
  unfold Table.assignment Table.laneChoice
  cases f (Table.variablePort (m:=m) (h:=h) v) with
  | inl _=>rfl
  | inr a=>cases a;rfl

theorem prod_label {R:Type*} [CommMonoid R] (T:Table n m h) (f:Perm (Vertex n m h)) (w:Fin n→Bool→R):
    (∏i,label T 1 w i (f i))=∏v,w v (T.assignment f v):=by
  let S:Finset (Vertex n m h):=Finset.univ.image Table.variablePort
  have less:S⊆Finset.univ:=Finset.subset_univ _
  have eq:(∏i∈S,label T 1 w i (f i))=∏i,label T 1 w i (f i):=by
    apply Finset.prod_subset less
    intro i _ out
    cases own:owner i with
    | none=>simp [label,own]
    | some v=>exact False.elim (out (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,(owner_some own).symm⟩))
  rw [←eq,show S=Finset.univ.image Table.variablePort from rfl,Finset.prod_image (fun _ _ _ _ e=>port_inj e)]
  simp only [label,owner_port,read]

theorem assignment_eq (F:CNF (Fin n)) (x:{x//Holds F x}):
    (table (padded F)).assignment ((parsimonious F x).val)=x.val:=by
  let T:=table (padded F)
  let y:T.Models:=⟨x.val,(satisfied (padded F) x.val).mpr ((keeps F x.val).mpr x.property)⟩
  exact congrArg Subtype.val (T.recover (live F) y)

theorem weighted_tours {R:Type*} [CommSemiring R] (F:CNF (Fin n)) (w:Fin n→Bool→R):
    let T:=table (padded F)
    (∑z:T.Tours,∏i,label T 1 w i (z.val i))=
      ∑x:{x//Holds F x}, ∏v,w v (x.val v):=by
  classical
  let T:=table (padded F)
  apply Eq.symm
  apply Fintype.sum_equiv (parsimonious F)
  intro x;rw [prod_label,assignment_eq]

end Paper7.HamiltonianWeights
#print axioms Paper7.HamiltonianWeights.prod_label
#print axioms Paper7.HamiltonianWeights.weighted_tours
