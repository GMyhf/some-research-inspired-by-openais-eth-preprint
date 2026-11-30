import Paper7.NormalBarrierQuadraticBox
import Paper7.WordSimulation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The ordinary edge-parity host has exactly two fan-in-two gates
per edge and one initial constant. Before its last parity readout the
real scalar equal to the integer edge count has one side-separated
product per undirected edge on every cut. -/

namespace Paper7.NormalBarrier.Crossing
open scoped BigOperators
open DNNF WordSimulation
variable {V:Type} [LinearOrder V] [Fintype V] {G:Graph V} {S:Finset V}

def digit (b:Bool) : ℕ := if b then 1 else 0
def hits (G:Graph V) (x:V→Bool) := ∑p∈graphEdges G,digit (x p.1)*digit (x p.2)

theorem cast_digit (b:Bool) : (digit b:ZMod 2)=bit b := by cases b <;> rfl

theorem cast_hits (G:Graph V) (x:V→Bool) : (hits G x:ZMod 2)=quadratic G x := by
  simp [hits,quadratic,cast_digit]

def xorEdges : List (V×V)→Block V Unit
  | [] => .constant false
  | p::ps => Block.combine Bool.xor (.binary (·&&·) p.1 p.2) (xorEdges ps)

omit [LinearOrder V] [Fintype V] in
theorem xor_cost (ps:List (V×V)) : (xorEdges ps).gates=2*ps.length+1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [xorEdges,Block.gates_combine,Block.gates,ih,List.length_cons]; omega

omit [LinearOrder V] [Fintype V] in
theorem xor_value (ps:List (V×V)) (x:V→Bool) :
    bit ((xorEdges ps).run x ())=(ps.map (fun p => bit (x p.1)*bit (x p.2))).sum := by
  have bx (a b:Bool) : bit (a.xor b)=bit a+bit b := by decide +revert
  have ba (a b:Bool) : bit (a&&b)=bit a*bit b := by decide +revert
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [xorEdges,Block.run,ba,bx,ih]

noncomputable def parityCircuit (G:Graph V) := xorEdges (graphEdges G).toList

theorem parity_circuit (G:Graph V) : (parityCircuit G).gates=2*(graphEdges G).card+1 ∧
    ∀x,bit ((parityCircuit G).run x ())=quadratic G x := by
  refine ⟨by simp [parityCircuit,xor_cost],?_⟩
  intro x; rw [parityCircuit,xor_value,Finset.sum_map_toList,quadratic]

def ownerDigit (S:Finset V) (x:S→Bool) (v:V) : ℕ := if h:v∈S then digit (x ⟨v,h⟩) else 1

theorem owner_product (S:Finset V) (x:V→Bool) (v:V) :
    ownerDigit S (fun a => x a.val) v*ownerDigit Sᶜ (fun a => x a.val) v=digit (x v) := by
  by_cases h:v∈S <;> simp [ownerDigit,h]

def edgeSide (S:Finset V) (x:S→Bool) (p:V×V) := ownerDigit S x p.1*ownerDigit S x p.2

theorem factored_hits (G:Graph V) (S:Finset V) (x:V→Bool) :
    (∑p∈graphEdges G,edgeSide S (fun a => x a.val) p*edgeSide Sᶜ (fun a => x a.val) p)=hits G x := by
  apply Finset.sum_congr rfl; intro p _
  dsimp only [edgeSide]
  rw [←owner_product S x p.1,←owner_product S x p.2]; ring

theorem Matching.hits_box (M:Matching G S) (x y:M.edges→Bool) :
    hits G (M.box x y false)=∑i,digit (x i)*digit (y i) := by
  classical
  let f (p:V×V) := digit (M.box x y false p.1)*digit (M.box x y false p.2)
  let T := Finset.univ.image (fun p:M.edges => sortedEdge p.val)
  have sub : T⊆graphEdges G := by
    intro p hp; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp; exact M.sorted_in i
  have vanish (p:V×V) (hp:p∈graphEdges G) (omitted:p∉T) : f p=0 := by
    by_cases l:M.box x y false p.1=true <;> by_cases r:M.box x y false p.2=true
    · obtain ⟨i,eq⟩ := M.active_edge x y p hp l r
      exact (omitted (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)).elim
    all_goals simp [f,digit,l,r]
  change (∑p∈graphEdges G,f p)=_
  rw [←Finset.sum_subset sub vanish,Finset.sum_image (fun a _ c _ h => M.sorted_injective h)]
  apply Finset.sum_congr rfl; intro i _
  rcases le_total i.val.1 i.val.2 with le|le
  · simp [f,sortedEdge,min_eq_left le,max_eq_right le,M.box_left,M.box_right]
  · simp [f,sortedEdge,min_eq_right le,max_eq_left le,M.box_left,M.box_right,mul_comm]

theorem Matching.hits_range (M:Matching G S) (n:ℕ) :
    (∃x y:M.edges→Bool,hits G (M.box x y false)=n) ↔ n≤M.edges.card := by
  classical
  constructor
  · rintro ⟨x,y,rfl⟩
    rw [M.hits_box]
    calc
      _ ≤ ∑_i:M.edges,1 := Finset.sum_le_sum fun i _ => by cases x i <;> cases y i <;> decide
      _ = _ := by simp
  · intro le
    obtain ⟨T,_,ct⟩ := Finset.exists_subset_card_eq (s := (Finset.univ:Finset M.edges)) (n := n) (by simpa using le)
    refine ⟨fun i => decide (i∈T),fun _ => true,?_⟩
    rw [M.hits_box]
    have all : M.edges.attach∩T=T := Finset.inter_eq_right.mpr (fun _ _ => Finset.mem_attach _ _)
    simpa [digit,all] using ct

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.parity_circuit
#print axioms Paper7.NormalBarrier.Crossing.Matching.hits_range
