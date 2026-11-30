import Paper7.NormalBarrierEdgeCount
import Paper7.NormalBarrierSwitchFamily
import Mathlib.Algebra.Order.Floor.Ring

/-! The integer edge sum is an actual width-|E| real factorization.
Its least-bit decoder switches at each of the k gaps on the induced
matching, whose attained integer counts are exactly 0 through k. -/

noncomputable section
namespace Paper7.NormalBarrier.Crossing
open scoped BigOperators
open DNNF ReadoutForster ReadoutSwitches QuadraticVerifier
variable {V:Type} [LinearOrder V] [Fintype V] {G:Graph V} {S:Finset V}

def lowBit (v:ℝ) := decide ((⌊v⌋:F)≠0)

theorem low_nat (n:ℕ) : lowBit (n:ℝ)=decide ((n:F)≠0) := by simp [lowBit]

theorem low_flip (n:ℕ) : lowBit (n:ℝ)≠lowBit ((n+1:ℕ):ℝ) := by
  rw [low_nat n,low_nat (n+1),Nat.cast_add,Nat.cast_one]
  have h (x:F) : decide (x≠0)≠decide (x+1≠0) := by decide +revert
  exact h _

def edgeName (G:Graph V) := (Fintype.equivFin ↥(graphEdges G)).symm
theorem integer_scalar_formula (G:Graph V) (S:Finset V) (x:V→Bool) :
    (∑j,(edgeSide S (fun a => x a.val) (edgeName G j).val:ℝ)*edgeSide Sᶜ (fun a => x a.val) (edgeName G j).val)=(hits G x:ℝ) := by
  let f (p:V×V) := edgeSide S (fun a => x a.val) p*edgeSide Sᶜ (fun a => x a.val) p
  have he := Equiv.sum_comp (edgeName G) (fun p:↥(graphEdges G) => f p.val)
  rw [Finset.sum_coe_sort (graphEdges G) f] at he
  have res : (∑j,f (edgeName G j).val)=hits G x := he.trans (factored_hits G S x)
  exact_mod_cast res

def integerRep (G:Graph V) (S:Finset V) : ParityRep G S (Fintype.card ↥(graphEdges G)) where
  rows x j := (edgeSide S x (edgeName G j).val:ℕ)
  columns y j := (edgeSide Sᶜ y (edgeName G j).val:ℕ)
  decode := lowBit
  correct x := by rw [integer_scalar_formula,low_nat,cast_hits]

def steps (a:ℕ) : ℕ→List ℝ
  | 0 => [a]
  | n+1 => (a:ℝ)::steps (a+1) n

theorem mem_steps (a k:ℕ) (x:ℝ) : x∈steps a k↔∃j:ℕ,a≤j ∧ j≤a+k ∧ x=(j:ℝ) := by
  induction k generalizing a with
  | zero =>
    simp only [steps,List.mem_singleton,add_zero]
    constructor
    · intro eq; exact ⟨a,le_rfl,le_rfl,eq⟩
    · rintro ⟨j,h1,h2,eq⟩; rwa [le_antisymm h2 h1] at eq
  | succ n ih =>
    rw [steps,List.mem_cons,ih]
    constructor
    · rintro (eq|⟨j,h1,h2,eq⟩)
      · exact ⟨a,le_rfl,by omega,eq⟩
      · exact ⟨j,by omega,by omega,eq⟩
    · rintro ⟨j,h1,h2,eq⟩
      by_cases ja:j=a
      · left; simpa [ja] using eq
      · exact Or.inr ⟨j,by omega,by omega,eq⟩

theorem steps_sorted (a k:ℕ) : (steps a k).Pairwise (·<·) := by
  induction k generalizing a with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro x hx; obtain ⟨j,le,_,rfl⟩ := (mem_steps _ _ _).mp hx; exact_mod_cast le

theorem steps_switch (a k:ℕ) : switches lowBit (steps a k)=k := by
  induction k generalizing a with
  | zero => rfl
  | succ n ih =>
    have start (a n:ℕ) : ∃t,steps a n=(a:ℝ)::t := by cases n <;> exact ⟨_,rfl⟩
    obtain ⟨t,e⟩ := start (a+1) n
    have h := ih (a+1); rw [e] at h
    rw [steps,e,switches,if_neg (low_flip a),h]; omega

theorem Matching.bits_surjective (M:Matching G S) : Function.Surjective M.values := by
  intro u
  refine ⟨fun j => if u ((Fintype.equivFin M.edges).symm j) then 1 else 0,?_⟩
  funext p; cases h:u p <;> simp [Matching.values,h]

theorem integer_scalar (G:Graph V) (S:Finset V) (x:V→Bool) :
    (∑j,(integerRep G S).rows (fun a => x a.val) j*(integerRep G S).columns (fun a => x a.val) j)=(hits G x:ℝ) := integer_scalar_formula G S x

theorem integer_box (G:Graph V) (S:Finset V) (M:Matching G S) (x y:X (Fintype.card M.edges)) :
    (∑j,(integerRep G S).row M x j*(integerRep G S).col M y j)=(hits G (M.box (M.values x) (M.values y) false):ℝ) := by
  let u := M.box (M.values x) (M.values y) false
  have l : (fun v:S => u v.val)=(fun v:S => sideTable (fun p => left p.val) (M.values x) false v.val) := by
    funext v; simp [u,Matching.box,mix,v.property]
  have b : (fun v:↥(Sᶜ:Finset V) => u v.val)=(fun v:↥(Sᶜ:Finset V) => sideTable (fun p => right p.val) (M.values y) false v.val) := by
    funext v; simp [u,Matching.box,mix,Finset.mem_compl.mp v.property]
  have h := integer_scalar G S u
  rw [l,b] at h; exact h

theorem exact_integer_switches (G:Graph V) (S:Finset V) (M:Matching G S) :
    switches (integerRep G S).decode ((integerRep G S).outputs M)=M.edges.card := by
  let Z := integerRep G S
  have listEq : Z.outputs M=steps 0 M.edges.card := by
    apply List.Sorted.eq_of_mem_iff (Finset.sort_sorted_lt _) (steps_sorted _ _)
    intro a; change a∈(attained (fun x y => ∑j,Z.row M x j*Z.col M y j)).sort (·≤·) ↔ _
    rw [Finset.mem_sort,attained,Finset.mem_image,mem_steps]
    constructor
    · rintro ⟨⟨x,y⟩,_,eq⟩
      let count := hits G (M.box (M.values x) (M.values y) false)
      refine ⟨count,Nat.zero_le _,by simpa [count] using (M.hits_range count).mp ⟨M.values x,M.values y,rfl⟩,?_⟩
      exact eq.symm.trans (integer_box G S M x y)
    · rintro ⟨n,_,le,rfl⟩
      obtain ⟨u,v,hit⟩ := (M.hits_range n).mpr (by simpa using le)
      obtain ⟨x,hx⟩ := M.bits_surjective u
      obtain ⟨y,hy⟩ := M.bits_surjective v
      refine ⟨(x,y),Finset.mem_univ _,?_⟩
      change (∑j,(integerRep G S).row M x j*(integerRep G S).col M y j)=_
      rw [integer_box,hx,hy,hit]
  change switches lowBit (Z.outputs M)=_
  rw [listEq,steps_switch]

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.exact_integer_switches
