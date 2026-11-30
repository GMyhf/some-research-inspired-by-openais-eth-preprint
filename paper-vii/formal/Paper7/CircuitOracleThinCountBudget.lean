import Paper7.CircuitOracleThinCountMachine
import Paper7.CircuitOracleThinUpper

/-! Polynomial majorants for all runtime digit indices, their maximum,
and their physical sum. Coefficients are independent of n and j. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open ReductionLanguages

def Bound (s t : ℕ→ℕ) (f : ℕ→ℕ→ℕ) :=
  ∃P,PolyBound P ∧ ∀n j,j≤t n→f n j≤P (s n)

namespace Bound
variable {s t : ℕ→ℕ} {f g : ℕ→ℕ→ℕ}

theorem constant (c : ℕ) : Bound s t (fun _ _=>c) :=
  ⟨_,PolyBound.constant c,fun _ _ _=>le_rfl⟩
theorem scale : Bound s t (fun n _=>s n) := ⟨_,PolyBound.identity,fun _ _ _=>le_rfl⟩
theorem dominated (b : Bound s t g) (le : ∀n j,j≤t n→f n j≤g n j) : Bound s t f := by
  obtain ⟨P,h,q⟩:=b;exact ⟨P,h,fun n j v=>(le n j v).trans (q n j v)⟩
theorem add (b : Bound s t f) (a : Bound s t g) : Bound s t (fun n j=>f n j+g n j) := by
  obtain ⟨P,h,q⟩:=b;obtain ⟨Q,l,r⟩:=a;exact ⟨_,h.add l,fun n j v=>Nat.add_le_add (q n j v) (r n j v)⟩
theorem mul (b : Bound s t f) (a : Bound s t g) : Bound s t (fun n j=>f n j*g n j) := by
  obtain ⟨P,h,q⟩:=b;obtain ⟨Q,l,r⟩:=a;exact ⟨_,h.mul l,fun n j v=>Nat.mul_le_mul (q n j v) (r n j v)⟩
theorem pow (b : Bound s t f) (k : ℕ) : Bound s t (fun n j=>f n j^k) := by
  obtain ⟨P,h,q⟩:=b;exact ⟨_,h.pow k,fun n j v=>Nat.pow_le_pow_left (q n j v) k⟩
theorem comp {p : ℕ→ℕ} (poly : PolyBound p) (b : Bound s t f) : Bound s t (fun n j=>p (f n j)) := by
  obtain ⟨a,k,le⟩:=poly
  apply ((constant a).mul ((b.add (constant 1)).pow k)).dominated
  intro n j _;exact le (f n j)
theorem sup (b : Bound s t f) : Bound s t (fun n _=>(Finset.range (t n+1)).sup (f n)) := by
  obtain ⟨P,h,q⟩:=b
  exact ⟨P,h,fun n _ _=>Finset.sup_le (fun j hj=>q n j (by have:=Finset.mem_range.mp hj;omega))⟩
theorem list_sum (xs : List ℕ) (u : ℕ→ℕ) (N : ℕ) (fits : ∀j∈xs,u j≤N) :
    (xs.map u).sum≤xs.length*N := by
  induction xs with
  | nil=>simp
  | cons j js ih=>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (fits j List.mem_cons_self) (ih fun i hi=>fits i (List.mem_cons_of_mem _ hi))).trans_eq (Nat.add_comm ..)
theorem sum {m : Payload.Program} (b : Bound s (Payload.clock m) f)
    (clk : Bound s (Payload.clock m) (fun n _=>Payload.clock m n)) :
    Bound s (Payload.clock m) (fun n _=>sumFor m n (f n)) := by
  obtain ⟨P,h,q⟩:=b;obtain ⟨Q,l,r⟩:=clk
  refine ⟨_,(l.add (PolyBound.constant 1)).mul h,fun n _ _=>?_⟩
  have L:=list_sum (digits m n) (f n) (P (s n)) ?_
  · rw [show (digits m n).length=Payload.clock m n+1 from List.length_ofFn] at L
    exact L.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (r n 0 (Nat.zero_le _)) 1))
  · intro j hj
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hj
    exact q n _ (Nat.sub_le ..)
end Bound
end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.Bound.sum
