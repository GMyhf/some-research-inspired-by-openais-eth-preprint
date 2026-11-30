import Paper7.BackdoorCountNormalize
import Paper7.QuadraticVerifierSelectedDegrees

/-! Multilinear propagation at a real gate. Union of supports collapses
repeated variables. Toggling cancels repeated terms before the degree
test is applied. -/

namespace Paper7.CircuitBlocks.Certificate
open QuadraticVerifier BackdoorCount SelectedDegrees
open scoped BigOperators
abbrev Terms (d : ℕ) := List (Support d)

def collect : Terms d→Terms d
  | [] => []
  | u::us => toggle u (collect us)

theorem collect_eval (p : Terms d) (y : X d) : sparseEval (collect p) y=sparseEval p y := by
  induction p with
  | nil => rfl
  | cons u us ih => rw [collect,toggle_eval,ih]; rfl

theorem collect_nodup (p : Terms d) : (collect p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons u us ih => exact toggle_nodup _ _ ih

theorem collect_subset (p : Terms d) (u : Support d) (h : u∈collect p) : u∈p := by
  induction p with
  | nil => contradiction
  | cons v vs ih =>
    by_cases inside : v∈collect vs
    · rw [collect,toggle,if_pos inside] at h
      exact List.mem_cons_of_mem _ (ih (List.mem_of_mem_erase h))
    · rw [collect,toggle,if_neg inside] at h
      exact List.mem_cons.mpr ((List.mem_cons.mp h).imp id ih)

def prod (p q : Terms d) := p.flatMap (fun u => q.map (fun v => u∪v))

theorem union_val (u v : Support d) (y : X d) :
    (∏i∈u∪v,y i)=(∏i∈u,y i)*(∏i∈v,y i) := by
  simp only [product_indicator,Finset.union_subset_iff]
  by_cases a : u⊆ones y <;> by_cases b : v⊆ones y <;> simp [a,b]

theorem product_eval (p q : Terms d) (y : X d) : sparseEval (prod p q) y=sparseEval p y*sparseEval q y := by
  have one (u : Support d) (v : Terms d) :
      sparseEval (v.map (fun s => u∪s)) y=(∏i∈u,y i)*sparseEval v y := by
    induction v with
    | nil => simp [sparseEval]
    | cons a as ih =>
      change (∏i∈u∪a,y i)+sparseEval _ y=(_:_)*((∏i∈a,y i)+sparseEval as y)
      rw [union_val,ih,mul_add]
  induction p with
  | nil => simp [prod,sparseEval]
  | cons u us ih =>
    change sparseEval ((q.map (fun v => u∪v))++prod us q) y=((∏i∈u,y i)+sparseEval us y)*sparseEval q y
    have plus (a b : Terms d) : sparseEval (a++b) y=sparseEval a y+sparseEval b y := by simp [sparseEval]
    rw [plus,one,ih,add_mul]

def scaled (a : F) (p : Terms d) := if a=0 then [] else p

theorem scaled_eval (a : F) (p : Terms d) (y : X d) : sparseEval (scaled a p) y=a*sparseEval p y := by
  have which (j : F) : j=0 ∨ j=1 := by decide +revert
  rcases which a with rfl|rfl <;> simp [scaled,sparseEval]

def products (op : Bool→Bool→Bool) (p q : Terms d) : Terms d :=
  scaled (base op) [∅]++scaled (left op) p++scaled (right op) q++scaled (cross op) (prod p q)

def gate (op : Bool→Bool→Bool) (p q : Terms d) := collect (products op p q)

theorem gate_eval (op : Bool→Bool→Bool) (p q : Terms d) (y : X d) (a b : Bool)
    (ha : sparseEval p y=GateRows.bit a) (hb : sparseEval q y=GateRows.bit b) :
    sparseEval (gate op p q) y=GateRows.bit (op a b) := by
  have plus (u v : Terms d) : sparseEval (u++v) y=sparseEval u y+sparseEval v y := by simp [sparseEval]
  simp only [gate,collect_eval,products,plus,scaled_eval,product_eval,ha,hb,table_eval]
  simp [sparseEval,mul_assoc]

def Small (p : Terms d) (k : ℕ) := ∀u∈p,u.card≤k

def check (p : Terms d) := p.all (fun u => decide (u.card≤2))

theorem checked (p : Terms d) : check p=true ↔ Small p 2 := by simp [check,Small]

def read (p : Terms d) := leafRow ∅ ∅ p

theorem read_eval (p : Terms d) (ok : check p=true) (y : X d) : (read p).eval y=sparseEval p y := by
  apply leafRow_eval
  · simpa [Small] using (checked p).mp ok
  · simp

theorem raw_length (op : Bool→Bool→Bool) (p q : Terms d) :
    (products op p q).length≤1+p.length+q.length+p.length*q.length := by
  have bound (a : F) (t : Terms d) : (scaled a t).length≤t.length := by unfold scaled; split <;> simp
  have exactProd : (prod p q).length=p.length*q.length := by
    induction p with
    | nil => simp [prod]
    | cons u us ih =>
      change ((q.map (fun v => u∪v))++prod us q).length=(us.length+1)*q.length
      rw [List.length_append,List.length_map,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have w := bound (base op) [∅]
  have x := bound (left op) p
  have y := bound (right op) q
  have z := bound (cross op) (prod p q)
  simp only [List.length_cons,List.length_nil] at w
  simp only [products,List.length_append]
  omega

end Paper7.CircuitBlocks.Certificate
#print axioms Paper7.CircuitBlocks.Certificate.gate_eval
#print axioms Paper7.CircuitBlocks.Certificate.raw_length
