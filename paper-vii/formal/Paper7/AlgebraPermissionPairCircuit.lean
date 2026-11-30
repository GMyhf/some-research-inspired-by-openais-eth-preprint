import Paper7.AlgebraPermissionChartCircuit
import Paper7.AlgebraNativePortGrid

/-! The ordinary suffix for the binary pair table. Each factor is an
actual small arithmetic circuit, and the complete integer output fits in
one more bit than the number of pairs. -/
namespace Paper7.PermissionPairCircuit
open Finset TreeDescent NativeComplexity PermissionChartCircuit NativePortGrid
variable {m:ℕ}
abbrev Inputs (m:ℕ):=Fin m⊕Fin m

def bitValue (x y:Fin m→Bool):Inputs m→ℤ:=Sum.elim (fun i=>(x i).toNat) (fun i=>(y i).toNat)
def value (decision x y:Bool):ℕ:=if decision then (x || y).toNat else x.toNat+y.toNat

def factor (decision:Bool) (i:Fin m):Code (Inputs m):=
  let x:=read (Sum.inl i);let y:=read (Sum.inr i)
  let sum:=join .add x y
  if decision then join .add sum (join .mul (lit (-1)) (join .mul x y)) else sum

theorem factor_run (d:Bool) (x y:Fin m→Bool) (i:Fin m):
    (factor d i).run (bitValue x y) ()=value d (x i) (y i):=by
  cases d <;> cases hx:x i <;> cases hy:y i <;> simp [factor,bitValue,value,hx,hy,Op.eval]

theorem factor_cost (d:Bool) (i:Fin m):(factor d i).gates≤4:=by
  cases d <;> simp [factor]

def product (decision:Bool):List (Fin m)→Code (Inputs m)
  | []=>lit 1
  | i::l=>join .mul (factor decision i) (product decision l)

theorem product_run (d:Bool) (x y:Fin m→Bool) (l:List (Fin m)):
    (product d l).run (bitValue x y) ()=((l.map (fun i=>value d (x i) (y i))).prod:ℕ):=by
  induction l with
  | nil=>simp [product]
  | cons i l ih=>simp [product,Op.eval,factor_run,ih]

theorem product_cost (d:Bool) (l:List (Fin m)):(product d l).gates≤5*l.length:=by
  induction l with
  | nil=>simp [product]
  | cons i l ih=>simp only [product,join_cost,List.length_cons];have:=factor_cost d i;omega

def all (m:ℕ) (d:Bool):Code (Inputs m):=product d (List.finRange m)

theorem all_cost (m:ℕ) (d:Bool):(all m d).gates≤5*m:=by simpa [all] using product_cost d (List.finRange m)

theorem all_run (d:Bool) (x y:Fin m→Bool):
    (all m d).run (bitValue x y) ()=(∏i,value d (x i) (y i):ℕ):=by
  rw [all,product_run,←List.ofFn_eq_map,List.prod_ofFn]

theorem fits (d:Bool) (x y:Fin m→Bool):(∏i,value d (x i) (y i))<2^(m+1):=by
  have h: ∏i,value d (x i) (y i)≤∏_:Fin m,(2:ℕ):=by
    apply prod_le_prod';intro i _;cases d <;> cases h:x i <;> cases h':y i <;> decide
  simpa only [prod_const,card_univ,Fintype.card_fin] using lt_of_le_of_lt h (by simp [pow_succ])

theorem decide_value (x y:Fin m→Bool):
    (decide (0<∏i,value false (x i) (y i))).toNat=∏i,value true (x i) (y i):=by
  by_cases h:∀i,value false (x i) (y i)≠0
  · have pos:0<∏i,value false (x i) (y i):=Finset.prod_pos (fun i _=>Nat.pos_of_ne_zero (h i))
    have one (i:Fin m):value true (x i) (y i)=1:=by
      have hh:=h i;cases hx:x i <;> cases hy:y i <;> simp_all [value]
    simp [pos,one]
  · push_neg at h;obtain ⟨i,hi⟩:=h
    have zero:value true (x i) (y i)=0:=by cases hx:x i <;> cases hy:y i <;> simp_all [value]
    have h0:(∏j,value false (x j) (y j))=0:=Finset.prod_eq_zero (mem_univ i) hi
    have h1:(∏j,value true (x j) (y j))=0:=Finset.prod_eq_zero (mem_univ i) zero
    simp [h0,h1]

theorem sample (d:Bool) (x y:Fin m→Bool):
    PermissionFourDeterminant.sample d (∏i,localNumber (x i) (y i))=∏i,value d (x i) (!(y i)):=by
  cases d
  · rfl
  · exact decide_value x (fun i=>!(y i))

#print axioms all_run
#print axioms all_cost
#print axioms fits
#print axioms sample
end Paper7.PermissionPairCircuit
