import Paper7.QuantumCircuitOutputs

/-! Height is propagated across the original chronological word
updates, independently of the count of two-wire gates. The complete
ket-bra marginal sums at most 2^n terms and hence retains O(L) bits. -/
noncomputable section
namespace Paper7.QuantumBounds
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumMarginal
open scoped Classical BigOperators
abbrev Vector (n:ℕ):=Basis n→Word
def begin_ (x:Basis n):Vector n:=fun y=>if y=x then one else zero
def single_ (i:Fin n) (g:Single) (v:Vector n) (y:Basis n):Word:=
  add (mul (single g (y i) false) (v (Function.update y i false)))
    (mul (single g (y i) true) (v (Function.update y i true)))
def double_ (i j:Fin n) (g:Double) (v:Vector n) (y:Basis n):Word:=
  QuantumMarginal.sum (fun a:QuantumFrontier.Pair=>mul (pair g (side y i j) a) (v (patch y i j a)))
def action (g:Gate n) (v:Vector n):Vector n:=match g with | .single i g=>single_ i g v | .double i j _ g=>double_ i j g v
def run (gs:List (Gate n)) (v:Vector n):Vector n:=gs.foldl (fun u g=>action g u) v
theorem step_value (g:Gate n) (v:Vector n): (fun y=>value (action g v y))=numeratorGate g (fun y=>value (v y)):=by
  cases g with
  | single i g=>funext y;exact (by simp [action,single_,numeratorGate,oneOp,oneStep])
  | double i j ne g=>funext y;exact (by simp [action,double_,val_sum,numeratorGate,twoOp,twoStep])
theorem true_value (gs:List (Gate n)) (v:Vector n): (fun y=>value (run gs v y))=applyAll numeratorGate gs (fun y=>value (v y)):=by
  induction gs generalizing v with
  | nil=>rfl
  | cons g gs ih=>change (fun y=>value (run gs (action g v) y))=_;rw [ih,step_value];rfl
theorem returned (gs:List (Gate n)) (x y:Basis n):run gs (begin_ x) y=numerator gs x y:=by
  apply value_injective
  have h:=congrFun (true_value gs (begin_ x)) y
  have init:(fun j=>value (begin_ x j))=input x:=by funext j;by_cases e:j=x <;>simp [begin_,input,e]
  rw [init,normalized] at h
  change value (run gs (begin_ x) y)=scale^denom gs*amplitude gs x y at h
  rw [amp] at h;field_simp [scale_ne] at h;exact h
theorem sum_size (xs:List Word):height (sumWord xs)≤(xs.map height).sum:=by
  induction xs with | nil=>rfl | cons x xs ih=>exact (height_add x (sumWord xs)).trans (Nat.add_le_add_left ih _)
theorem universal_bound {I:Type} [Fintype I] (f:I→Word) (b:ℕ) (h:∀i,height (f i)≤b):height (QuantumMarginal.sum f)≤Fintype.card I*b:=by
  apply (sum_size _).trans;rw [List.map_ofFn,List.sum_ofFn]
  exact (Finset.sum_le_sum (fun _ _=>h _)).trans_eq (by simp)
theorem one_step (g:Gate n) (v:Vector n) (b:ℕ) (h:∀y,height (v y)≤b) (y:Basis n):height (action g v y)≤8*b:=by
  cases g with
  | single i g=>
    apply (height_add _ _).trans
    have bounds (q:Bool):height (mul (single g (y i) q) (v (Function.update y i q)))≤b:=
      (height_mul ..).trans ((Nat.mul_le_mul (single_height ..) (h _)).trans_eq (Nat.one_mul _))
    have a:=bounds false;have c:=bounds true;omega
  | double i j ne g=>
    let f:=fun q:QuantumFrontier.Pair=>mul (pair g (side y i j) q) (v (patch y i j q))
    have term_ (q:QuantumFrontier.Pair):height (f q)≤2*b:=
      (height_mul (pair g (side y i j) q) (v (patch y i j q))).trans (Nat.mul_le_mul (pair_height g _ _) (h _))
    exact (universal_bound f (2*b) term_).trans (by
      change 4*(2*b)≤8*b;omega)
theorem running (gs:List (Gate n)) (v:Vector n) (b:ℕ) (h:∀y,height (v y)≤b) (y:Basis n):height (run gs v y)≤8^gs.length*b:=by
  induction gs generalizing b v with
  | nil=>simp [run,h]
  | cons g gs ih=>
    apply (ih (action g v) (8*b) (one_step g v b h)).trans
    simp [pow_succ,Nat.mul_assoc]
theorem amplitude_height (gs:List (Gate n)) (x y:Basis n):height (numerator gs x y)≤2^(3*gs.length):=by
  rw [←returned,show (2:ℕ)^(3*gs.length)=8^gs.length by rw [pow_mul];norm_num];simpa using running gs (begin_ x) 1 (fun y=>by
    by_cases e:y=x <;>simp [begin_,e,height,one,zero]) y
theorem conj_ (v:Word):height (conj v)=height v:=by simp [height,conj];omega
theorem marginal_height (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):height (projected gs x z J)≤2^(n+6*gs.length):=by
  unfold projected
  have term_ (y:Basis n):height (if allowed J z y then outcome gs x y else zero)≤2^(3*gs.length)*2^(3*gs.length):=by
    split
    · unfold outcome;apply (height_mul ..).trans;rw [conj_];exact Nat.mul_le_mul (amplitude_height gs x y) (amplitude_height gs x y)
    · exact Nat.zero_le _
  apply (universal_bound _ _ term_).trans
  have e:n+(3*gs.length+3*gs.length)=n+6*gs.length:=by omega
  change Fintype.card (Fin n→Bool)*_≤_
  simp [←pow_add,e]
#print axioms amplitude_height
#print axioms marginal_height
end Paper7.QuantumBounds
end
