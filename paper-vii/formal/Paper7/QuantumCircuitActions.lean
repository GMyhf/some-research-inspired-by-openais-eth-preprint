import Paper7.QuantumDoubleFrontier

/-! Both chronological evaluators use the input order and the declared
wire endpoints. Normalization is accumulated over all H and CH gates,
with no constraint on their number relative to two-wire gates. -/
noncomputable section
namespace Paper7.QuantumCircuit
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier
open scoped BigOperators
inductive Gate (n:ℕ) where
  | single (i:Fin n) (g:Single)
  | double (i j:Fin n) (distinct:i≠j) (g:Double)
def oneOp (i:Fin n) (A:Matrix2 ℂ):State n→ₗ[ℂ]State n where
  toFun:=oneStep i A
  map_add' x y:=by funext z;simp only [oneStep,Pi.add_apply];ring
  map_smul' r x:=by funext z;simp only [oneStep,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring
def twoOp (i j:Fin n) (A:Pair→Pair→ℂ):State n→ₗ[ℂ]State n where
  toFun:=twoStep i j A
  map_add' x y:=by funext z;simp only [twoStep,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r x:=by funext z;simp only [twoStep,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum];apply Finset.sum_congr rfl;intro a _;ring
def number : Gate n→ℕ | .single _ g=>k1 g | .double _ _ _ g=>k2 g
def count2 : Gate n→ℕ | .single ..=>0 | .double ..=>1
def exactGate : Gate n→(State n→ₗ[ℂ]State n)
  | .single i g=>oneOp i (oneGate g)
  | .double i j _ g=>twoOp i j (twoGate g)
def numeratorGate : Gate n→(State n→ₗ[ℂ]State n)
  | .single i g=>oneOp i (fun b a=>value (single g b a))
  | .double i j _ g=>twoOp i j (fun o a=>value (pair g o a))
def applyAll (op:Gate n→(State n→ₗ[ℂ]State n)):List (Gate n)→(State n→ₗ[ℂ]State n)
  | []=>LinearMap.id
  | g::gs=>(applyAll op gs).comp (op g)
def denom (gs:List (Gate n)):=((gs.map number).sum)
def doubles (gs:List (Gate n)):=((gs.map count2).sum)
theorem normalized1 (g:Gate n) (ψ:State n):numeratorGate g ψ=scale^(number g) • exactGate g ψ:=by
  funext y
  cases g with
  | single i g=>
    change value (single g (y i) false)*_+value (single g (y i) true)*_=scale^(k1 g)*(_+_)
    have a: value (single g (y i) false)=oneGate g (y i) false*scale^(k1 g):=(div_eq_iff (pow_ne_zero _ scale_ne)).mp (single_value ..)
    have b: value (single g (y i) true)=oneGate g (y i) true*scale^(k1 g):=(div_eq_iff (pow_ne_zero _ scale_ne)).mp (single_value ..)
    rw [a,b];ring
  | double i j _ g=>
    change (∑a:Pair,value (pair g (side y i j) a)*ψ (patch y i j a))=scale^(k2 g)*(∑a:Pair,twoGate g (side y i j) a*ψ (patch y i j a))
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _
    rw [(div_eq_iff (pow_ne_zero _ scale_ne)).mp (pair_value g (side y i j) a)];ring
theorem normalized (gs:List (Gate n)) (ψ:State n):applyAll numeratorGate gs ψ=scale^(denom gs) • applyAll exactGate gs ψ:=by
  induction gs generalizing ψ with
  | nil=>simp [applyAll,denom]
  | cons g gs ih=>
    change applyAll numeratorGate gs (numeratorGate g ψ)=scale^(number g+denom gs) • applyAll exactGate gs (exactGate g ψ)
    rw [normalized1,map_smul,ih,smul_smul,pow_add]
#print axioms normalized
end Paper7.QuantumCircuit
end
