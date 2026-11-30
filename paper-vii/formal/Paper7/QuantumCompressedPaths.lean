import Paper7.QuantumCircuitActions

/-! After every two-wire gate, branch on its four original port bits.
All intervening single-wire gates update a two-by-two integer matrix.
The contraction sums over the same fixed port choices as the circuit. -/
noncomputable section
namespace Paper7.QuantumCircuit
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier
open scoped BigOperators
def paths : List (Gate n)→Front n→State n
  | [],F=>state F
  | .single i g::gs,F=>paths gs (push F i g)
  | .double i j _ g::gs,F=>fun y=>∑a:Pair,∑o:Pair,branch F i j g a o*paths gs (idle F i j o) y
theorem agrees (gs:List (Gate n)) (F:Front n):paths gs F=applyAll numeratorGate gs (state F):=by
  induction gs generalizing F with
  | nil=>rfl
  | cons g gs ih=>
    cases g with
    | single i g=>
      change paths gs (push F i g)=applyAll numeratorGate gs (oneStep i (fun b a=>value (single g b a)) (state F))
      rw [ih,one_step]
    | double i j ne g=>
      let A:=applyAll numeratorGate gs
      have split_:twoStep i j (fun o a=>value (pair g o a)) (state F)=
          ∑a:Pair,∑o:Pair,branch F i j g a o • state (idle F i j o):=by
        funext y;simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul];exact (two_step F i j ne g y).symm
      funext y;change (∑a:Pair,∑o:Pair,branch F i j g a o*paths gs (idle F i j o) y)=A (twoStep i j (fun o a=>value (pair g o a)) (state F)) y
      rw [split_,map_sum];simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul];simp only [ih,A]
def input (x:Basis n):State n:=fun y=>if y=x then 1 else 0
def amplitude (gs:List (Gate n)) (x y:Basis n):ℂ:=applyAll exactGate gs (input x) y
theorem original (gs:List (Gate n)) (x y:Basis n):amplitude gs x y=paths gs (initial x) y/scale^(denom gs):=by
  have inp:state (initial x)=input x:=funext (start x)
  rw [agrees,inp,normalized];change _=(scale^(denom gs)*amplitude gs x y)/scale^(denom gs)
  field_simp [scale_ne]
def singles (gs:List (Fin n×Single)) (F:Front n):Front n:=gs.foldl (fun state_ p=>push state_ p.1 p.2) F
theorem no_double (gs:List (Fin n×Single)) (x y:Basis n):
    amplitude (gs.map (fun p=>Gate.single p.1 p.2)) x y=
      (∏i,term (singles gs (initial x)) y i)/scale^(denom (gs.map (fun p=>Gate.single p.1 p.2))):=by
  have h (F:Front n):paths (gs.map (fun p=>Gate.single p.1 p.2)) F=state (singles gs F):=by
    induction gs generalizing F with | nil=>rfl | cons p gs ih=>exact ih (push F p.1 p.2)
  rw [original,h];rfl
#print axioms original
#print axioms no_double
end Paper7.QuantumCircuit
end
