import Paper7.GlobalParityTowerStructure

/-! One complete basis-product plane is obtained from the previous plane.
The high-high low block multiplies by the trace-one pivot through an
ordinary binary dot product; no structure coefficient is provided free. -/
noncomputable section
namespace Paper7.GlobalParityTowerStructure
open GlobalParityTowerWords GlobalParityBinaryTower GlobalParityBinaryQuadratic
open scoped Classical BigOperators
def raw (i:ℕ) (a b:Fin (width i)):=product i (delta a) (delta b)
theorem raw_ (i:ℕ) (a b k:Fin (width i)):raw i a b k=triple (tower i) a b k:=by
  unfold raw triple
  rw [←vector (tower i) a,←vector (tower i) b,correct]
theorem zeroL (i:ℕ) (x:Word i):product i 0 x=0:=by
  let T:=tower i;let a:=T.coords.symm x
  rw [←show T.coords 0=(0:Word i) from map_zero _,←show T.coords a=x from T.coords.apply_symm_apply x,correct,zero_mul,map_zero]
theorem zeroR (i:ℕ) (x:Word i):product i x 0=0:=by
  let T:=tower i;let a:=T.coords.symm x
  rw [←show T.coords 0=(0:Word i) from map_zero _,←show T.coords a=x from T.coords.apply_symm_apply x,correct,mul_zero,map_zero]
theorem dl (i:ℕ) (a:Fin (width i)):delta (Fin.castAdd (width i) a)=join (delta a) 0:=by
  funext j;refine Fin.addCases (fun k=>?_) (fun k=>?_) j
  · rw [show join (delta a) (0:Word i) (Fin.castAdd _ k)=delta a k from Fin.append_left ..];simp [delta]
  · rw [show join (delta a) (0:Word i) (Fin.natAdd _ k)=0 from Fin.append_right ..];unfold delta;rw [if_neg (fun h=>by have e:=congrArg Fin.val h;change a.val=width i+k.val at e;have z:=a.isLt;omega)]
theorem dh (i:ℕ) (a:Fin (width i)):delta (Fin.natAdd (width i) a)=join 0 (delta a):=by
  funext j;refine Fin.addCases (fun k=>?_) (fun k=>?_) j
  · rw [show join (0:Word i) (delta a) (Fin.castAdd _ k)=0 from Fin.append_left ..];unfold delta;rw [if_neg (fun h=>by have e:=congrArg Fin.val h;change width i+a.val=k.val at e;have z:=k.isLt;omega)]
  · rw [show join (0:Word i) (delta a) (Fin.natAdd _ k)=delta a k from Fin.append_right ..];simp [delta]
theorem addL (x:Word i):add 0 x=x:=by funext j;exact zero_add _
theorem addR (x:Word i):add x 0=x:=by funext j;exact add_zero _
theorem ll (i:ℕ) (a b:Fin (width i)):
    raw (i+1) (Fin.castAdd _ a) (Fin.castAdd _ b)=join (raw i a b) 0:=by
  simp only [raw,dl,GlobalParityTowerWords.product,(halves ..).1,(halves ..).2,zeroL,zeroR,addR]
theorem lh (i:ℕ) (a b:Fin (width i)):
    raw (i+1) (Fin.castAdd _ a) (Fin.natAdd _ b)=join 0 (raw i a b):=by
  simp only [raw,dl,dh,GlobalParityTowerWords.product,(halves ..).1,(halves ..).2,zeroL,zeroR,addR]
theorem hl (i:ℕ) (a b:Fin (width i)):
    raw (i+1) (Fin.natAdd _ a) (Fin.castAdd _ b)=join 0 (raw i a b):=by
  simp only [raw,dl,dh,GlobalParityTowerWords.product,(halves ..).1,(halves ..).2,zeroL,zeroR,addL,addR]
theorem hh (i:ℕ) (a b:Fin (width i)):
    raw (i+1) (Fin.natAdd _ a) (Fin.natAdd _ b)=join (product i (pivot i) (raw i a b)) (raw i a b):=by
  simp only [raw,dh,GlobalParityTowerWords.product,(halves ..).1,(halves ..).2,zeroL,zeroR,addL]
theorem pivot_row (i:ℕ) (a b k:Fin (width i)):
    product i (pivot i) (raw i a b) k=∑j,raw i a b j*raw i (last i) j k:=by
  let T:=tower i;let v:=elem T a*elem T b
  have A:pivot i=T.coords (elem T (last i)):=by rw [pivot_element,pivot_correct]
  have B:raw i a b=T.coords v:=funext (raw_ i a b)
  rw [A,B,correct,right_]
  apply Finset.sum_congr rfl;intro j _;rw [raw_]
#print axioms hh
#print axioms pivot_row
end Paper7.GlobalParityTowerStructure
end
