import Paper7.QuantumCompressedPaths

/-! Each port vector has exactly two input and two output coordinates.
A fixed port assignment evaluates an integer-ring product; summing all
such assignments gives the original amplitude's numerator. -/
noncomputable section
namespace Paper7.QuantumCircuit
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier
open scoped BigOperators
def stages:List (Gate n)→ℕ
  | []=>0 | .single _ _::gs=>stages gs | .double .. ::gs=>stages gs+1
theorem stages_eq (gs:List (Gate n)):stages gs=doubles gs:=by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>cases g <;>simp [stages,doubles,count2] at ih ⊢ <;>omega
abbrev Token:=Pair×Pair
def Ports:ℕ→Type | 0=>PUnit | m+1=>Token×Ports m
instance finitePorts (m:ℕ):Fintype (Ports m):=Nat.rec (motive:=fun m=>Fintype (Ports m)) (inferInstanceAs (Fintype PUnit))
  (fun k ih=>@instFintypeProd Token (Ports k) inferInstance ih) m
def productWord (xs:List Word):Word:=xs.foldr mul one
def sumWord (xs:List Word):Word:=xs.foldr add zero
theorem word_prod (xs:List Word):value (productWord xs)=(xs.map value).prod:=by induction xs <;>simp_all [productWord]
theorem word_sum (xs:List Word):value (sumWord xs)=(xs.map value).sum:=by induction xs <;>simp_all [sumWord]
def final (F:Front n) (y:Basis n):Word:=productWord (List.ofFn (fun i=>F.mat i (y i) (F.bit i)))
theorem final_ (F:Front n) (y:Basis n):value (final F y)=state F y:=by rw [final,word_prod,List.map_ofFn,List.prod_ofFn];rfl
def local_ (F:Front n) (i j:Fin n) (g:Double) (a o:Pair):Word:=
  mul (mul (F.mat i a.1 (F.bit i)) (F.mat j a.2 (F.bit j))) (pair g o a)
theorem local_value (F:Front n) (i j:Fin n) (g:Double) (a o:Pair):value (local_ F i j g a o)=branch F i j g a o:=by
  simp [local_,branch,bilocal]
def fixed:(gs:List (Gate n))→Front n→Basis n→Ports (stages gs)→Word
  | [],F,y,_=>final F y
  | .single i g::gs,F,y,p=>fixed gs (push F i g) y p
  | .double i j _ g::gs,F,y,(t,p)=>mul (local_ F i j g t.1 t.2) (fixed gs (idle F i j t.2) y p)
theorem contraction (gs:List (Gate n)) (F:Front n) (y:Basis n):
    (∑p:Ports (stages gs),value (fixed gs F y p))=paths gs F y:=by
  induction gs generalizing F with
  | nil=>change (∑_:PUnit,value (final F y))=state F y;simp [final_]
  | cons g gs ih=>
    cases g with
    | single i g=>exact ih (push F i g)
    | double i j ne g=>
      change (∑p:Token×Ports (stages gs),value (mul (local_ F i j g p.1.1 p.1.2) (fixed gs (idle F i j p.1.2) y p.2)))=_
      rw [Fintype.sum_prod_type];simp_rw [value_mul,←Finset.mul_sum,ih,local_value]
      rw [Fintype.sum_prod_type];rfl
theorem amplitude_ (gs:List (Gate n)) (x y:Basis n):amplitude gs x y=
    (∑p:Ports (stages gs),value (fixed gs (initial x) y p))/scale^(denom gs):=by rw [contraction,original]
#print axioms amplitude_
end Paper7.QuantumCircuit
end
