import Paper7.DenseIndexedProducts

noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile ProductContraction FinitePrecision
open scoped BigOperators

def length_ {e q r : ℕ} (S : Side e q r) := ∑v,q^S.arity v
def LX (G : Graph) := length_ G.left+length_ G.right

def eval_ (x : Request) : Paid (Word x.r) :=
  if x.D=0 then ⟨1,1⟩ else
    let G:=x.direct
    let l:=sideCache G.left
    let h:=sideCache G.right
    let a:=denominator_ G.left (fun v=>(l.val v).1)
    let b:=denominator_ G.right (fun v=>(h.val v).1)
    let n:=numerator_ G (fun j=>(l.val (G.left.owner j)).2 (G.left.port j).2)
                         (fun j=>(h.val (G.right.owner j)).2 (G.right.port j).2)
    let i:=inv_ (a.val*b.val) (Newton.rounds x.r)
    ⟨n.val*i.val,2*LX G+l.ops+h.ops+a.ops+b.ops+n.ops+i.ops+2⟩

theorem invert_one (k : ℕ) : Newton.iter 1 k=1 := by induction k with
  | zero=>rfl
  | succ k ih=>simp [Newton.iter,ih]

theorem evaluation (x : Request) : (eval_ x).val=(x.directValue : Word x.r) := by
  unfold eval_
  split
  next empty=>
    have hz : x.graph.left.vertices+x.graph.right.vertices=0:=empty
    have le : x.direct.left.vertices=0:=Nat.eq_zero_of_add_eq_zero_right hz
    have re : x.direct.right.vertices=0:=Nat.eq_zero_of_add_eq_zero_left hz
    have he : x.direct.edges=0:=by
      by_contra h
      have j:=x.direct.left.port ⟨0,Nat.pos_of_ne_zero h⟩
      have v:=j.1.isLt;omega
    letI : IsEmpty (Fin x.direct.left.vertices) := by rw [le];infer_instance
    letI : IsEmpty (Fin x.direct.right.vertices) := by rw [re];infer_instance
    letI : IsEmpty (Fin x.direct.edges) := by rw [he];infer_instance
    simp only [Request.directValue,Graph.U,Graph.V,denominator,sideDen,numerator,Finset.univ_eq_empty,
      Finset.prod_empty,one_mul,invert_one,Int.cast_one]
  next nonempty=>
    change (numerator_ x.direct (portWord _) (portWord _)).val*
      (inv_ ((denominator_ x.direct.left (tau _)).val*(denominator_ x.direct.right (tau _)).val) _).val=_
    rw [num_val,denom_val,denom_val,←Int.cast_mul,inv_val,←Int.cast_mul]
    rfl

def answer (x : Request) := NativeBinary.encode (x.B+x.r) (appendZeros x.B x.r (eval_ x).val)
theorem original (x : Request) (h : x.Promise) :
    answer x=NativeBinary.encode x.graph.width (x.Z : Word x.graph.width) := by
  unfold answer;rw [evaluation];exact x.direct_correct h

theorem cache_price {e q r : ℕ} (S : Side e q r) (Δ : ℕ) (qpos : 0<q)
    (degree : ∀v,0<S.arity v ∧ S.arity v≤Δ) :
    (sideCache S).ops≤10*Δ*length_ S := by
  change (∑v,((cached S v).ops+1))≤_
  rw [length_,Finset.mul_sum]
  apply Finset.sum_le_sum;intro v _
  rw [cache_cost]
  let d:=S.arity v
  let m:=q^d
  have pm : 0<m:=Nat.pow_pos qpos
  have dq : q≤m:=by simpa only [pow_one] using Nat.pow_le_pow_right qpos (degree v).1
  have posd : 1≤d:=(degree v).1
  have envelope : q+m*4+1≤6*m:=by omega
  have grow := Nat.mul_le_mul (degree v).2 envelope
  have small := Nat.mul_le_mul_right m (posd.trans (degree v).2)
  change 1+m*2+d*(q+m*4+1)+1≤10*Δ*m
  nlinarith

theorem denom_price {e q r : ℕ} (S : Side e q r) (Δ : ℕ) (degree : ∀v,S.arity v≤Δ) :
    (denominator_ S (tau S)).ops≤1+S.vertices*(Δ+2) := by
  rw [denominator_,prod_cost,←List.ofFn_eq_map,Fin.sum_ofFn]
  simp only [power_cost]
  exact Nat.add_le_add_left ((Finset.sum_le_sum (g:=fun _=>Δ+2) (fun v _=>by dsimp only;have h:=degree v;omega)).trans_eq (by simp)) 1

theorem num_price (G : Graph) : (numerator_ G (portWord G.left) (portWord G.right)).ops≤1+6*(G.colors*G.edges) := by
  rw [numerator_,prod_cost,← List.ofFn_eq_map,Fin.sum_ofFn]
  simp only [dot_cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have extra:=Nat.mul_le_mul_left G.edges (show 1+G.colors*4+1≤6*G.colors by have:=G.positive;omega)
  nlinarith

end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.original
#print axioms Paper7.DenseIndexed.cache_price
