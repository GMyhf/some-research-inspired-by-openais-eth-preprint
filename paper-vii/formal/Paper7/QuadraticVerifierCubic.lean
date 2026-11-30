import Paper7.QuadraticVerifierGateRows
import Paper7.NormalBarrierDegree

/-! One true cubic polynomial from one shared verifier. Its printed
monomials, all witnesses including masks, and the subtraction/shift
count recovery are part of the statement. -/
namespace Paper7.QuadraticVerifier.GateRows
open SharedCircuit TruthComposition Finset
open scoped BigOperators Classical
variable {A I:Type}

abbrev Var (C:Circuit I) := (I⊕Fin C.length)⊕Fin (C.length+1)
abbrev Inputs (C:Circuit I) := (I→Bool)×(Fin C.length→Bool)×X (C.length+1)

def attach {m:ℕ} (i:Fin m) (q:Raw A) : Raw (A⊕Fin m) :=
  q.map fun t=>(t.1,(Sum.inr i)::(t.2.map Sum.inl))

def cubic (C:Circuit I) : Raw (Var C) := (List.ofFn fun i=>attach i (equations C i)).flatten

def address (C:Circuit I) (u:Inputs C) : Var C→F := Sum.elim (values u.1 u.2.1) u.2.2

theorem eval_attach {m:ℕ} (q:Raw A) (i:Fin m) (x:A→F) (w:X m) :
    eval (attach i q) (Sum.elim x w)=w i*eval q x := by
  induction q with
  | nil=>simp [eval,attach]
  | cons t q ih=>
    rcases t with ⟨c,l⟩
    simp only [attach,eval,List.map_cons,List.sum_cons,List.prod_cons,Sum.elim_inr,List.map_map] at *
    simp only [Function.comp_def,Sum.elim_inl] at *
    rw [ih,mul_add];ring

theorem eval_flatten (Q:List (Raw A)) (x:A→F) :
    eval Q.flatten x=(Q.map (fun q=>eval q x)).sum := by
  induction Q with
  | nil=>simp [eval]
  | cons q Q ih=>simp only [List.flatten_cons,eval,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at *;rw [ih]

theorem cubic_eval (C:Circuit I) (x:I→Bool) (v:Fin C.length→Bool) (w:X (C.length+1)) :
    eval (cubic C) (address C (x,v,w))=dot (fun i=>eval (equations C i) (values x v)) w := by
  rw [cubic,eval_flatten,List.map_ofFn,List.sum_ofFn]
  simp only [address,Function.comp_apply,eval_attach,dot]
  apply sum_congr rfl;intro i _;exact mul_comm .. 

theorem equation_bounds (C:Circuit I) (i:Fin (C.length+1)) :
    (equations C i).length≤5 ∧ within 2 (equations C i) := by
  refine Fin.cases ?_ (row_bounds C.body) i
  simp [equations,within]

theorem cubic_shape (C:Circuit I) : (cubic C).length≤5*C.length+2 ∧ within 3 (cubic C) := by
  constructor
  · simp only [cubic,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,attach,List.length_map]
    rw [Fin.sum_univ_succ]
    change 2+(∑i:Fin C.length,(rows C.body i).length)≤_
    have h:=sum_le_sum (s:=univ) (fun i _=>(row_bounds C.body i).1)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h;omega
  · intro t ht
    obtain ⟨q,inRows,mem⟩:=List.mem_flatten.mp ht
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp inRows
    obtain ⟨m,hm,rfl⟩:=List.mem_map.mp mem
    have len: m.2.length≤2:=(equation_bounds C i).2 _ hm
    simpa using Nat.succ_le_succ len

variable [Fintype I]

noncomputable def ones (C:Circuit I) := univ.filter (fun u:Inputs C=>eval (cubic C) (address C u)≠0)
noncomputable def accepts (C:Circuit I) := univ.filter fun x:I→Bool=>C.eval x=true

theorem phase_count {B:Type} [Fintype B] (f:B→F) :
    (∑b,phase (f b))=(Fintype.card B:ℤ)-2*((univ.filter fun b=>f b≠0).card:ℤ) := by
  rw [Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
  rw [show (Fintype.card B:ℤ)=∑_b:B,(1:ℤ) by simp,←Finset.sum_sub_distrib]
  apply sum_congr rfl; intro b _
  by_cases h:f b=0 <;> simp [phase,h]

omit [Fintype I] in
theorem zero_fibers (C:Circuit I) (x:I→Bool) :
    (∑v:Fin C.length→Bool,∑w:X (C.length+1),phase (eval (cubic C) (address C (x,v,w))))=
      if C.eval x then (2:ℤ)^(C.length+1) else 0 := by
  simp only [cubic_eval,orthogonal,equations_zero]
  by_cases h:C.eval x=true <;> simp [h]

theorem metric (C:Circuit I) :
    (2:ℤ)^(C.length+1)*((accepts C).card:ℤ)=2^(Fintype.card I+C.length+(C.length+1))-2*((ones C).card:ℤ) := by
  have sum:=phase_count (fun u:Inputs C=>eval (cubic C) (address C u))
  rw [Fintype.sum_prod_type] at sum
  simp_rw [Fintype.sum_prod_type,zero_fibers] at sum
  change (∑x,if C.eval x then (2:ℤ)^(C.length+1) else 0)=_ -2*((ones C).card:ℤ) at sum
  have ac:(∑x,if C.eval x then (2:ℤ)^(C.length+1) else 0)=(2:ℤ)^(C.length+1)*((accepts C).card:ℤ) := by
    rw [accepts,Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
    apply sum_congr rfl;intro x _;cases C.eval x <;> simp
  rw [ac] at sum
  convert sum using 2
  simp only [Inputs,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,show Fintype.card F=2 from ZMod.card 2,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

end Paper7.QuadraticVerifier.GateRows
#print axioms Paper7.QuadraticVerifier.GateRows.cubic_shape
#print axioms Paper7.QuadraticVerifier.GateRows.metric
