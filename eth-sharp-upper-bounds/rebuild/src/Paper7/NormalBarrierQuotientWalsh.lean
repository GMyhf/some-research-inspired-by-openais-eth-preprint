import Paper7.NormalBarrierWalshInversion
import Paper7.QuadraticVerifierCount

/-! A shared binary table and the integer fast Walsh transform. Each
recursive subtransform is computed once; the two output halves use one
addition and one subtraction for every pair of incoming entries. -/

namespace Paper7.NormalBarrier.QuotientRecovery.FastWalsh
open QuadraticVerifier TraceSlices
open scoped BigOperators

inductive Table (α : Type) : ℕ → Type
  | leaf (value : α) : Table α 0
  | node {n : ℕ} (first second : Table α n) : Table α (n+1)

def get : Table α n → X n → α
  | .leaf a,_ => a
  | .node a b,x => if x 0=0 then get a (x ∘ Fin.succ) else get b (x ∘ Fin.succ)

def tabulate : (n : ℕ) → (X n → α) → Table α n × ℕ
  | 0,f => (.leaf (f 0),1)
  | n+1,f =>
    let a := tabulate n (fun x => f (Fin.cons 0 x))
    let b := tabulate n (fun x => f (Fin.cons 1 x))
    (.node a.1 b.1,a.2+b.2)

theorem reads (n : ℕ) (f : X n → α) :
    (∀x,get (tabulate n f).1 x=f x) ∧ (tabulate n f).2=2^n := by
  induction n with
  | zero => exact ⟨fun x => congrArg f (Subsingleton.elim _ x),rfl⟩
  | succ n ih =>
    obtain ⟨lo,lc⟩ := ih (fun x => f (Fin.cons 0 x))
    obtain ⟨hi,hc⟩ := ih (fun x => f (Fin.cons 1 x))
    refine ⟨?_,by simp only [tabulate,lc,hc,pow_succ]; omega⟩
    intro x
    rcases field_zero_or_one (x 0) with z | o
    · rw [tabulate,get,if_pos z,lo,←z]
      exact congrArg f (Fin.cons_self_tail x)
    · have nz : x 0≠0 := by rw [o]; decide
      rw [tabulate,get,if_neg nz,hi,←o]
      exact congrArg f (Fin.cons_self_tail x)

def butterfly : Table ℤ n → Table ℤ n → Table ℤ n × Table ℤ n × ℕ
  | .leaf a,.leaf b => (.leaf (a+b),.leaf (a-b),2)
  | .node a b,.node c d =>
    let lo := butterfly a c
    let hi := butterfly b d
    (.node lo.1 hi.1,.node lo.2.1 hi.2.1,lo.2.2+hi.2.2)

theorem butterfly_exact (a right : Table ℤ n) :
    (∀x,get (butterfly a right).1 x=get a x+get right x) ∧
    (∀x,get (butterfly a right).2.1 x=get a x-get right x) ∧
    (butterfly a right).2.2=2*2^n := by
  induction a with
  | leaf a => cases right; exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  | @node n a b ai bi =>
    cases right with
    | node c d =>
      obtain ⟨alo,ahi,ac⟩ := ai c
      obtain ⟨blo,bhi,bc⟩ := bi d
      refine ⟨fun x => ?_,fun x => ?_,?_⟩
      · by_cases h : x 0=0 <;> simp [butterfly,get,h,alo,blo]
      · by_cases h : x 0=0 <;> simp [butterfly,get,h,ahi,bhi]
      · simp only [butterfly,ac,bc,pow_succ]; omega

def transform : Table ℤ n → Table ℤ n × ℕ
  | .leaf a => (.leaf a,0)
  | .node a b =>
    let p := transform a
    let q := transform b
    let t := butterfly p.1 q.1
    (.node t.1 t.2.1,p.2+q.2+t.2.2)

def coefficient (f : X n → ℤ) (v : X n) := ∑x,f x*phase (dot v x)

theorem two_sum (f : F → ℤ) : ∑a,f a=f 0+f 1 := by
  change (∑a : Fin 2,f a)=_
  exact Fin.sum_univ_two _

theorem step (a b : Table ℤ n) (v : X (n+1)) :
    coefficient (get (.node a b)) v =
      if v 0=0 then coefficient (get a) (v ∘ Fin.succ)+coefficient (get b) (v ∘ Fin.succ)
      else coefficient (get a) (v ∘ Fin.succ)-coefficient (get b) (v ∘ Fin.succ) := by
  rw [coefficient,sum_split _ 0]
  simp_rw [two_sum]
  simp only [dot_insert,mul_zero,zero_add,mul_one,phase_product]
  have vals (c : F) (x : X n) :
      get (.node a b) ((0 : Fin (n+1)).insertNth c x)=if c=0 then get a x else get b x := by
    simp [get,Function.comp_def]
  simp_rw [vals]
  rcases field_zero_or_one (v 0) with z | o
  · simp [z,phase_zero,coefficient,Finset.sum_add_distrib]
  · simp [o,phase,coefficient,Finset.sum_add_distrib,sub_eq_add_neg]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp

theorem transform_exact (t : Table ℤ n) :
    (∀x,get (transform t).1 x=coefficient (get t) x) ∧ (transform t).2=n*2^n := by
  induction t with
  | leaf a => exact ⟨fun x => by simp [transform,get,coefficient,dot,phase],rfl⟩
  | @node n a b ai bi =>
    obtain ⟨lo,hi,cost⟩ := butterfly_exact (transform a).1 (transform b).1
    refine ⟨fun x => ?_,?_⟩
    · rw [step]
      by_cases h : x 0=0 <;> simp [transform,get,h,lo,hi,ai.1,bi.1]
    · simp only [transform,ai.2,bi.2,cost,pow_succ]; ring

end Paper7.NormalBarrier.QuotientRecovery.FastWalsh

#print axioms Paper7.NormalBarrier.QuotientRecovery.FastWalsh.reads
#print axioms Paper7.NormalBarrier.QuotientRecovery.FastWalsh.transform_exact
