import Paper7.AlgebraPermissionClausePath

/-! Consecutive even powers of each actual transfer matrix give
strictly ordered rational points on its projective pencil. -/
namespace Paper7.PermissionTransferAxis
open PermissionClauseTransfer
open scoped Classical BigOperators
abbrev M:=Matrix Bool Bool ℚ

def base (i:Fin 3):M:=fun a b=>(data i (boolIndex a) (boolIndex b):ℚ)
def step (i:Fin 3):ℚ:=(![361,480,480]:Fin 3→ℚ) i
def gen (i:Fin 3):M:=base i^2-1

theorem source (i:Fin 3) (a b:Bool):base i a b=(transfer i a b:ℚ):=by rw [values];rfl

theorem positive (i:Fin 3):0≤step i:=by fin_cases i <;> decide

theorem law (i:Fin 3):gen i*gen i=(step i) • (1+gen i):=by
  ext a b;fin_cases i <;> cases a <;> cases b <;> norm_num [gen,base,step,data,boolIndex,pow_two,Matrix.mul_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply]

def co (c:ℚ):ℕ→ℚ×ℚ
  | 0=>(1,0)
  | k+1=>let q:=co c k;(q.1+c*q.2,q.1+(c+1)*q.2)

theorem pos (hc:0≤c) (k:ℕ):0<(co c k).1 ∧ 0≤(co c k).2:=by
  induction k with
  | zero=>norm_num [co]
  | succ k ih=>
    have p:=mul_nonneg hc ih.2;have q:=mul_nonneg (show 0≤c+1 by linarith) ih.2
    simp only [co];constructor <;> linarith [ih.1]

theorem consecutive (c:ℚ) (k:ℕ):
    (co c (k+1)).2*(co c k).1-(co c k).2*(co c (k+1)).1=1:=by
  induction k with
  | zero=>simp [co]
  | succ k ih=>
    let q:=co c k
    change (q.1+c*q.2+(c+1)*(q.1+(c+1)*q.2))*(q.1+c*q.2)-
      (q.1+(c+1)*q.2)*(q.1+c*q.2+c*(q.1+(c+1)*q.2))=1
    change (q.1+(c+1)*q.2)*q.1-q.2*(q.1+c*q.2)=1 at ih
    linear_combination ih

def point (i:Fin 3) (k:ℕ):ℚ:=(co (step i) k).2/(co (step i) k).1

theorem strict (i:Fin 3):StrictMono (point i):=by
  apply strictMono_nat_of_lt_succ;intro k
  unfold point;rw [div_lt_div_iff₀ (pos (positive i) k).1 (pos (positive i) (k+1)).1]
  linarith [consecutive (step i) k]

theorem pencil (i:Fin 3) (k:ℕ):
    base i^(2*k)=(co (step i) k).1 • (1:M)+(co (step i) k).2 • gen i:=by
  let c:=step i
  have orig:base i^2=1+gen i:=by simp [gen]
  induction k with
  | zero=>simp [co]
  | succ k ih=>
    rw [Nat.mul_succ,pow_add,ih,orig,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,mul_add,mul_one,law]
    change (co c k).1 • (1+gen i)+(co c k).2 • (gen i+c • (1+gen i))=_
    simp only [co,smul_add,add_smul,smul_smul]
    module

theorem normalized (i:Fin 3) (k:ℕ):
    base i^(2*k)=(co (step i) k).1 • ((1:M)+point i k • gen i):=by
  rw [pencil,smul_add,smul_smul];congr 2
  have nz:=(pos (positive i) k).1.ne';unfold point;field_simp

#print axioms law
#print axioms strict
#print axioms normalized
end Paper7.PermissionTransferAxis
