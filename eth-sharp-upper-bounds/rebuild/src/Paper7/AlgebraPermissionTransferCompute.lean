import Paper7.AlgebraPermissionTransferIndices

/-! The integer sampler multiplies concrete four-entry records.
At each letter it materialises all four entries and retains that
one record. Column exponents come from the three-counter scan. -/
namespace Paper7.PermissionTransferCompute
open Finset PermissionClauseTransfer PermissionClausePath PermissionTransferIndices PermissionTransferRank
open scoped BigOperators
structure Four where
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
deriving DecidableEq

def view (u:Four):M:=fun i j=>if i then (if j then u.d else u.c) else (if j then u.b else u.a)
def mul (u v:Four):Four:=⟨u.a*v.a+u.b*v.c,u.a*v.b+u.b*v.d,u.c*v.a+u.d*v.c,u.c*v.b+u.d*v.d⟩
def start:Four:=⟨5,-2,-2,1⟩
def factor (i:Fin 3):Four:=![⟨-12,5,17,-7⟩,⟨29,-12,17,-7⟩,⟨17,-7,-12,5⟩] i

theorem product_value (u v:Four):view (mul u v)=view u*view v:=by
  ext a b;cases a <;> cases b <;> simp [view,mul,Matrix.mul_apply,add_comm]

theorem first:view start=PermissionUniversalPath.mat:=by
  obtain ⟨m0,m1,m2,m3⟩:=PermissionUniversalPath.entries
  ext a b;cases a <;> cases b <;> simp [view,start,m0,m1,m2,m3]

theorem factor_value (i:Fin 3):view (factor i)=transfer i:=by
  ext a b;rw [values];fin_cases i <;> cases a <;> cases b <;> decide

def iterate (T:Four):List (Fin 3)→Four
  | []=>T
  | i::l=>iterate (mul T (factor i)) l

theorem iterate_value (T:Four) (l:List (Fin 3)):view (iterate T l)=view T*product l:=by
  induction l generalizing T with
  | nil=>simp [iterate,product]
  | cons i l ih=>rw [iterate,ih,product_value,factor_value,mul_assoc];rfl

def sample {h:ℕ} (s:Sample h):Four:=iterate start (letters s.1.val s.2.1.val s.2.2.val)

theorem sample_value {h:ℕ} (s:Sample h):view (sample s)=PermissionTransferResponse.integer s:=by
  rw [sample,iterate_value,first,PermissionClausePath.grid];rfl

def mono {h:ℕ} (u:Four) (t:Good h):ℤ:=
  u.a^t.val.1.val*u.b^t.val.2.1.val*u.c^t.val.2.2.val*u.d^(h-total t.val)

theorem mono_value {h:ℕ} (u:Four) (t:Good h):
    mono u t=PermissionTransferHeight.monomial (view u) (index h t):=by
  rw [PermissionTransferHeight.monomial,Fin.prod_univ_four]
  simp only [index_digit];rfl

theorem entry {h:ℕ} (s:Sample h) (i:Fin (list h).length):
    mono (sample s) (get i)=PermissionTransferCramer.A h s (order h i):=by
  rw [mono_value,sample_value];rfl

def eye:Four:=⟨1,0,0,1⟩
theorem identity:view eye=1:=by ext i j;cases i <;> cases j <;> rfl

theorem target {h:ℕ} (i:Fin (list h).length):mono eye (get i)=PermissionTransferCramer.v h (order h i):=by
  rw [mono_value,identity];rfl

#print axioms sample_value
#print axioms entry
#print axioms target
end Paper7.PermissionTransferCompute
