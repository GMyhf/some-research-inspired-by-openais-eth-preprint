import Paper7.AlgebraPermissionGaussianStep

/-! Pivot a row by a finite search, materialise each new integer
table once, and descend one dimension. Charge the column comparisons,
two integer products, one subtraction and one exact division per
new cell, and the sign correction. -/
namespace Paper7.PermissionGaussianRun
open Matrix PermissionGaussianSchur PermissionGaussianMinors PermissionGaussianStep
open scoped Matrix

abbrev Table (n:ℕ):=Vector (Vector ℤ n) n

def get (A:Table n):ZSquare n:=fun i j=>(A.get i).get j
def pack (A:ZSquare n):Table n:=Vector.ofFn fun i=>Vector.ofFn (A i)

theorem get_pack (A:ZSquare n):get (pack A)=A:=by ext i j;simp [get,pack,Vector.get]

def pivotRow (A:ZSquare (n+1)):Option (Fin (n+1)):=
  (List.finRange (n+1)).find? fun r=>decide (A r 0≠0)

theorem no_row {A:ZSquare (n+1)} (none_:pivotRow A=none) (i:Fin (n+1)):A i 0=0:=by
  have all_:=List.find?_eq_none.mp none_
  simpa using all_ i (List.mem_finRange i)

theorem some_row {A:ZSquare (n+1)} {r:Fin (n+1)} (some_:pivotRow A=some r):A r 0≠0:=by
  simpa using List.find?_some some_

def moved (A:ZSquare (n+1)) (r:Fin (n+1)):ZSquare (n+1):=A.submatrix (Equiv.swap 0 r) id
def sign (r:Fin (n+1)):ℤ:=if 0=r then 1 else -1

theorem leading (A:ZSquare (n+1)) (r:Fin (n+1)):moved A r 0 0=A r 0:=by simp [moved]

theorem ratio (A:ZSquare (n+1)) (r:Fin (n+1)) (d:ℤ):
    divide (moved A r) d=(divide A d).submatrix (Equiv.swap 0 r) id:=rfl

theorem signed (A:Square (n+1)) (r:Fin (n+1)):
    (sign r:ℚ)*(A.submatrix (Equiv.swap 0 r) id).det=A.det:=by
  rw [Matrix.det_permute,Equiv.Perm.sign_swap']
  by_cases eq:(0:Fin (n+1))=r <;> simp [sign,eq]

def run : (n:ℕ)→Table n→ℤ→ℤ×ℕ
  | 0,_,d=>(d,0)
  | n+1,V,d=>
    let A:=get V
    match pivotRow A with
    | none=>(0,n+1)
    | some r=>
      let B:=moved A r
      let out:=run n (pack (step B d)) (B 0 0)
      (sign r*out.1,n+1+4*n*n+1+out.2)

theorem ops (n:ℕ) (V:Table n) (d:ℤ):(run n V d).2≤5*n^3:=by
  induction n generalizing d with
  | zero=>simp [run]
  | succ n ih=>
    simp only [run]
    split
    · dsimp;nlinarith only [Nat.zero_le (n^2),Nat.zero_le (n^3)]
    · rename_i r _
      dsimp
      have bound:=ih (pack (step (moved (get V) r) d)) (moved (get V) r 0 0)
      nlinarith only [bound,Nat.zero_le (n^2)]

theorem correct {Z:ZSquare N} (n:ℕ) (V:Table n) (d:ℤ) (k:ℕ) (hd:d≠0)
    (inv:Minors Z (divide (get V) d) k d):
    ((run n V d).1:ℚ)=(d:ℚ)*(divide (get V) d).det:=by
  induction n generalizing k d with
  | zero=>simp [run,Matrix.det_fin_zero]
  | succ n ih=>
    let A:=get V
    change ((run (n+1) V d).1:ℚ)=(d:ℚ)*(divide A d).det
    simp only [run]
    cases pick:pivotRow (get V) with
    | none=>
      have zero_:∀i,divide A d i 0=0:=fun i=>by simp [divide,A,no_row pick i]
      rw [Matrix.det_eq_zero_of_column_eq_zero 0 zero_];simp
    | some r=>
      let B:=moved A r
      have hp:B 0 0≠0:=by rw [show B 0 0=A r 0 from leading ..];exact some_row pick
      have old:Minors Z (divide B d) k d:=rows (divide A d) (Equiv.swap 0 r) inv
      have nxt:=next old hd hp
      have recurse:=ih (pack (step B d)) (B 0 0) (k+1) hp (by rw [get_pack];exact nxt)
      rw [get_pack,values old hd hp] at recurse
      change ((sign r * (run n (pack (step B d)) (B 0 0)).1 : ℤ) : ℚ) = _
      rw [Int.cast_mul,recurse,pivot B hd,show (d:ℚ)*divide B d 0 0*(schur (divide B d)).det
        =(d:ℚ)*(divide B d).det by rw [det _ (nonzero B hd hp)];ring]
      calc _=(d:ℚ)*((sign r:ℚ)*((divide A d).submatrix (Equiv.swap 0 r) id).det):=by rw [←ratio];ring
           _=_:=by rw [signed]

theorem original (A:ZSquare n):(run n (pack A) 1).1=A.det:=by
  have h:=correct (Z:=A) n (pack A) 1 0 (by decide) (by rw [get_pack];exact initial A)
  rw [get_pack] at h
  let φ:=Int.castRingHom ℚ
  have vals:divide A 1=φ.mapMatrix A:=by ext i j;simp [divide,φ]
  rw [vals,←φ.map_det] at h
  simpa [φ] using h

#print axioms ops
#print axioms correct
#print axioms original
end Paper7.PermissionGaussianRun
