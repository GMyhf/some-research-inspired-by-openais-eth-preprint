import Paper7.AlgebraPermissionGaussianSchur

/-! Every intermediate minor, multiplied by the preceding integer
pivot, is an actual minor of the same original integer matrix.
Both index maps of every witness are embeddings. -/
namespace Paper7.PermissionGaussianMinors
open Finset Matrix PermissionGaussianSchur
open scoped Classical BigOperators Matrix
abbrev ZSquare (n:ℕ):=Matrix (Fin n) (Fin n) ℤ
def Height (Z:ZSquare N) (b:ℕ):Prop:=∀i j,|Z i j|≤(2:ℤ)^b
def Witness (Z:ZSquare N) (l:ℕ) (d:ℚ):Prop:=∃r c:Fin l↪Fin N,((Z.submatrix r c).det:ℚ)=d
def Minors (Z:ZSquare N) (A:Square n) (k:ℕ) (d:ℤ):Prop:=∀(t:ℕ) (u v:Fin t↪Fin n),
  Witness Z (k+t) ((d:ℚ)*(A.submatrix u v).det)
def divide (A:ZSquare n) (d:ℤ):Square n:=fun i j=>(A i j:ℚ)/d

def borderEmb (f:Fin t↪Fin n):Fin (t+1)↪Fin (n+1) where
  toFun:=border f
  inj':=by
    intro i j
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · simp
    · intro h; exact False.elim ((Fin.succ_ne_zero _) h.symm)
    · simp [border]
    · simp [border,f.injective.eq_iff]

theorem initial (Z:ZSquare n):Minors Z (divide Z 1) 0 1:=by
  intro t u v;rw [Nat.zero_add,Int.cast_one,one_mul]
  refine ⟨u,v,?_⟩
  let φ:=Int.castRingHom ℚ
  change φ (Z.submatrix u v).det=_
  rw [φ.map_det];congr 1;ext i j;simp [divide,Matrix.submatrix_apply,φ]

theorem rows (A:Square n) (q:Fin n≃Fin n) (inv:Minors Z A k d):
    Minors Z (A.submatrix q id) k d:=by
  intro t u v;exact inv t (u.trans q.toEmbedding) v

theorem first {A:Square (n+1)} (inv:Minors Z A k d) (non:A 0 0≠0) (p:ℤ)
    (scaled:(p:ℚ)=(d:ℚ)*A 0 0):Minors Z (schur A) (k+1) p:=by
  intro t u v
  have w:=inv (t+1) (borderEmb u) (borderEmb v)
  change Witness Z (k+(t+1)) ((d:ℚ)*(A.submatrix (border u) (border v)).det) at w
  rw [subdet A non,←mul_assoc,←scaled,show k+(t+1)=k+1+t by omega] at w
  exact w

theorem cell {A:Square n} (inv:Minors Z A k d) (i j:Fin n):
    Witness Z (k+1) ((d:ℚ)*A i j):=by
  let at_ (i:Fin n):Fin 1↪Fin n:=⟨fun _=>i,fun _ _ _=>Subsingleton.elim ..⟩
  have eq:=inv 1 (at_ i) (at_ j)
  simpa only [Matrix.det_unique,Matrix.submatrix_apply,at_,Function.Embedding.coeFn_mk] using eq

theorem old_pivot {A:Square n} (inv:Minors Z A k d):Witness Z k (d:ℚ):=by
  let no:Fin 0↪Fin n:=⟨Fin.elim0,fun i=>Fin.elim0 i⟩
  have h:=inv 0 no no;simpa only [Matrix.det_fin_zero,mul_one,Nat.add_zero] using h

#print axioms initial
#print axioms first
#print axioms cell
#print axioms old_pivot
end Paper7.PermissionGaussianMinors
