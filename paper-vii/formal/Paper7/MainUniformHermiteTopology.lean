import Paper7.MainUniformHermiteBody

/-! Every emitted row is readable and topologically ordered. The
signed denominator checks apply to the actual words on the output. -/
noncomputable section
namespace Paper7.MainUniform.Dag

def Checked (B W m:ℕ):ℕ→List Row→Prop
  | _,[]=>True
  | n,r::rs=>r.a.fits B W ∧ r.b.fits B W ∧ r.a.legal W m n ∧ r.b.legal W m n ∧ Checked B W m (n+1) rs

theorem Checked.append {B W m:ℕ} {r s:List Row} {n:ℕ} (a:Checked B W m n r)
    (b:Checked B W m (n+r.length) s):Checked B W m n (r++s):=by
  induction r generalizing n with
  | nil=>exact b
  | cons x xs ih=>
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,ih a.2.2.2.2 (by
      simpa only [List.length_cons,Nat.succ_add,Nat.add_succ] using b)⟩

theorem Checked.fits {B W m n:ℕ} {rs:List Row} (h:Checked B W m n rs):∀r∈rs,r.a.fits B W ∧ r.b.fits B W:=by
  induction rs generalizing n with
  | nil=>simp
  | cons r rs ih=>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | ht
    · exact ⟨h.1,h.2.1⟩
    · exact ih h.2.2.2.2 y ht

end Paper7.MainUniform.Dag

namespace Paper7.MainUniform.Hermite.Layer
open NativeDfsControl NativeDfsControl.Files NativeBinary HermiteEmitter Dag
open FinitePrecision (Word)

theorem one_nonzero (g:Grid):signed g.W (encode g.W (1:Word g.W))≠0:=by
  have w:2≤g.W:=by
    change 2≤(heightExponent g.Q g.J g.Q+2)*g.J
    have h:=Nat.mul_le_mul_left (heightExponent g.Q g.J g.Q+2) g.orders
    rw [Nat.mul_one] at h;omega
  have pw:2^2≤2^g.W:=Nat.pow_le_pow_right (by decide) w
  have ok:2*(1:ℤ).natAbs<2^g.W:=by norm_num at pw ⊢;omega
  have read:=NativeHermiteMachine.Coefficients.read_word g.W (1:ℤ) ok
  change NativeHermiteMachine.Coefficients.readSigned _ _ ≠0
  simp only [Int.cast_one] at read
  rw [read];decide

theorem scalar_legal (q:Query) (m n:ℕ):(scalar q).legal (width q) m n:=by
  have nz:NativeHermiteMachine.Coefficients.readSigned (width q) ((answer q).drop (width q))≠0:=(rational q).2.2.1
  have len:(encode (width q) ((denPair q).1:Word (width q))).length=width q:=encode_length ..
  change signed (width q) (encode (width q) ((denPair q).2:Word (width q)))≠0
  have valid:((answer q).drop (width q))=encode (width q) ((denPair q).2:Word (width q)):=by
    simpa only [len] using List.drop_left (l₁:=encode (width q) ((denPair q).1:Word (width q))) (l₂:=encode (width q) ((denPair q).2:Word (width q)))
  rw [valid] at nz
  exact nz

theorem checked (g:Grid) (n:ℕ) (small:n≤g.size):Checked g.B g.W g.size 0 (rows g n):=by
  induction n with
  | zero=>
    have h:(zero g.W).fits g.B g.W:=⟨encode_length ..,encode_length ..⟩
    exact ⟨h,h,one_nonzero g,one_nonzero g,trivial⟩
  | succ n ih=>
    rw [next]
    apply (ih (by omega)).append
    rw [Nat.zero_add,length_rows]
    have widthBound:2*g.size+2≤2^g.B:=Nat.le_pow_clog (by decide) _
    have rank_:rank (g.query n)=n:=rank_query g (by omega)
    have h:(scalar (g.query n)).fits g.B g.W:=⟨encode_length ..,encode_length ..⟩
    refine ⟨?_,h,?_,scalar_legal (g.query n) g.size (2*n+1),?_,?_,?_,?_,trivial⟩ <;>
      simp only [product,add,Atom.fits,Atom.legal,rank_] <;> omega

theorem parsed_rows (g:Grid):
    Dag.readRows g.B g.W (2*g.size+1) (wire g.B (rows g g.size))=some (rows g g.size,[]):=by
  simpa only [length_rows,List.append_nil] using Dag.parsed (rows g g.size) g.B g.W [] (checked g g.size le_rfl).fits

end Paper7.MainUniform.Hermite.Layer
#print axioms Paper7.MainUniform.Hermite.Layer.checked
#print axioms Paper7.MainUniform.Hermite.Layer.parsed_rows
