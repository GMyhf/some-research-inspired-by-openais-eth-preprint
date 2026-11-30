import Paper7.MainUniformGateFile

/-! Indexed Hermite gates. Every pair introduces one multiplication
with its two-word public fraction and one addition into the previous
shared accumulator. The seed is a real zero gate. -/
noncomputable section
namespace Paper7.MainUniform.Hermite.Layer
open NativeDfsControl NativeDfsControl.Files NativeBinary HermiteEmitter
open Dag
open FinitePrecision (Word)
open scoped BigOperators

structure Grid where
  Q : ℕ
  J : ℕ
  nodes : 0<Q
  orders : 0<J

def Grid.size (g:Grid):ℕ:=g.Q*g.J
def Grid.first (g:Grid):Query:=⟨g.Q,g.J,⟨0,g.nodes⟩,⟨0,g.orders⟩⟩
def Grid.W (g:Grid):ℕ:=width g.first
def Grid.B (g:Grid):ℕ:=Nat.clog 2 (2*g.size+2)
def Grid.query (g:Grid) (r:ℕ):Query:=
  ⟨g.Q,g.J,⟨r/g.J%g.Q,Nat.mod_lt _ g.nodes⟩,⟨r%g.J,Nat.mod_lt _ g.orders⟩⟩
def rank (q:Query):ℕ:=q.i.val*q.J+q.j.val
def coefficient (q:Query):ℚ:=MainHermite.weight (MainSparse.point q.Q) (MainSparse.point_inj q.Q) q.J q.i q.j
def scalar (q:Query):Dag.Atom:=.literal (encode (width q) ((denPair q).1:Word (width q)))
  (encode (width q) ((denPair q).2:Word (width q)))
def zero (W:ℕ):Dag.Atom:=.literal (encode W 0) (encode W 1)
def seed (W:ℕ):Dag.Row:=⟨false,zero W,zero W⟩
def product (q:Query):Dag.Row:=⟨true,.input (rank q),scalar q⟩
def add (q:Query):Dag.Row:=⟨false,.gate (2*rank q),.gate (2*rank q+1)⟩
def block (q:Query):List Dag.Row:=[product q,add q]
def rows (g:Grid) (n:ℕ):List Dag.Row:=seed g.W::(List.range n).flatMap (fun r=>block (g.query r))

theorem rank_small (q:Query):rank q<q.Q*q.J:=by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right q.J (Nat.succ_le_of_lt q.i.isLt))
  rw [rank,Nat.succ_mul];exact Nat.add_lt_add_left q.j.isLt _

theorem rank_query (g:Grid) {r:ℕ} (small:r<g.size):rank (g.query r)=r:=by
  have t:r/g.J<g.Q:=(Nat.div_lt_iff_lt_mul g.orders).mpr small
  simp only [rank,Grid.query,Nat.mod_eq_of_lt t]
  simpa only [Nat.mul_comm (r/g.J),Nat.add_comm] using Nat.mod_add_div r g.J

theorem scalar_value {A:Type} [CommRing A] [Algebra ℚ A] (q:Query) (x m:ℕ→A):
    (scalar q).value (width q) x m=algebraMap ℚ A (coefficient q):=by
  have r:=rational q
  let a:=encode (width q) ((denPair q).1:Word (width q))
  let b:=encode (width q) ((denPair q).2:Word (width q))
  have len:a.length=width q:=encode_length ..
  have first_:(answer q).take (width q)=a:=by change (a++b).take _=_;rw [←len,List.take_left]
  have last_:(answer q).drop (width q)=b:=by change (a++b).drop _=_;rw [←len,List.drop_left]
  have exact_:=r.2.2.2
  rw [first_,last_] at exact_
  exact congrArg (algebraMap ℚ A) exact_.symm

theorem next (g:Grid) (r:ℕ):rows g (r+1)=rows g r++block (g.query r):=by
  simp only [rows,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.cons_append]

theorem length_rows (g:Grid) (r:ℕ):(rows g r).length=2*r+1:=by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [next,List.length_append,ih];change 2*r+1+2=2*(r+1)+1;omega

theorem seed_value {A:Type} [CommRing A] [Algebra ℚ A] (g:Grid) (x m:ℕ→A):
    (seed g.W).value g.W x m=0:=by
  have zero_:signed g.W (encode g.W (0:Word g.W))=0:=by
    have out:=NativeHermiteMachine.Coefficients.read_word g.W (0:ℤ) (by simp)
    simpa only [Int.cast_zero] using out
  simp [seed,Dag.Row.value,zero,Dag.Atom.value,zero_]

theorem executed {A:Type} [CommRing A] [Algebra ℚ A] (g:Grid) (x m:ℕ→A) (n:ℕ) (small:n≤g.size):
    Dag.run g.W x 0 (rows g n) m (2*n)=∑r∈Finset.range n,x r*algebraMap ℚ A (coefficient (g.query r)):=by
  induction n with
  | zero=>
    change Function.update m 0 ((seed g.W).value g.W x m) 0=_
    rw [Function.update_self,seed_value];simp
  | succ n ih=>
    have rank_:rank (g.query n)=n:=rank_query g (Nat.lt_of_succ_le small)
    let b:=Dag.run g.W x 0 (rows g n) m
    let p:=(product (g.query n)).value g.W x b
    have val_:p=x n*algebraMap ℚ A (coefficient (g.query n)):=by
      change x (rank (g.query n))*(scalar (g.query n)).value (width (g.query n)) x b=_
      rw [rank_,scalar_value]
    have add_:(add (g.query n)).value g.W x (Function.update b (2*n+1) p)=b (2*n)+p:=by
      simp only [add,Dag.Row.value,Bool.false_eq_true,if_false,Dag.Atom.value,rank_,Function.update_self,
        Function.update_of_ne (by omega:2*n≠2*n+1)]
    rw [next,Dag.run_append,length_rows,Nat.zero_add]
    change Function.update (Function.update b (2*n+1) p) (2*n+1+1) _ (2*(n+1))=_
    rw [show 2*(n+1)=2*n+1+1 by omega,Function.update_self,add_,val_,Finset.sum_range_succ]
    exact congrArg (·+_) (ih (by omega))

end Paper7.MainUniform.Hermite.Layer
#print axioms Paper7.MainUniform.Hermite.Layer.scalar_value
#print axioms Paper7.MainUniform.Hermite.Layer.executed
