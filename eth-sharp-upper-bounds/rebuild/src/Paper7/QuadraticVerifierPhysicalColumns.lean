import Paper7.QuadraticVerifierPhysicalPivot
import Paper7.DNNFOriginalPublicGateQueries

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def Stored (mem : ℤ→Bool) (dst source : ℕ) (q : Poly n):Prop:=
  ∀j<polyCells n,source+j<dst ∧ mem (source+j:ℕ)=Tape.atCell q j

theorem stored_bit (a j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (dst : ℕ) (q : Poly n)
    (stored:Stored mem dst (a.eval v) q) (inside:j.eval v<polyCells n):
    (Formula.bit (a.plus j)).Yields v mem dst (Tape.atCell q (j.eval v)):=by
  have h:=stored _ inside;exact bit_yields _ _ _ h.1 h.2

def number (n i j : Term k):=(i.times n).plus j
def cell (n i j : Term k):=((.constant 1 : Term k).plus n).plus (number n i j)
def crossing (n a i j : Term k):Formula k:=
  binary Bool.xor (.bit (a.plus (cell n i j))) (.bit (a.plus (cell n j i)))

theorem number_eval (N i j : Term k) (v : Fin k→ℕ):(number N i j).eval v=i.eval v*N.eval v+j.eval v:=by
  simp only [number,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem cell_eval (N i j : Term k) (v : Fin k→ℕ):(cell N i j).eval v=1+N.eval v+i.eval v*N.eval v+j.eval v:=by
  change 1+N.eval v+(number N i j).eval v=_;rw [number_eval];omega

theorem nonzero (x : F):Tape.bit x=true↔x≠0:=by
  rcases field_zero_or_one x with h|h <;>rw [h] <;>decide

theorem crossing_value (N a i j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I J : Fin n)
    (stored:Stored mem bound (a.eval v) q) (dim:N.eval v=n) (ri:i.eval v=I.val) (rj:j.eval v=J.val):
    (crossing N a i j).Yields v mem bound (Tape.bit (mixed q (I,J))):=by
  have left:(cell N i j).eval v=Tape.quadAddr I J:=by rw [cell_eval,dim,ri,rj];rfl
  have right:(cell N j i).eval v=Tape.quadAddr J I:=by rw [cell_eval,dim,ri,rj];rfl
  have x:=stored_bit a (cell N i j) v mem bound q stored (left ▸ Tape.quadAddr_lt I J)
  have y:=stored_bit a (cell N j i) v mem bound q stored (right ▸ Tape.quadAddr_lt J I)
  rw [left,Tape.at_quad] at x;rw [right,Tape.at_quad] at y
  have both:=binary_results Bool.xor _ _ x y
  rw [←Tape.bit_add] at both
  by_cases same:I=J
  · subst J;simpa only [crossing,mixed,if_pos rfl,CharTwo.add_self_eq_zero] using both
  · simpa only [crossing,mixed,if_neg same] using both

def pairs (N : Term k) (body : Formula (k+2)):Formula k:=.any N (.any N.up body)

theorem pair_value (N : Term k) (body : Formula (k+2)) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound n : ℕ)
    (f : Col n→Bool) (dim:N.eval v=n)
    (each:∀i j : Fin n,body.Yields (CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v i.val) j.val) mem bound (f (i,j))):
    (pairs N body).Yields v mem bound (decide (∃c : Col n,f c=true)):=by
  have both:=some_fin N _ v mem bound n (fun i=>(List.finRange n).any (fun j=>f (i,j))) dim (fun i=>
    some_fin N.up body (CounterCode.Stmt.Emitter.extend v i.val) mem bound n _ (by simpa only [Term.lifted] using dim) (each i))
  refine ⟨both.1,both.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,Prod.exists]

def earlier (N start i j : Term k):Formula k:=
  let a:=(last k).up;let b:=last (k+1)
  let low:=whenLT (number N.up.up a b) (number N.up.up i.up.up j.up.up) (.fixed true) (.fixed false)
  pairs N (binary Bool.and low (crossing N.up.up start.up.up a b))

theorem earlier_value (N start i j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I J : Fin n)
    (stored:Stored mem bound (start.eval v) q) (dim:N.eval v=n) (ri:i.eval v=I.val) (rj:j.eval v=J.val):
    (earlier N start i j).Yields v mem bound (decide (∃c : Col n,flat c<flat (I,J) ∧ mixed q c≠0)):=by
  let f:=fun c : Col n=>decide (flat c<flat (I,J)) && Tape.bit (mixed q c)
  have same:decide (∃c : Col n,f c=true)=decide (∃c : Col n,flat c<flat (I,J) ∧ mixed q c≠0):=by
    apply Bool.eq_iff_iff.mpr;simp [f,nonzero]
  rw [←same];unfold earlier;apply pair_value (f:=f) (dim:=dim)
  intro a b;let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v a.val) b.val
  have read:=crossing_value N.up.up start.up.up (last k).up (last (k+1)) V mem bound q a b
    (by simpa only [V,Term.lifted] using stored) (by simpa only [V,Term.lifted] using dim)
    (by simp only [V,Term.lifted,last_value]) (last_value ..)
  have low:=lift_lt (number N.up.up (last k).up (last (k+1))) (number N.up.up i.up.up j.up.up) _ _
    (fixed_yields true V mem bound) (fixed_yields false V mem bound)
  have norm:(if (number N.up.up (last k).up (last (k+1))).eval V<(number N.up.up i.up.up j.up.up).eval V then true else false)=decide (flat (a,b)<flat (I,J)):=by
    simp only [number_eval,V,Term.lifted,last_value,dim,ri,rj,flat];split <;>simp_all
  rw [norm] at low
  exact binary_results Bool.and _ _ low read

def pivot (N start i j : Term k):Formula k:=binary (fun x y=>x && !y) (crossing N start i j) (earlier N start i j)
theorem pivot_value (N start i j : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (q : Poly n) (I J : Fin n)
    (stored:Stored mem bound (start.eval v) q) (dim:N.eval v=n) (ri:i.eval v=I.val) (rj:j.eval v=J.val):
    (pivot N start i j).Yields v mem bound (decide (crossPivot q=some (I,J))):=by
  have h:=binary_results (fun x y=>x && !y) _ _ (crossing_value N start i j v mem bound q I J stored dim ri rj)
    (earlier_value N start i j v mem bound q I J stored dim ri rj)
  refine ⟨h.1,h.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr;simp [nonzero,pivot_iff]

def needed (N start target : Term k):Formula k:=
  let i:=(last k).up;let j:=last (k+1)
  pairs N (binary Bool.and (pivot N.up.up start.up.up i j) (crossing N.up.up target.up.up i j))

theorem needed_value (N start target : Term k) (v : Fin k→ℕ) (mem : ℤ→Bool) (bound : ℕ) (p q : Poly n)
    (first:Stored mem bound (start.eval v) p) (other:Stored mem bound (target.eval v) q) (dim:N.eval v=n):
    (needed N start target).Yields v mem bound (xorNeeded p q):=by
  let flag:=fun c : Col n=>decide (crossPivot p=some c) && Tape.bit (mixed q c)
  have same:decide (∃c : Col n,flag c=true)=xorNeeded p q:=by apply Bool.eq_iff_iff.mpr;simp [flag,nonzero,xor_iff]
  rw [←same];unfold needed;apply pair_value (f:=flag) (dim:=dim)
  intro i j
  let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v i.val) j.val
  have d:N.up.up.eval V=n:=by simpa only [V,Term.lifted] using dim
  have ix:(last k).up.eval V=i.val:=by simp only [V,Term.lifted,last_value]
  have iy:(last (k+1)).eval V=j.val:=last_value ..
  exact binary_results Bool.and _ _
    (pivot_value _ _ _ _ V mem bound p i j (by simpa only [V,Term.lifted] using first) d ix iy)
    (crossing_value _ _ _ _ V mem bound q i j (by simpa only [V,Term.lifted] using other) d ix iy)

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.needed_value

