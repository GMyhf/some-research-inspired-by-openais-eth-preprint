import Paper7.QuadraticVerifierPhysicalWeightedRows

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def orderRow (N src ms base t : Term k):Family k:=paintRow N (blendAt N src t) (blendAt N base t) ms t (blendAt N base (successor t))
def eachRow (N src ms base : Term k):Family (k+1):=orderRow N.up src.up ms.up base.up (last k)
def slice (N src ms base : Term k) (v : Fin k→ℕ) (p len : ℕ):=(List.range' p len).flatMap (fun i=>(eachRow N src ms base).rows (CounterCode.Stmt.Emitter.extend v i))

def rowBase (b n p : ℕ):=b+p*polyCells n
theorem row_next (b n p : ℕ):rowBase b n (p+1)=rowBase b n p+polyCells n:=by simp [rowBase,Nat.succ_mul,Nat.add_assoc]
theorem base_le (b n p : ℕ):b≤rowBase b n p:=Nat.le_add_right ..

theorem running_sum (N src ms base : Term k) (v : Fin k→ℕ) (qs : List (Poly n)) (x : X qs.length) (dim:N.eval v=n)
    (p len : ℕ) (old : ℤ→Bool) (size:p+len=qs.length)
    (source:Bank old (base.eval v) (src.eval v) qs) (mask_:Mask old (base.eval v) (ms.eval v) x)
    (init:Stored old (rowBase (base.eval v) n (p+1)) (rowBase (base.eval v) n p) (portion qs.get x p)):
    let out:=rows 0 old (slice N src ms base v p len)
    Stored out (rowBase (base.eval v) n (qs.length+1)) (rowBase (base.eval v) n qs.length) (weighted qs.get x) ∧
    agree (base.eval v) out old:=by
  induction len generalizing p old with
  | zero=>
    have ip:p=qs.length:=by omega
    subst p;rw [total_row] at init
    exact ⟨init,fun _ _=>rfl⟩
  | succ len ih=>
    let V:=CounterCode.Stmt.Emitter.extend v p;let i:Fin qs.length:=⟨p,by omega⟩
    let P:=last k;let srcT:=blendAt N.up src.up P;let prev:=blendAt N.up base.up P;let dest:=blendAt N.up base.up (successor P)
    have nv:N.up.eval V=n:=(Term.lifted ..).trans dim
    have ix:P.eval V=i.val:=last_value ..
    have s:srcT.eval V=src.eval v+p*polyCells n:=by rw [blend_eq,Term.lifted,nv,ix]
    have b:prev.eval V=rowBase (base.eval v) n p:=by rw [blend_eq,Term.lifted,nv,ix];rfl
    have e:dest.eval V=rowBase (base.eval v) n (p+1):=by rw [blend_eq,Term.lifted,nv,old_dim P V ix];rfl
    have le_:base.eval v≤dest.eval V:=e ▸ base_le .. 
    have h:Stored old (dest.eval V) (srcT.eval V) (qs.get i):=by rw [s];exact lift_stored (source i) (fun _ _=>rfl) le_
    have oldRow:Stored old (dest.eval V) (prev.eval V) (portion qs.get x i.val):=by rw [e,b];exact init
    have maskRead:Mask old (dest.eval V) (ms.up.eval V) x:=by rw [Term.lifted];exact mask_lift mask_ (fun _ _=>rfl) le_
    let mid:=rows 0 old ((eachRow N src ms base).rows V)
    have written_:=paint_row N.up srcT prev ms.up P dest V old qs.get x i nv ix h oldRow maskRead
    have pre:agree (base.eval v) old mid:=fun j small=>(written_.2 j (small.trans_le le_)).symm
    have after_:Stored mid (rowBase (base.eval v) n ((p+1)+1)) (rowBase (base.eval v) n (p+1)) (portion qs.get x (p+1)):=by
      rw [row_next,←e];exact written_.1
    have later:=ih (p+1) mid (by omega) (lift_bank source pre le_rfl) (mask_lift mask_ pre le_rfl) after_
    rw [slice,List.range'_succ,List.flatMap_cons,Flat.rows_append]
    exact ⟨later.1,fun j hj=>(later.2 j hj).trans (pre j hj).symm⟩

def mix (N R src ms base : Term k):Family k:=
  .seq (line (widthT N) base (.fixed false)) (.each R (eachRow N src ms base))

theorem assembled (N R src ms base : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n)) (x : X qs.length)
    (dim:N.eval v=n) (sz:R.eval v=qs.length) (source:Bank old (base.eval v) (src.eval v) qs) (mask_:Mask old (base.eval v) (ms.eval v) x):
    let out:=rows 0 old ((mix N R src ms base).rows v)
    Stored out (rowBase (base.eval v) n (qs.length+1)) (rowBase (base.eval v) n qs.length) (weighted qs.get x) ∧ agree (base.eval v) out old:=by
  have width:(widthT N).eval v=polyCells n:=(width_value N v).trans (congrArg polyCells dim)
  let W:=widthT N;let mid:=rows 0 old ((line W base (.fixed false)).rows v)
  have put:=written W base (.fixed false) v old (fun _=>false) (by intro m _ j _;exact fixed_yields _ ..)
  have seed:Stored mid (rowBase (base.eval v) n (0+1)) (rowBase (base.eval v) n 0) (portion qs.get x 0):=by
    intro j hj
    simp only [rowBase,Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add,zero_cell qs.get x j hj]
    exact ⟨by omega,put.1 j (hj.trans_eq width.symm)⟩
  have pre:agree (base.eval v) old mid:=fun i h=>(put.2 i h).symm
  have res:=running_sum N src ms base v qs x dim 0 qs.length mid (by omega)
    (lift_bank source pre le_rfl) (mask_lift mask_ pre le_rfl) seed
  have keep:agree (base.eval v) (rows 0 mid (slice N src ms base v 0 qs.length)) old:=fun i h=>(res.2 i h).trans (put.2 i h)
  simpa only [mix,Family.rows,Flat.rows_append,slice,List.range_eq_range',sz] using And.intro res.1 keep

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.assembled

