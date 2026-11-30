import Paper7.GlobalParityPowerStep

/-! Process the original MSB-first exponent bits in chronological order.
The public field element, the source bits, and the computed tower table
all stay live; the exponent is never expanded into a unary loop. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def slot (q M j:Term k):Term k:=q.plus (j.times ((Term.constant 3).times M))
def nextPower (B M A src q:Term k):Family (k+1):=
  let j:Term (k+1):=PermissionModulusTest.index
  advance B.up M.up A.up (src.up.plus j) (slot q.up M.up j)
def powered (B M A src q len:Term k):Family k:=.seq (startUnit M q) (.each len (nextPower B M A src q))
def ordinal (u:List Bool):ℕ→ℕ
  | 0=>0
  | t+1=>2*ordinal u t+(u[t]?.getD false).toNat
theorem ordinal_source (u:List Bool) (t:ℕ) (bound:t≤u.length):ordinal u t=GlobalParityTowerPower.exponent (u.take t).reverse:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have h:t<u.length:=by omega
    rw [ordinal,List.getElem?_eq_getElem h,Option.getD_some,List.take_succ_eq_append_getElem h,List.reverse_append]
    change 2*ordinal u t+u[t].toNat=(if u[t] then 1 else 0)+2*GlobalParityTowerPower.exponent (u.take t).reverse
    rw [ih (by omega)];cases u[t] <;>simp [Nat.add_comm]
theorem power_scan (i:ℕ) (B M A src q len:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i)
    (z:(tower i).K) (u:List Bool) (count:len.eval v=u.length) (baseBound:A.eval v+width i≤q.eval v)
    (flagBound:src.eval v+u.length≤q.eval v) (hz:Holds i (A.eval v) m z)
    (input:∀j:Fin u.length,m (src.eval v+j.val:ℕ)=u[j.val]) (T:Table i (B.eval v) (q.eval v) m):
    let out:=rows 0 m ((powered B M A src q len).rows v)
    agree (q.eval v) out m ∧ Holds i ((slot q M len).eval v) out (z^GlobalParityTowerPower.exponent u.reverse):=by
  let d:=q.eval v;let h:=width i
  let m0:=rows 0 m ((startUnit M q).rows v)
  let code:=fun j=>(nextPower B M A src q).rows (extend v j)
  let cur:=fun j:ℕ=>d+j*(3*h)
  have ch (j:ℕ):cur (j+1)=cur j+3*h:=by simp only [cur,Nat.succ_mul];omega
  have guard (j:ℕ):d≤cur j:=Nat.le_add_right .. 
  have first_:=seeded i M q v m size
  have run_ (t:ℕ) (limit:t≤u.length):
      let out:=rows 0 m0 ((List.range t).flatMap code)
      agree d out m ∧ Holds i (cur t) out (z^ordinal u t):=by
    induction t with
    | zero=>simpa only [List.range_zero,List.flatMap_nil,rows,cur,Nat.zero_mul,Nat.add_zero,ordinal,pow_zero] using first_
    | succ t ih=>
      have lt:t<u.length:=by omega
      let s:=rows 0 m0 ((List.range t).flatMap code);let v':=extend v t
      have prev:=ih (by omega)
      let here:=slot q.up M.up (PermissionModulusTest.index:Term (k+1))
      let flag:=src.up.plus (PermissionModulusTest.index:Term (k+1))
      have at_:here.eval v'=cur t:=by simp only [here,slot,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,PermissionModulusTest.idx,cur,d,h,v',size]
      have atF:flag.eval v'=src.eval v+t:=by simp only [flag,Term.plus,Term.eval,Bin.eval,Term.lifted,PermissionModulusTest.idx,v']
      have z':Holds i (A.eval v) s z:=moved i _ d m s prev.1 baseBound z hz
      have tab:=table_kept i _ d (cur t) m s prev.1 (guard t) T
      have bit:s (src.eval v+t:ℕ)=u[t]:=(prev.1 _ (by dsimp only [d];omega)).trans (input ⟨t,lt⟩)
      have bnd:A.up.eval v'+width i≤here.eval v':=by rw [Term.lifted,at_];exact baseBound.trans (guard t)
      have flagB:flag.eval v'<here.eval v':=by rw [atF,at_];exact (show src.eval v+t<d by dsimp only [d];omega).trans_le (guard t)
      obtain ⟨keep,val_⟩:=advanced i B.up M.up A.up flag here v' s ((Term.lifted M v t).trans size) z (z^ordinal u t) u[t]
        bnd flagB (at_ ▸ prev.2) (by rw [Term.lifted];exact z') (by rw [atF];exact bit)
        (by rw [Term.lifted,at_];exact tab)
      rw [at_] at keep val_
      have ex:(if u[t] then z*(z^ordinal u t*z^ordinal u t) else z^ordinal u t*z^ordinal u t)=z^ordinal u (t+1):=by
        rw [ordinal,List.getElem?_eq_getElem lt,Option.getD_some,two_mul,pow_add,pow_add];cases u[t] <;>simp [mul_comm]
      simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      exact ⟨fun j hj=>(keep j ((hj.trans_le (guard t)).trans_le (Nat.le_add_right ..))).trans (prev.1 j hj),
        (ch t).symm ▸ ex ▸ val_⟩
  have res:=run_ u.length le_rfl
  rw [ordinal_source _ _ le_rfl,List.take_length] at res
  simp only [powered,Family.rows,rows_append,count,slot,Term.plus,Term.eval,Bin.eval,Term.times_value,size]
  exact res
#print axioms power_scan
end Paper7.GlobalParityFieldArithmetic
end
