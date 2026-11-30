import Paper7.NativePhysicalEdgeScan

/-! Look up the actual six-bit packet symbols at the addressed layer.
Combining that lookup with the tested physical slot gives its row or
column group, including the equal-symbol case. -/
namespace Paper7.NativePhysicalSlots.File
open ModeLabels NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation

theorem orientation (d x:ℕ):ModeLabels.digit d x=x.testBit d:=by
  let h:=2^d;let y:=x%(h*2);have hp:0<h:=Nat.two_pow_pos _
  have small:y<h*2:=Nat.mod_lt _ (by positivity)
  have q:y/h<2:=(Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [Nat.mul_comm] using small)
  have zero:y/h=0↔y<h:=Nat.div_eq_zero_iff_lt hp
  rw [ModeLabels.digit,Nat.testBit_eq_decide_div_mod_eq,pow_succ,←Nat.mod_mul_right_div_self]
  apply decide_eq_decide.mpr
  change h≤y↔y/h=1
  constructor
  · intro ge
    have nz:y/h≠0:=fun h0=>(Nat.not_lt.mpr ge) (zero.mp h0)
    exact Nat.le_antisymm (Nat.le_of_lt_succ q) (Nat.pos_of_ne_zero nz)
  · intro ht
    by_contra! lt
    exact Nat.zero_ne_one ((zero.mpr lt).symm.trans ht)

def symbolPos (a p d:Term k) (b:Bool):Term k:=((p.times ((.constant 2:Term k).times a)).plus ((.constant 2:Term k).times d)).plus (.constant b.toNat)
def symbolAddr (base a p d:Term k) (b:Bool):Term k:=base.plus ((.constant 6:Term k).times (symbolPos a p d b))

theorem sym_addr (base a p d:Term k) (t:Bool) (v:Fin k→ℕ):(symbolAddr base a p d t).eval v=
    base.eval v+6*(p.eval v*(2*a.eval v)+2*d.eval v+t.toNat):=by
  simp only [symbolAddr,symbolPos,Term.plus,Term.eval,Bin.eval,Term.times_value]

def groupRead (row:Bool) (b u base a p d x g:Term k):Rel k:=
  let hit:=magnitudeBit b u d x
  let sym (t:Bool):=numeral b u (symbolAddr base a p d t) (.constant 6) g
  .or (.and hit (sym (!row))) (.and (.not hit) (sym row))

theorem group_ (row:Bool) (b u base al pk de x group:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (i:Fin (2^a)) (g:Fin 64)
    (grid:Powers m (b.eval v) (u.eval v) C) (ax:al.eval v=a) (pv:pk.eval v=p.val) (dv:de.eval v=d.val)
    (xi:x.eval v=i.val) (gv:group.eval v=g.val) (available:max (max 64 a) i.val≤u.eval v)
    (room:base.eval v+(words z).length≤C) (data:view m (base.eval v) (words z).length=words z):
    (groupRead row b u base al pk de x group).holds v m C ↔
      (if row then rowTag (symbols z d) d.val p i else colTag (symbols z d) d.val p i)=g:=by
  let U:=u.eval v
  have gr:64≤U:=(le_max_left ..).trans ((le_max_left ..).trans available)
  have as_:a≤U:=(le_max_right ..).trans ((le_max_left ..).trans available)
  have ix:i.val≤U:=(le_max_right ..).trans available
  have lookup (t:Bool):(numeral b u (symbolAddr base al pk de t) (.constant 6) group).holds v m C↔z p t d=g:=by
    have addr_:(symbolAddr base al pk de t).eval v=base.eval v+6*(p.val*(2*a)+2*d.val+t.toNat):=by rw [sym_addr,ax,pv,dv]
    have near:2*d.val+t.toNat<2*a:=by have:=d.isLt;cases t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have reach:p.val*(2*a)+2*d.val+t.toNat+1≤B*(2*a):=by
      have h:=Nat.mul_le_mul_right (2*a) p.isLt;rw [Nat.succ_mul] at h;omega
    have safe_:(symbolAddr base al pk de t).eval v+6≤C:=by
      rw [addr_,words_length] at *
      have h:=Nat.mul_le_mul_left 6 reach
      simp only [Nat.mul_add,Nat.mul_one] at h;rw [Nat.mul_comm (B*(2*a)) 6] at room;omega
    have eq:=checked b u (symbolAddr base al pk de t) (.constant 6) group v m C (z p t d).val grid (by change 6≤U;omega)
      (by rw [gv];exact (g.isLt.le.trans gr)) safe_ (z p t d).isLt (by rw [gv];exact g.isLt)
      (by rw [addr_];exact symbol_field z p d t m _ data)
    rw [gv] at eq;exact eq.trans Fin.val_inj
  have bit:=at_magnitude b u de x v m C grid (by rw [dv];exact d.isLt.le.trans as_) (by rw [xi];exact ix)
  rw [xi,dv,←orientation] at bit
  change ((magnitudeBit ..).holds v m C∧(numeral ..).holds v m C ∨ ¬(magnitudeBit ..).holds v m C∧(numeral ..).holds v m C) ↔ _
  rw [bit,lookup,lookup];cases row <;>cases eq:ModeLabels.digit d.val i.val <;>simp [rowTag,colTag,symbols,eq]

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.group_
