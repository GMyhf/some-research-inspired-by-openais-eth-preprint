import Paper7.AlgebraPermissionUniversalReduce
import Paper7.NativeBinaryCopy

/-! Restore one incoming digit in a fixed accumulator. The shift is
one real bit write and a disjoint word copy. Its remainder is copied
back to the same physical register on every round. -/
namespace Paper7.PermissionUniversalShift
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def shift (w a f d:ℕ):List Row:=gate f f d (fun b _=>b)::copyRows w a (d+1)

theorem shifted (w a f d x:ℕ) (m:ℤ→Bool) (slot:a+(w+1)≤d) (mem:view m a (w+1)=BitStream.low (w+1) x []):
    view (rows 0 m (shift w a f d)) d (w+1)=BitStream.low (w+1) (2*x+(m f).toNat) []:=by
  let v:=writeRow 0 m (gate f f d (fun b _=>b))
  have save (j:ℕ) (hj:j<d):v j=m j:=by dsimp [v];rw [gate_value,if_neg (by omega)]
  have av:view v a w=BitStream.low w x []:=by
    rw [below_view m v d a w save (by omega)]
    apply (low_at ..).mpr;intro i;exact (low_at ..).mp mem ⟨i.val,by omega⟩
  change view (rows 0 v (copyRows w a (d+1))) d (w+1)=_
  rw [view,copy_other _ _ _ _ _ (Or.inl (by omega)),copy_value _ _ _ _ (Or.inl (by omega)),av,BitStream.low]
  change writeRow 0 m (gate f f d _) d::_=_
  rw [gate_value,if_pos rfl]
  cases h:m f <;> simp [Nat.add_mod,Nat.mul_comm,show (x*2+1)/2=x by omega]

theorem shift_old (w a f d:ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j<d):rows 0 m (shift w a f d) j=m j:=by
  rw [shift,rows,copy_other _ _ _ _ _ (Or.inl (by omega)),gate_value,if_neg (by omega)]

def stage (w a f b d:ℕ):List Row:=
  let s:=d+(w+1)
  shift w a f d++PermissionUniversalReduce.stage w d b s++copyRows (w+1) (PermissionUniversalReduce.out w s) a

theorem separation (w d:ℕ):d+(w+1)≤PermissionUniversalReduce.out w (d+(w+1)):=by
  dsimp [PermissionUniversalReduce.out,PermissionUniversalMux.out,selectedAt];omega

theorem old (w a f b d:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (j:ℕ) (hj:j<a):
    rows 0 m (stage w a f b d) j=m j:=by
  rw [stage,rows_append,rows_append,copy_other _ _ _ _ _ (Or.inl hj),PermissionUniversalReduce.old _ _ _ _ _ le_rfl j (by omega),shift_old _ _ _ _ _ _ (by omega)]

theorem value (w a f b d x q:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (hb:b+(w+1)≤d)
    (small:x<q) (room:2*q≤2^w) (ax:view m a (w+1)=BitStream.low (w+1) x []) (bq:view m b (w+1)=BitStream.low (w+1) q []):
    view (rows 0 m (stage w a f b d)) a (w+1)=BitStream.low (w+1) ((2*x+(m f).toNat)%q) []:=by
  let v:=rows 0 m (shift w a f d)
  have bv:view v b (w+1)=BitStream.low (w+1) q []:=(below_view m v d b (w+1) (shift_old w a f d m) hb).trans bq
  have ready:=shifted w a f d x m ha ax
  have digit:(m f).toNat≤1:=by cases m f <;> decide
  have update:=PermissionUniversalReduce.value w d b (d+(w+1)) (2*x+(m f).toNat) q v le_rfl (by omega)
    (by omega) (by omega) (by omega) ready bv
  rw [stage,rows_append,rows_append,copy_value _ _ _ _ (Or.inr (ha.trans (by have:=separation w d;omega)))]
  exact update

def template (w a f b d:Term k):Family k:=
  let W:=w.plus (.constant 1)
  let s:=d.plus W
  let out:=((s.plus ((Term.constant 2).times W)).plus (.constant 4)).plus (.constant 2)
  let start:=out.plus (((Term.constant 2).times W).times (.constant 2))
  .seq (.seq (.seq (gateTemplate f f d (fun t _=>t)) (copyTemplate w a (d.plus (.constant 1)))) (PermissionUniversalReduce.template w d b s))
    (copyTemplate W start a)

theorem generated (w a f b d:Term k) (v:Fin k→ℕ):
    (template w a f b d).rows v=stage (w.eval v) (a.eval v) (f.eval v) (b.eval v) (d.eval v):=by
  simp only [template,Family.rows,copy_template,PermissionUniversalReduce.generated,stage,shift,gateTemplate,Term.plus,Term.eval,Bin.eval,
    Term.times_value,PermissionUniversalReduce.out,PermissionUniversalMux.out,selectedAt]
  rfl

#print axioms shifted
#print axioms value
#print axioms generated
end Paper7.PermissionUniversalShift
