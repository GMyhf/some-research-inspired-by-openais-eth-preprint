import Paper7.AlgebraPermissionUniversalMux
import Paper7.NativeBinarySubtractTemplate

/-! A restoring remainder stage on an actual tape. The top bit of the
computed difference selects either the old word or the difference.
The modulus is a real binary source block. -/
namespace Paper7.PermissionUniversalReduce
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def stage (w a q d:ℕ):List Row:=
  let W:=w+1
  let s:=d+2*W
  subRows W a q d s++PermissionUniversalMux.code W (d+W+w) a (d+W) (s+4)
def out (w d:ℕ):ℕ:=PermissionUniversalMux.out (d+2*(w+1)+4) (w+1)

theorem old (w a q d:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (j:ℕ) (hj:j<d):
    rows 0 m (stage w a q d) j=m j:=by
  rw [stage,rows_append,PermissionUniversalMux.old _ _ _ _ _ _ j (by omega)]
  exact sub_old _ _ _ _ _ m ha le_rfl j hj

theorem difference (w x q:ℕ) (hx:x<2^w) (hq:q<2^w):
    let u:=x+(2^(w+1)-1-q)+1
    u.testBit w=decide (x<q) ∧ (q≤x → BitStream.low (w+1) u []=BitStream.low (w+1) (x-q) []):=by
  let u:=x+(2^(w+1)-1-q)+1
  change u.testBit w=_ ∧ _
  have pow:2^(w+1)=2^w*2:=pow_succ _ _
  by_cases h:q≤x
  · have eq:u=2^(w+1)+(x-q):=by dsimp [u];omega
    have fit:x-q<2^w:=by omega
    constructor
    · rw [eq,Nat.testBit_two_pow_add_gt (by omega : w<w+1),Nat.testBit_lt_two_pow fit]
      simp [h]
    · intro _;change BitStream.low _ u []=_
      rw [←low_mod (w+1) u,eq,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  · have eq:u=2^w+(2^w+x-q):=by dsimp [u];omega
    have fit:2^w+x-q<2^w:=by omega
    constructor
    · rw [eq,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow fit];simp [show x<q by omega]
    · omega

theorem value (w a b d x q:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (hb:b+(w+1)≤d)
    (hx:x<2^w) (hq:q<2^w) (near:x<2*q) (ax:view m a (w+1)=BitStream.low (w+1) x [])
    (bq:view m b (w+1)=BitStream.low (w+1) q []):
    view (rows 0 m (stage w a b d)) (out w d) (w+1)=BitStream.low (w+1) (x%q) []:=by
  let W:=w+1
  let s:=d+2*W
  let v:=rows 0 m (subRows W a b d s)
  let u:=x+(2^W-1-q)+1
  have big:q<2^W:=by dsimp [W];rw [pow_succ];omega
  have bv:view v (d+W) W=BitStream.low W u []:=sub_value W a b d s x q m ha hb le_rfl big ax bq
  have av:view v a W=BitStream.low W x []:=(below_view m v d a W (sub_old W a b d s m ha le_rfl) ha).trans ax
  have bit: v (d+W+w:ℕ)=decide (x<q):=((low_at ..).mp bv ⟨w,by dsimp [W];omega⟩).trans (difference w x q hx hq).1
  have mux:=PermissionUniversalMux.value W (d+W+w) a (d+W) (s+4) x u v (by dsimp [s,W];omega) (by dsimp [s,W];omega) (by dsimp [s,W];omega) av bv
  change view (rows 0 m (_++_)) _ _=_
  rw [rows_append]
  change view (rows 0 v _) (PermissionUniversalMux.out (s+4) W) W=_
  rw [mux,bit]
  by_cases h:x<q
  · simp [h,Nat.mod_eq_of_lt,W]
  · simp only [h,decide_false,if_false,Bool.false_eq_true]
    rw [Nat.mod_eq_sub_mod (by omega : q≤x),Nat.mod_eq_of_lt (by omega)]
    exact (difference w x q hx hq).2 (by omega)

def template (w a b d:Term k):Family k:=
  let W:=w.plus (.constant 1)
  let s:=d.plus ((Term.constant 2).times W)
  .seq (subTemplate W a b d s) (PermissionUniversalMux.template W ((d.plus W).plus w) a (d.plus W) (s.plus (.constant 4)))

theorem generated (w a b d:Term k) (v:Fin k→ℕ):
    (template w a b d).rows v=stage (w.eval v) (a.eval v) (b.eval v) (d.eval v):=by
  simp only [template,Family.rows,sub_template,PermissionUniversalMux.generated,stage,Term.plus,Term.eval,Bin.eval,Term.times_value]

#print axioms value
#print axioms generated
end Paper7.PermissionUniversalReduce
