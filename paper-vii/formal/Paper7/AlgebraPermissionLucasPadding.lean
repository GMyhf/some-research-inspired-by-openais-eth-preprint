import Paper7.AlgebraPermissionLucasScale
import Paper7.AlgebraPermissionUniversalPathRead

/-! Cancel the actual 3, 5 and 19 factors in the source word, in
sequence on the same tape. No inverse, odd power, or reduced response
is supplied with the input. -/
namespace Paper7.PermissionLucasPadding
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionLucasScale PermissionUniversalPathRead

def pos (w base b:Term k):=PermissionLucasScale.result w base b
def after (w base b:Term k):=PermissionLucasScale.stop w base b
def mid (w base b e:Term k):=pos w (after w base b) e
def again_ (w base b e:Term k):=after w (after w base b) e
def output (w base b e j:Term k):=pos w (again_ w base b e) j
def family (w x base b e j:Term k):Family k:=.seq (.seq (PermissionLucasScale.family 3 w x base b)
  (PermissionLucasScale.family 5 w (pos w base b) (after w base b) e))
  (PermissionLucasScale.family 19 w (mid w base b e) (again_ w base b e) j)

theorem computed (w x base b e j:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (y:Word (w.eval v))
    (fit:x.eval v+w.eval v≤base.eval v)
    (src:view m (x.eval v) (w.eval v)=encode (w.eval v) (((padding (b.eval v) (e.eval v) (j.eval v):ℕ):Word (w.eval v))*y)):
    let t:=rows 0 m ((family w x base b e j).rows v)
    (∀i:ℕ,i<base.eval v → t i=m i) ∧ view t ((output w base b e j).eval v) (w.eval v)=encode (w.eval v) y:=by
  let W:=w.eval v;let B:=b.eval v;let E:=e.eval v;let J:=j.eval v
  let y2:Word W:=(19:Word W)^J*y
  let y1:Word W:=(5:Word W)^E*y2
  let t:=rows 0 m ((PermissionLucasScale.family 3 w x base b).rows v)
  let u:=rows 0 t ((PermissionLucasScale.family 5 w (pos w base b) (after w base b) e).rows v)
  have val:view m (x.eval v) W=encode W ((3:Word W)^B*y1):=by
    refine src.trans (congrArg (encode W) ?_)
    simp only [padding,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,y1,y2,W,B,E,J,mul_assoc]
  obtain ⟨old,v1⟩:=PermissionLucasScale.computed 3 w x base b v m ((3:Word W)^B*y1) fit val
  have a1:view t ((pos w base b).eval v) W=encode W y1:=v1.trans (congrArg (encode W) (by simpa only [Int.cast_ofNat] using cancels 3 (by decide:Odd (3:ℤ)) W B y1))
  obtain ⟨pres,v2⟩:=PermissionLucasScale.computed 5 w (pos w base b) (after w base b) e v t y1 le_rfl a1
  have a2:view u ((mid w base b e).eval v) W=encode W y2:=v2.trans (congrArg (encode W) (by simpa only [Int.cast_ofNat] using cancels 5 (by decide:Odd (5:ℤ)) W E y2))
  obtain ⟨keep,v3⟩:=PermissionLucasScale.computed 19 w (mid w base b e) (again_ w base b e) j v u y2 le_rfl a2
  have a3:view (rows 0 u ((PermissionLucasScale.family 19 w (mid w base b e) (again_ w base b e) j).rows v)) ((output w base b e j).eval v) W=encode W y:=v3.trans (congrArg (encode W) (by simpa only [Int.cast_ofNat] using cancels 19 (by decide:Odd (19:ℤ)) W J y))
  have x1:=PermissionLucasScale.later w base b v
  have x2:=PermissionLucasScale.later w (after w base b) e v
  dsimp only;simp only [family,Family.rows,rows_append]
  exact ⟨fun i hi=>(keep i (hi.trans_le (x1.trans x2))).trans ((pres i (hi.trans_le x1)).trans (old i hi)),a3⟩

#print axioms computed
end Paper7.PermissionLucasPadding
