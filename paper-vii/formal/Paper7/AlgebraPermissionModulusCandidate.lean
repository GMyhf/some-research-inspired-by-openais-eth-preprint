import Paper7.AlgebraPermissionModulusKernel

/-! Actual candidate recognition: every coefficient comparison is
a bounded XOR of accessed products and both factors must have
positive degree. Two finite mask loops cover all proper factors. -/
namespace Paper7.PermissionModulusCandidate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionModulusPredicate PermissionModulusFold
  PermissionModulusTest PermissionModulusFactor PermissionModulusKernel
def sameT (D e p a b:Term h):Test h:=
  .sweep ((Term.constant 2).times e) (· && ·) true (.binary (fun x y=>decide (x=y))
    (productT D.up e.up a.up b.up index) (targetT D.up e.up p.up index))
def factorT (D e p a b:Term h):Test h:=
  .binary (· && ·) (.binary (· && ·) (positiveT D e a) (positiveT D e b)) (sameT D e p a b)
def partnersT (D e Q p a:Term h):Test h:=.sweep Q (· || ·) false (factorT D.up e.up p.up a.up index)
def rejectedT (D e Q p:Term h):Test h:=.sweep Q (· || ·) false (partnersT D.up e.up Q.up p.up index)
def negT (p:Test h):Test h:=.binary (fun x _=>!x) p (.fixed false)
def passT (D e Q p:Term h):Test h:=negT (rejectedT D e Q p)
def partners (e Q p a:ℕ):Bool:=fold (· || ·) false (fun b=>divides e p a b) Q
def rejected (e Q p:ℕ):Bool:=fold (· || ·) false (partners e Q p) Q
def pass (e Q p:ℕ):Bool:=!rejected e Q p

theorem neg {t:Test h} {v:Fin h→ℕ} {N:ℕ} {raw:ℤ→Bool} {x:Bool} (hx:Correct t v N raw x):
    Correct (negT t) v N raw (!x):=PermissionModulusTest.pair (fun x _=>!x) hx (yes false v N raw)
theorem same_code (D e p a b:Term h) (v:Fin h→ℕ) {Q:ℕ} (raw:ℤ→Bool) (data:Data (D.eval v) Q raw)
    (width:e.eval v≤D.eval v) (hp:p.eval v<Q) (ha:a.eval v<Q) (hb:b.eval v<Q):
    Correct (sameT D e p a b) v (PermissionModulusDigits.dest (D.eval v) Q) raw (same (e.eval v) (p.eval v) (a.eval v) (b.eval v)):=by
  unfold sameT same
  rw [←show ((Term.constant 2).times e).eval v=2*e.eval v by rw [Term.times_value];rfl]
  apply sweep;intro k _
  let u:=extend v k
  have data':Data (D.up.eval u) Q raw:=by simpa only [u,Term.lifted] using data
  have width':e.up.eval u≤D.up.eval u:=by simpa only [u,Term.lifted] using width
  have P:=product D.up e.up a.up b.up index u raw data' width' (by simpa only [u,Term.lifted] using ha) (by simpa only [u,Term.lifted] using hb)
  have T:=target D.up e.up p.up index u raw data' width' (by simpa only [u,Term.lifted] using hp)
  simpa only [u,Term.lifted,idx] using PermissionModulusTest.pair (fun x y=>decide (x=y)) P T

theorem factors (D e p a b:Term h) (v:Fin h→ℕ) {Q:ℕ} (raw:ℤ→Bool) (data:Data (D.eval v) Q raw)
    (width:e.eval v≤D.eval v) (hp:p.eval v<Q) (ha:a.eval v<Q) (hb:b.eval v<Q):
    Correct (factorT D e p a b) v (PermissionModulusDigits.dest (D.eval v) Q) raw (divides (e.eval v) (p.eval v) (a.eval v) (b.eval v)):=
  PermissionModulusTest.pair (· && ·) (PermissionModulusTest.pair (· && ·)
    (degree D e a v raw data width ha) (degree D e b v raw data width hb)) (same_code D e p a b v raw data width hp ha hb)

theorem partners_code (D e Q p a:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (D.eval v) (Q.eval v) raw)
    (width:e.eval v≤D.eval v) (hp:p.eval v<Q.eval v) (ha:a.eval v<Q.eval v):
    Correct (partnersT D e Q p a) v (PermissionModulusDigits.dest (D.eval v) (Q.eval v)) raw (partners (e.eval v) (Q.eval v) (p.eval v) (a.eval v)):=by
  apply sweep;intro b hb
  have h:=factors D.up e.up p.up a.up index (extend v b) raw (Q:=Q.eval v) (by simpa only [Term.lifted] using data)
    (by simpa only [Term.lifted] using width) (by simpa only [Term.lifted] using hp) (by simpa only [Term.lifted] using ha) (by simpa only [idx] using hb)
  simpa only [Term.lifted,idx] using h
theorem candidate (D e Q p:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (D.eval v) (Q.eval v) raw)
    (width:e.eval v≤D.eval v) (hp:p.eval v<Q.eval v):
    Correct (passT D e Q p) v (PermissionModulusDigits.dest (D.eval v) (Q.eval v)) raw (pass (e.eval v) (Q.eval v) (p.eval v)):=by
  apply neg;apply sweep;intro a ha
  have h:=partners_code D.up e.up Q.up p.up index (extend v a) raw (by simpa only [Term.lifted] using data)
    (by simpa only [Term.lifted] using width) (by simpa only [Term.lifted] using hp) (by simpa only [Term.lifted,idx] using ha)
  simpa only [Term.lifted,idx] using h
theorem pass_iff (e p Q:ℕ) (pos:0<e) (room:2^e≤Q):pass e Q p=true ↔ Irreducible (PermissionModulusWords.monic e p):=by
  rw [criterion e p Q pos room]
  change (!fold (· || ·) false (partners e Q p) Q)=true ↔ _
  simp only [Bool.not_eq_true',←Bool.not_eq_true,some_,partners]
#print axioms candidate
#print axioms pass_iff
end Paper7.PermissionModulusCandidate
