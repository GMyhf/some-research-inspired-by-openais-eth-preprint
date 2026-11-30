import Paper7.NativeJetBinarySelect
import Paper7.AlgebraPermissionJetProductPrint

/-! One actual source exponent bit performs square, multiply and
whole-array selection in the original growing quotient ring. -/
namespace Paper7.NativeJetBinaryPower
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell Polynomial
open scoped Polynomial

def next (w ell e d : ℕ):=d+size w ell e
def stage (w ell e a t flag d : ℕ):List Row:=
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q
  PermissionJetProductFile.full w ell e d d t p++PermissionJetProductFile.full w ell e p a t q++
    muxRows (size w ell e) q p flag r

def advance {R : Type} [CommRing R] (x b : R) (bit : Bool):R:=if bit then (b*b)*x else b*b

theorem executed (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a t flag d:ℕ) (x b:AlgebraWord f w ell)
    (ha:a+size w ell (n+1)≤d) (ht:t+w*((n+1)*(n+1)*(n+1))≤d) (hf:flag<d)
    (ax:rep f hm degree m a x) (cur:rep f hm degree m d b)
    (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let out:=rows 0 m (stage w ell (n+1) a t flag d)
    (∀j:ℕ,j<d→ out j=m j) ∧
      rep f hm degree out (d+5*size w ell (n+1)) (advance x b (m flag)):=by
  let e:=n+1;let S:=size w ell e
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q
  have dp:d≤p:=Nat.le_add_right _ _
  have pq:p≤q:=Nat.le_add_right _ _
  have qr:q≤r:=Nat.le_add_right _ _
  let mid:=rows 0 m (PermissionJetProductFile.full w ell e d d t p)
  have square:=multiply f hm degree m d d t p b b ⟨le_rfl,le_rfl,ht.trans dp⟩ cur cur tc
  have ax':rep f hm degree mid a x:=unchanged f hm degree x square.1 (ha.trans dp) ax
  have tc':tableHolds mid e t (table (n:=n) f w):=table_keep _ m mid square.1 (ht.trans dp) tc
  let after_:=rows 0 mid (PermissionJetProductFile.full w ell e p a t q)
  have product:=multiply f hm degree mid p a t q (b*b) x
    ⟨le_rfl,(ha.trans dp).trans pq,(ht.trans dp).trans pq⟩ square.2 ax' tc'
  have squared:rep f hm degree after_ p (b*b):=unchanged f hm degree (b*b) product.1 le_rfl square.2
  have flag_ : after_ flag=m flag:=(product.1 flag ((hf.trans_le dp).trans_le pq)).trans (square.1 flag (hf.trans_le dp))
  have chosen:=selected f hm degree after_ q p flag r ((b*b)*x) (b*b)
    le_rfl (show p+size w ell e≤r from qr) (((hf.trans_le dp).trans_le pq).trans_le qr) product.2 squared
  dsimp only at chosen
  rw [flag_] at chosen
  have destination:r+2*S=d+5*S:=by unfold r q p next;change d+S+S+S+2*S=d+5*S;omega
  dsimp only;simp only [stage,rows_append]
  rw [destination] at chosen
  exact ⟨fun j hj=>((chosen.1 j (((hj.trans_le dp).trans_le pq).trans_le qr)).trans
    (product.1 j ((hj.trans_le dp).trans_le pq))).trans (square.1 j (hj.trans_le dp)),chosen.2⟩

theorem advance_power {R : Type} [CommRing R] (x : R) (n : ℕ) (b : Bool):
    advance x (x^n) b=x^(2*n+if b then 1 else 0):=by
  cases b <;> simp [advance,pow_add,pow_mul,pow_two,mul_comm]

#print axioms executed
#print axioms advance_power
end Paper7.NativeJetBinaryPower
