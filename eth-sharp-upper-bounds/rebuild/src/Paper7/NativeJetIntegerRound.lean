import Paper7.NativeJetBinaryRound
import Paper7.AlgebraPermissionJetLinearPrint

/-! A binary integer digit is accumulated using two genuine growing
coordinate additions and selection by its original retained bit. -/
namespace Paper7.NativeJetInteger
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell NativeJetBinaryPower Polynomial
open scoped Polynomial

def stage (w ell e unit flag d : ℕ):List Row:=
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q
  PermissionJetLinearCells.full true w (ell*e) d d p++
    PermissionJetLinearCells.full true w (ell*e) p unit q++muxRows (size w ell e) q p flag r

def advance {R : Type} [CommRing R] (b : R) (bit : Bool):R:=if bit then b+b+1 else b+b

theorem executed (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (unit flag d:ℕ) (b:AlgebraWord f w ell)
    (hu:unit+size w ell (n+1)≤d) (hf:flag<d)
    (one:rep f hm degree m unit (1:AlgebraWord f w ell)) (cur:rep f hm degree m d b):
    let out:=rows 0 m (stage w ell (n+1) unit flag d)
    (∀j:ℕ,j<d → out j=m j) ∧
      rep f hm degree out (d+5*size w ell (n+1)) (advance b (m flag)):=by
  let e:=n+1;let S:=size w ell e
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q
  have dp:d≤p:=Nat.le_add_right _ _
  have pq:p≤q:=Nat.le_add_right _ _
  have qr:q≤r:=Nat.le_add_right _ _
  let mid:=rows 0 m (PermissionJetLinearCells.full true w (ell*e) d d p)
  have doubled:=linear f hm degree true m d d p b b le_rfl le_rfl cur cur
  have one':rep f hm degree mid unit (1:AlgebraWord f w ell):=unchanged f hm degree 1 doubled.1 (hu.trans dp) one
  let after_:=rows 0 mid (PermissionJetLinearCells.full true w (ell*e) p unit q)
  have inc:=linear f hm degree true mid p unit q (b+b) 1 le_rfl ((hu.trans dp).trans pq) doubled.2 one'
  have prev:rep f hm degree after_ p (b+b):=unchanged f hm degree (b+b) inc.1 le_rfl doubled.2
  have flag_ : after_ flag=m flag:=(inc.1 flag ((hf.trans_le dp).trans_le pq)).trans (doubled.1 flag (hf.trans_le dp))
  have chosen:=NativeJetBinaryPower.selected f hm degree after_ q p flag r (b+b+1) (b+b)
    le_rfl qr (((hf.trans_le dp).trans_le pq).trans_le qr) inc.2 prev
  dsimp only at chosen
  rw [flag_] at chosen
  have destination:r+2*S=d+5*S:=by unfold r q p next;change d+S+S+S+2*S=d+5*S;omega
  rw [destination] at chosen
  dsimp only;simp only [stage,rows_append]
  exact ⟨fun j hj=>((chosen.1 j (((hj.trans_le dp).trans_le pq).trans_le qr)).trans
    (inc.1 j ((hj.trans_le dp).trans_le pq))).trans (doubled.1 j (hj.trans_le dp)),chosen.2⟩

theorem advance_cast {R : Type} [CommRing R] (n : ℕ) (b : Bool):
    advance (n:R) b=((2*n+if b then 1 else 0:ℕ):R):=by
  cases b <;> simp [advance,two_mul]

#print axioms executed
end Paper7.NativeJetInteger
