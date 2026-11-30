import Paper7.NativeJetIntegerLoop

/-! The original sign bit selects the actual coordinate negation of
the accumulated magnitude. Zero and negative zero have the same value. -/
namespace Paper7.NativeJetInteger
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionJetRingRegisters
  PermissionJetProductCell NativeJetBinaryPower Polynomial
open scoped Polynomial

def finish (w ell e flag d : ℕ):List Row:=
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q
  PermissionJetLinearCells.full false w (ell*e) d d p++
    PermissionJetLinearCells.full false w (ell*e) p d q++muxRows (size w ell e) q d flag r

theorem finished (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (flag d:ℕ) (b:AlgebraWord f w ell)
    (hf:flag<d) (cur:rep f hm degree m d b):
    let out:=rows 0 m (finish w ell (n+1) flag d)
    (∀j:ℕ,j<d → out j=m j) ∧
      rep f hm degree out (d+5*size w ell (n+1)) (if m flag then -b else b):=by
  let e:=n+1;let S:=size w ell e
  let p:=next w ell e d;let q:=next w ell e p;let r:=next w ell e q
  have dp:d≤p:=Nat.le_add_right _ _
  have pq:p≤q:=Nat.le_add_right _ _
  have qr:q≤r:=Nat.le_add_right _ _
  let mid:=rows 0 m (PermissionJetLinearCells.full false w (ell*e) d d p)
  have first:=linear f hm degree false m d d p b b le_rfl le_rfl cur cur
  have zero:rep f hm degree mid p (0:AlgebraWord f w ell):=by simpa only [act,Bool.false_eq_true,if_false,sub_self] using first.2
  have oldb:rep f hm degree mid d b:=unchanged f hm degree b first.1 le_rfl cur
  let after_:=rows 0 mid (PermissionJetLinearCells.full false w (ell*e) p d q)
  have negated:=linear f hm degree false mid p d q 0 b le_rfl pq zero oldb
  have neg:rep f hm degree after_ q (-b):=by simpa only [act,Bool.false_eq_true,if_false,zero_sub] using negated.2
  have prev:rep f hm degree after_ d b:=unchanged f hm degree b negated.1 pq oldb
  have flag_ : after_ flag=m flag:=(negated.1 flag ((hf.trans_le dp).trans_le pq)).trans (first.1 flag (hf.trans_le dp))
  have chosen:=NativeJetBinaryPower.selected f hm degree after_ q d flag r (-b) b
    le_rfl (pq.trans qr) (((hf.trans_le dp).trans_le pq).trans_le qr) neg prev
  dsimp only at chosen
  rw [flag_] at chosen
  have destination:r+2*S=d+5*S:=by unfold r q p next;change d+S+S+S+2*S=d+5*S;omega
  rw [destination] at chosen
  dsimp only;simp only [finish,rows_append]
  exact ⟨fun j hj=>((chosen.1 j (((hj.trans_le dp).trans_le pq).trans_le qr)).trans
    (negated.1 j ((hj.trans_le dp).trans_le pq))).trans (first.1 j (hj.trans_le dp)),chosen.2⟩

#print axioms finished
end Paper7.NativeJetInteger
