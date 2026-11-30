import Paper7.QuantumKernelFourWords
import Paper7.QuantumKernelWindows

/-! Read all four spins of the selected original two-wire instruction,
address its actual gate table, and widen each signed coefficient. -/
set_option maxRecDepth 8192
noncomputable section
namespace Paper7.QuantumKernelLookup
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumPolynomial QuantumGateLiterals
open QuantumMatrixPass QuantumKernelBits QuantumKernelRequest QuantumLocalArchive
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
def gateAddress (l p t:Term k) (a b c d:Bool) (j:Fin 4):Term k:=
  p.plus ((QuantumPairTable.place l t).plus (.constant (3+pairPos a b c d j*3)))
def literal (l p t:Term k) (a b c d:Bool):Plan k:=four (fun j=>widened (gateAddress l p t a b c d j) (W l))
def bit (base r:Term k) (off:ℕ):Rel k:=.read ((base.plus ((Term.constant 4).times r)).plus (.constant off))
def pair_ (l p t b r:Term k):Plan k:=pickBit (bit b r 2) (fun a=>pickBit (bit b r 3) (fun b'=>pickBit (bit b r 0)
    (fun c=>pickBit (bit b r 1) (fun d=>literal l p t a b' c d))))
theorem address_gate (l p t:Term k) (a b c d:Bool) (j:Fin 4) (v:Fin k→ℕ):
    (gateAddress l p t a b c d j).eval v=p.eval v+(QuantumPairTable.first_ (l.eval v) (t.eval v)+3+pairPos a b c d j*3):=by
  simp only [gateAddress,Term.plus,Term.eval,Bin.eval,QuantumPairTable.pos];omega
theorem gate_ (q:Query s) (l p t:Term k) (v:Fin k→ℕ) (U:ℕ) (date:Fin q.i.gs.length)
    (i j:Fin q.i.n) (h:i≠j) (g:Double) (ev:q.i.gs[date.val]?=some (.double i j h g))
    (a b c d:Bool) (size:l.eval v=length q.i) (dst:p.eval v=q.pGate) (at_:t.eval v=date.val)
    (fee:width (length q.i)≤U):
    text_ U q.m q.medium.length (literal l p t a b c d) v=QuantumLocalArithmetic.words (width (length q.i)) (QuantumGates.pair g (a,b) (c,d)):=by
  apply four_;intro z
  let L:=length q.i;let p':=QuantumPairTable.first_ L date+3+pairPos a b c d z*3
  have av:(gateAddress l p t a b c d z).eval v=q.pGate+p':=by rw [address_gate,size,dst,at_]
  have wv:(W l).eval v=width L:=by change 2*(l.eval v+1)+3=_;rw [size];rfl
  have fit:p'+3≤(gates q.i).length:=by
    have sz:=file_size QuantumPairTable.data (QuantumPairTable.top (.var 0)) q.i
    change (gates q.i).length= L+200*(L+1) at sz
    have cap:date.val≤L:=date.isLt.le.trans (QuantumMatrixPass.bounds q.i.gs q.i.x q.i.z).2
    have loc:=QuantumPairTable.space L date.val a b c d z
    change L+200*date.val+3+pairPos a b c d z*3+3≤L+200*(date.val+1) at loc
    change L+200*date.val+3+pairPos a b c d z*3+3≤_;rw [sz];omega
  rw [widened_ _ _ _ _ _ _ _ (finite g a b c d z) (av.symm ▸ gate_word q date i j h g ev a b c d z)
    (by rw [av,medium_size];omega) (wv.symm ▸ fee),wv]
theorem used (base r:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (a:ℕ) (x:ℕ→Bool)
    (wire:∀j<4,base.eval v+(4*r.eval v+j)<C ∧ m (base.eval v+(4*r.eval v+j):ℕ)=x (4*r.eval v+j)) (valid:a<4):
    (bit base r a).holds v m C↔x (4*r.eval v+a)=true:=by
  obtain ⟨lim,value⟩:=wire a valid
  change (_+4*r.eval v+a<C ∧ m (_+4*r.eval v+a:ℕ)=true)↔_
  rw [Nat.add_assoc,and_iff_right lim,value]
theorem taken (q:Query s) (l p t b r:Term k) (v:Fin k→ℕ) (U:ℕ) (date:Fin q.i.gs.length)
    (i j:Fin q.i.n) (h:i≠j) (g:Double) (ev:q.i.gs[date.val]?=some (.double i j h g))
    (source:ℕ→Bool) (stored:∀a<4,b.eval v+(4*r.eval v+a)<q.medium.length ∧ q.m (b.eval v+(4*r.eval v+a):ℕ)=source (4*r.eval v+a))
    (size:l.eval v=length q.i) (dst:p.eval v=q.pGate) (at_:t.eval v=date.val) (fee:width (length q.i)≤U):
    text_ U q.m q.medium.length (pair_ l p t b r) v=QuantumLocalArithmetic.words (width (length q.i)) (tensor (.gate (r.eval v) g) source):=by
  have part:=used b r v q.m q.medium.length
  rw [pair_,pick_ _ _ _ _ _ _ _ (part 2 source stored (by decide)),pick_ _ _ _ _ _ _ _ (part 3 source stored (by decide)),
    pick_ _ _ _ _ _ _ _ (part 0 source stored (by decide)),pick_ _ _ _ _ _ _ _ (part 1 source stored (by decide))]
  simpa only [Nat.add_zero,tensor,token,leftIn,rightIn,leftOut,rightOut] using gate_ q l p t v U date i j h g ev _ _ _ _ size dst at_ fee
#print axioms taken
end Paper7.QuantumKernelLookup
end
