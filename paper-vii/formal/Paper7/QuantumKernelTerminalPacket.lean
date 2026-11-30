import Paper7.QuantumKernelPackedWords
import Paper7.QuantumKernelTerminalRead

/-! Physically distinguish measured, free-active and quiet terminals.
For a quiet unmeasured wire the ket row computes its two squared
norms once and the complementary bra row returns the unit. -/
noncomputable section
namespace Paper7.QuantumKernelTerminalPacket
open QuantumGates QuantumCyclotomic QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled
open QuantumKernelRequest QuantumLocalArchive QuantumKernelLayout QuantumKernelBits QuantumKernelPacket QuantumKernelPacked QuantumKernelTerminalRead
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open scoped Classical
def raw (P:Params k) (i:Term k) (bra:Bool):Plan k:=oriented_ (W P) bra (emit P i bra (Z P i))
def quiet (P:Params k) (i:Term k):Plan k:=
  squaring (emit P i false (fixed false)) (emit P i false (fixed true))
def plan (P:Params k) (i:Term k) (bra:Bool):Plan k:=
  switch (mask P i) (raw P i bra)
    (switch (live P i) (oriented_ (W P) bra (emit P i bra (final_ P)))
      (if bra then oriented_ (W P) false (canonical true (W P)) else quiet P i))
def D (q:Query true) (bra:Bool) (j:Fin q.i.n):Data:=by
  classical
  let w:=QuantumMatrixPass.width (length q.i);let f:=wire q.i.gs q.i.x (q.layer bra) j
  exact if j∈q.i.J then normal w bra (f (q.i.z j)) else
    if h:j∈free q.i.gs q.i.J then normal w bra (f (finalBit (q.vector∘edgeId q.i.gs q.i.J) bra ⟨j,h⟩))
    else if bra then normal w false one else squaredSum w (f false) (f true)
theorem width_ (q:Query s) (P:Params k) (v:Fin k→ℕ) (valid:Valid q P v):(W P).eval v=QuantumMatrixPass.width (length q.i):=by
  change 2*((P 0).eval v+1)+3=_;rw [valid 0];rfl
theorem plain_value (q:Query b) (P:Params k) (i:Term k) (bra:Bool) (yes:bra=true→b=true)
    (v:Fin k→ℕ) (U:ℕ) (valid:Valid q P v) (j:Fin q.i.n) (id_:i.eval v=j.val)
    (fee:QuantumMatrixPass.width (length q.i)≤U):
    let z:=wire q.i.gs q.i.x (q.layer bra) j (q.i.z j)
    text_ U q.m q.medium.length (raw P i bra) v=(normal (QuantumMatrixPass.width (length q.i)) bra z).packet:=by
  have w:=width_ q P v valid;rw [←w];apply normal_ _ _ _ _ _ _ _ _ (w.symm ▸ fee)
  rw [w];exact value q P v U valid bra yes i j id_ _ _ (Z_ q P i v valid j id_) fee
theorem read (q:Query true) (side:q.isLeft=false) (P:Params k) (i:Term k) (bra:Bool) (v:Fin k→ℕ) (U:ℕ)
    (valid:Valid q P v) (j:Fin q.i.n) (id_:i.eval v=j.val)
    (at_:q.localID true=(rightId q.i.gs q.i.x q.i.z (QuantumTerminal.index q.i.gs q.i.x q.i.z j,bra)).val)
    (fee:QuantumMatrixPass.width (length q.i)≤U):
    text_ U q.m q.medium.length (plan P i bra) v=(D q bra j).packet:=by
  classical
  have w:=width_ q P v valid
  rw [plan,switch_,mask_ q P i v valid j id_]
  by_cases measured:j∈q.i.J
  · rw [if_pos measured];simpa only [D,if_pos measured] using plain_value q P i bra (fun _=>rfl) v U valid j id_ fee
  · rw [if_neg measured,switch_,live_ q P i v valid j id_]
    by_cases active:j∈support q.i.gs
    · have open_:j∈free q.i.gs q.i.J:=Finset.mem_sdiff.mpr ⟨active,measured⟩
      rw [if_pos active,D,if_neg measured,dif_pos open_,←w]
      apply normal_ _ _ _ _ _ _ _ _ (w.symm ▸ fee);rw [w]
      exact value q P v U valid bra (fun _=>rfl) i j id_ _ _ (final_bit q side ⟨j,open_⟩ bra at_ P v valid) fee
    · have closed:j∉free q.i.gs q.i.J:=fun x=>active (Finset.mem_sdiff.mp x).1
      rw [if_neg active,D,if_neg measured,dif_neg closed,←w]
      cases bra with
      | true=>simp only [↓reduceIte];apply normal_ _ _ _ _ _ _ _ _ (w.symm ▸ fee);exact canonical_ _ _ _ _ _ _ (w.symm ▸ fee)
      | false=>
        simp only [Bool.false_eq_true,↓reduceIte];apply sum_
        · rw [w];exact value q P v U valid false (fun _=>rfl) i j id_ _ false (fixed_ ..) fee
        · rw [w];exact value q P v U valid false (fun _=>rfl) i j id_ _ true (fixed_ ..) fee
theorem meaning (q:Query true) (bra:Bool) (j:Fin q.i.n):
    (D q bra j).value=endWord q.i.gs q.i.x q.i.z q.i.J j bra (q.vector∘edgeId q.i.gs q.i.J):=by
  classical
  unfold D endWord;rw [doubled q bra]
  by_cases m:j∈q.i.J
  · have closed:j∉free q.i.gs q.i.J:=fun h=>(Finset.mem_sdiff.mp h).2 m
    rw [if_pos m,dif_neg closed,if_pos m,value_normal]
  · rw [if_neg m];by_cases h:j∈free q.i.gs q.i.J
    · rw [dif_pos h,dif_pos h,value_normal]
    · rw [dif_neg h,dif_neg h,if_neg m]
      have none:j∉support q.i.gs:=fun yes=>h (Finset.mem_sdiff.mpr ⟨yes,m⟩)
      cases bra with
      | true=>rfl
      | false=>simp only [Bool.false_eq_true,↓reduceIte,value_squared,scalar _ _ _ _ none]
#print axioms read
#print axioms meaning
end Paper7.QuantumKernelTerminalPacket
end
