import Paper7.CircuitBlocksNoInterfaceShift

namespace Paper7.CircuitBlocks.Boundary.NoInterface
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages CircuitLanguages.Preparation BlockEntry
open QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem shifted_initial (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool):
    let m:=memory (seed w (query O p j o Y))
    Live (adjusted O p j o) (hidden O p j) (tally O p j o Y 0) 0 m m:=by
  let z:=board O p o;let h:=hidden O p j;let delta:=w-h;let m:=memory (seed w (query O p j o Y))
  have hi:h≤w:=Ordinal.bound _ _
  have data:=initial O p j o Y;dsimp only
  refine ⟨?_,data.live.mask,fun _ _ _ _ _=>rfl⟩
  intro i;have ii:i.val<h+1:=i.isLt
  have bound:delta+i.val<w+1:=by dsimp [delta];omega
  have cell:=data.live.counter ⟨delta+i.val,bound⟩
  change m (z.acc+(delta+i.val):ℕ)=(tally O p j o Y 0).testBit (delta+i.val) at cell
  change m (z.acc+delta+i.val:ℕ)=(tally O p j o Y 0).testBit i.val
  rw [Nat.add_assoc,cell];simp [tally]

theorem scaled_digits (O:Owners w g b) (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool)
    (n x:ℕ) (m:ℤ→Bool) (st:Live (adjusted O p j o) (hidden O p j) n x m (memory (seed w (query O p j o Y)))):
    Live (board O p o) (hidden O p j) (2^(w-hidden O p j)*n) x m (memory (seed w (query O p j o Y))):=by
  let z:=board O p o;let h:=hidden O p j;let delta:=w-h;let m0:=memory (seed w (query O p j o Y))
  have hi:h≤w:=Ordinal.bound _ _
  have lo:z.acc=w+1+2:=rfl;have end_:z.origin=z.acc+(w+1):=rfl
  have full:z.word=w+1:=rfl
  refine ⟨?_,st.mask,?_⟩
  · intro i;have inside:i.val<w+1:=i.isLt
    change m (z.acc+i.val:ℕ)=(2^delta*n).testBit i.val
    rw [Nat.testBit_two_pow_mul]
    by_cases low:i.val<delta
    · have same:m (z.acc+i.val:ℕ)=m0 (z.acc+i.val:ℕ):=by
        apply st.keep
        · change _<z.origin+z.size;omega
        · omega
        · left;change _<z.acc+delta;omega
        · left;change _<z.origin+z.mask;omega
      have clear_:m0 (z.acc+i.val:ℕ)=(0:ℕ).testBit i.val:=(packed_header w _).2.2.1 ⟨i.val,inside⟩
      rw [same,clear_];simp [Nat.not_le.mpr low]
    · have bound:i.val-delta<h+1:=by dsimp [delta] at *;omega
      have bit:=st.counter ⟨i.val-delta,bound⟩
      change m ((z.acc+delta)+(i.val-delta):ℕ)=n.testBit (i.val-delta) at bit
      rw [show (z.acc+delta)+(i.val-delta)=z.acc+i.val from by omega] at bit
      rw [bit];simp [Nat.le_of_not_gt low]
  · intro i bound nz away mask
    apply st.keep i bound nz _ mask
    have outside:(i < z.acc ∨ z.acc+z.word ≤ i):=away
    exact (show i < z.acc+delta ∨ z.acc+delta+(h+1) ≤ i from by dsimp [delta];omega)

end Paper7.CircuitBlocks.Boundary.NoInterface
#print axioms Paper7.CircuitBlocks.Boundary.NoInterface.scaled_digits

