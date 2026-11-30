import Paper7.NativeJetZero
import Paper7.AlgebraPermissionJetRingOne
import Paper7.NativeJetBinarySelect

/-! Apply the original row literal to a complete live ring value.
A real source bit selects x or c-x, with c generated as zero or one
inside the same program; all coordinates are copied back together. -/
namespace Paper7.NativeJetLiteral
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def seed (local_:Bool) (w ell e cap:ℕ):List Row:=
  if local_ then PermissionJetSeedFile.full w (ell*e) (cap+1) (cap+1+w)
    else zeroRows (NativeJetStore.size w ell e) (cap+1+w)
def code (local_:Bool) (w ell e a flag dest cap:ℕ):List Row:=
  let S:=NativeJetStore.size w ell e
  let c:=cap+1+w
  let neg:=c+S
  let mux:=neg+S
  seed local_ w ell e cap++(PermissionJetLinearCells.full false w (ell*e) c a neg++
    (muxRows S a neg flag mux++copyRows S (mux+2*S) dest))

theorem value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (local_:Bool) (m:ℤ→Bool) (a flag dest cap:ℕ) (x:AlgebraWord f w ell)
    (argfit:a+NativeJetStore.size w ell (n+1)≤cap+1) (flagfit:flag≤cap)
    (destfit:dest+NativeJetStore.size w ell (n+1)≤cap+1) (original:rep f hm degree m a x):
    let out:=rows 0 m (code local_ w ell (n+1) a flag dest cap)
    (∀j:ℕ,j≤cap → (j<dest ∨ dest+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out dest (if m flag then x else (if local_ then 1 else 0)-x):=by
  let S:=NativeJetStore.size w ell (n+1)
  let c:=cap+1+w
  let neg:=c+S
  let mux:=neg+S
  let m1:=rows 0 m (seed local_ w ell (n+1) cap)
  let constant:AlgebraWord f w ell:=if local_ then 1 else 0
  have seeded:(∀j:ℕ,j<cap+1 → m1 j=m j) ∧ rep f hm degree m1 c constant:=by
    cases local_
    · have z:=NativeJetZero.initialized f hm degree w ell c m
      exact ⟨fun j hj=>z.1 j (Or.inl (by omega)),z.2⟩
    · exact PermissionJetRingOne.initialized f hm degree w ell (cap+1) c m le_rfl
  have x1:=PermissionJetRingRegisters.unchanged f hm degree x seeded.1 argfit original
  let m2:=rows 0 m1 (PermissionJetLinearCells.full false w (ell*(n+1)) c a neg)
  have subtracted:=PermissionJetRingRegisters.linear f hm degree false m1 c a neg constant x
    le_rfl (by change a+S≤c+S;unfold c;omega) seeded.2 x1
  have neg_:rep f hm degree m2 neg (constant-x):=by simpa only [act,Bool.false_eq_true,if_false] using subtracted.2
  have x2:=PermissionJetRingRegisters.unchanged f hm degree x subtracted.1 (by change a+S≤neg;unfold neg c;omega) x1
  have bit_:m2 flag=m flag:=(subtracted.1 flag (by unfold neg c;omega)).trans (seeded.1 flag (by omega))
  let m3:=rows 0 m2 (muxRows S a neg flag mux)
  have selected:=NativeJetBinaryPower.selected f hm degree m2 a neg flag mux x (constant-x)
    (by change a+S≤neg+S;unfold neg c;omega) le_rfl (by unfold mux neg c;omega) x2 neg_
  dsimp only at selected
  rw [bit_] at selected
  have result_:=NativeJetStore.copied f hm degree m3 (mux+2*S) dest (if m flag then x else constant-x)
    (Or.inr (by unfold mux neg c;omega)) selected.2
  dsimp only
  simp only [code,rows_append]
  refine ⟨?_,result_⟩
  intro j hj away
  exact (copy_other S (mux+2*S) dest j m3 away).trans
    ((selected.1 j (by unfold mux neg c;omega)).trans
      ((subtracted.1 j (by unfold neg c;omega)).trans (seeded.1 j (by omega))))

def seedT (local_:Bool) (w ell e cap:Term k):Family k:=
  if local_ then PermissionJetSeedFile.fullT w (ell.times e) (cap.plus (.constant 1)) ((cap.plus (.constant 1)).plus w)
    else zeroTemplate (NativeJetStore.sizeT w ell e) ((cap.plus (.constant 1)).plus w)
def codeT (local_:Bool) (w ell e a flag dest cap:Term k):Family k:=
  let S:=NativeJetStore.sizeT w ell e
  let c:=(cap.plus (.constant 1)).plus w
  let neg:=c.plus S
  let mux:=neg.plus S
  .seq (seedT local_ w ell e cap)
    (.seq (PermissionJetLinearPrint.fullT false w (ell.times e) c a neg)
      (.seq (muxTemplate S a neg flag mux) (copyTemplate S (mux.plus ((Term.constant 2).times S)) dest)))

theorem printed (local_:Bool) (w ell e a flag dest cap:Term k) (v:Fin k→ℕ):
    (codeT local_ w ell e a flag dest cap).rows v=
      code local_ (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (flag.eval v) (dest.eval v) (cap.eval v):=by
  cases local_ <;>
    simp only [codeT,seedT,Bool.false_eq_true,if_false,if_true,Family.rows,PermissionJetSeedFile.printed,
      zero_template,PermissionJetLinearPrint.printed,mux_template,copy_template,
      NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,code,seed,NativeJetStore.size]

#print axioms value
#print axioms printed
end Paper7.NativeJetLiteral
